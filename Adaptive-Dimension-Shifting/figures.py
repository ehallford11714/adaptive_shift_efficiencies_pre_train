"""Create vector figures for the paper from the exported numerical records."""
import os,csv,math
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import matplotlib.ticker as tk
os.chdir(Path(__file__).resolve().parent)
Path('figures').mkdir(exist_ok=True)
def read(path):
    with open(Path('replication')/path) as f:return list(csv.DictReader(f))
def save(fig,k):
    fig.savefig('figures/'+k+'.pdf',metadata={'Creator':'Shade Theory research project','CreationDate':None})
    plt.close(fig)
navy,teal,rust,blue,muted,gold='#162f48','#007769','#ba4c2e','#366bae','#48627a','#a56d14'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8.6,'axes.labelsize':9,
    'text.color':navy,'axes.labelcolor':navy,'xtick.color':muted,'ytick.color':muted,
    'axes.edgecolor':'#BDCBD2','axes.spines.top':False,'axes.spines.right':False,
    'xtick.major.size':2,'ytick.major.size':2,'xtick.labelsize':8.1,'ytick.labelsize':8.1,
    'legend.frameon':False,'legend.fontsize':8,'pdf.fonttype':42,'axes.linewidth':.7})
def setup(ax):
    ax.grid(axis='y',color='#DFE7EB',lw=.6)
    ax.set_axisbelow(True)
def leg(ax,n=3,**kw):
    return ax.legend(ncol=n,loc='lower center',columnspacing=1.28,handlelength=1.9,handletextpad=.48,borderpad=0,**kw)
fig,ax=plt.subplots(figsize=(6.37,2.45));fig.subplots_adjust(left=.107,bottom=.195,top=.94,right=.97)
setup(ax)
x=np.geomspace(1,128,240)
a=72*333;D=50000
for T,lab,col,sty in [(4096,'4,096 tokens',teal,'-'),(178666,'178,666 tokens',rust,'--')]:
    b=12*333*T+6*20000
    y=x*x*(a*D+b)/(a*D+x*b)
    ax.plot(x,y,color=col,label=lab,lw=1.8,ls=sty)
    v=16*(a*D+b)/(a*D+4*b)
    ax.scatter(4,v,s=20,color=col,zorder=4)
    ax.annotate(f'{v:.2f}×',(4,v),textcoords='offset points',xytext=(7,-14 if T>5000 else 5),color=col,fontsize=8,weight='bold')
ax.plot(x,x*x,color=muted,lw=1.1,ls=':',label='Square matrices only')
ax.axhline(1e3,color='#839AA8',lw=.8,ls=(0,(4,3)))
ax.text(1.12,760,'1,000×',va='top',fontsize=8,color=muted)
ax.set(xscale='log',yscale='log',xlabel='Full width / active width',ylabel='Matrix FLOP ratio per token',xlim=(1,128),ylim=(1,20000))
ax.set_xticks([1,2,4,8,16,32,64,128],['1','2','4','8','16','32','64','128'])
ax.set_yticks([1,10,100,1000,10000],['1','10','100','1,000','10,000'])
ax.xaxis.set_minor_locator(tk.NullLocator());ax.yaxis.set_minor_locator(tk.NullLocator())
ax.legend(loc='upper left',bbox_to_anchor=(.0,1.025),ncol=3,handlelength=2,handletextpad=.4,columnspacing=1,fontsize=7.8)
save(fig,'scaling')
cur=read('study/tables/median_curves.csv')
fig,ax=plt.subplots(figsize=(6.37,2.7));fig.subplots_adjust(left=.1,bottom=.18,top=.835,right=.975)
setup(ax)
for w,m,col,lab,ls in [(512,'dense',navy,'Dense 512','-'),(128,'adaptive',teal,'Adaptive 128','-'),(128,'random',gold,'Random 128','-.'),(128,'fixed',blue,'Fixed 128','--'),(64,'fixed',rust,'Fixed 64','-')]:
    a=[a for a in cur if int(a['width'])==w and a['method']==m and int(a['step'])>0]
    x=[int(t['flops'])/1e12 for t in a]
    y=[float(t['median']) for t in a]
    ax.plot(x,y,ls=ls,color=col,lw=1.55,label=lab)
    ax.scatter(x[-1],y[-1],s=12,color=col,zorder=3)
ax.axhline(2.30,ls=(0,(3,3)),color=muted,lw=.8)
ax.text(.024,2.317,'Target 2.30',fontsize=8.4,color=muted)
ax.set(xscale='log',ylim=(1.85,2.94),xlim=(.02,30),xlabel='Cumulative training matrix FLOPs (trillions, log scale)',ylabel='Nats per character')
ax.set_xticks([.03,.1,.3,1,3,10,30],['0.03','0.1','0.3','1','3','10','30'])
ax.set_yticks([1.9,2.1,2.3,2.5,2.7,2.9])
leg(ax,5,bbox_to_anchor=(.5,1.047))
save(fig,'learning')
dec=read('proof/data/decisions.csv')
fig,ax=plt.subplots(figsize=(6.37,2.54));fig.subplots_adjust(left=.108,bottom=.19,top=.82,right=.977)
setup(ax)
x=np.arange(100,1200,100)
for policy,c,lab,marker in [('highest',rust,'Highest scores','^'),('uniform',blue,'Random (mean of 16)','s'),('adaptive',teal,'Lowest scores','o')]:
    v=np.asarray([[float(e[policy+'_jump']) for e in dec if int(e['step'])==t] for t in x])
    ax.plot(x,v.mean(axis=1),color=c,marker=marker,ms=3.8,lw=1.65,label=lab)
    ax.fill_between(x,v.min(axis=1),v.max(axis=1),color=c,alpha=.105,lw=0)
ax.axhline(0,color=muted,lw=.8,ls='--')
ax.set(xlim=(75,1125),ylim=(-.02,None),xlabel='Training update immediately before replacement',ylabel='Loss change (nats / char.)')
ax.set_xticks(x)
leg(ax,3,bbox_to_anchor=(.5,1.055))
save(fig,'intervention')
t=read('retention/turnover.csv')
ctrl=read('retention/controls.csv')
fig,(ax,bx)=plt.subplots(1,2,figsize=(6.37,2.63),gridspec_kw={'width_ratios':[.95,1.07]})
fig.subplots_adjust(left=.087,bottom=.18,top=.812,right=.977,wspace=.68)
for a in [ax,bx]:setup(a)
for pol,c,label in [('adaptive',teal,'Adaptive'),('random',blue,'Random')]:
    xs=[16,32,64,128,256]
    vals=[]
    for w in xs:
        rr=[r for r in t if int(r['width'])==w and r['policy']==pol]
        vals.append(100*sum(int(r['retired']) for r in rr)/sum(int(r['eligible']) for r in rr))
    ax.plot(range(5),vals,marker='o' if pol=='adaptive' else 's',color=c,lw=1.5,ms=4)
    ax.text(1.95,82 if pol=='adaptive' else 27,label,ha='center',color=c,weight='bold',size=8.3)
ax.set(xticks=range(5),xticklabels=xs,yticks=[0,25,50,75,100],yticklabels=['0%','25%','50%','75%','100%'],ylim=(0,107),xlabel='Active width',xlim=(-.32,4.32))
ax.set_title('A    Retired at the next switch',loc='left',size=9.2,weight='bold',pad=10)
bx.set_title('B    Final loss at width 128',loc='left',size=9.2,weight='bold',pad=10)
choices=[('fixed','fixed','Fixed'),('random','newest','R then N'),('adaptive','newest','A then N'),('adaptive','adaptive','Adaptive'),('random','random','Random')]
for j,(a,b,lab) in enumerate(choices):
    row=[r for r in ctrl if r['first']==a and r['after']==b]
    vals=[float(r['full']) for r in row]
    col={'fixed':navy,'adaptive':teal,'random':blue,'newest':rust}[b]
    bx.plot([min(vals),max(vals)],[j,j],color=col,lw=.9)
    bx.scatter(vals,[j-.060,j+.060,j],marker='o',s=15,c=col,edgecolor='white',lw=.45,zorder=3)
bx.set(yticks=range(5),yticklabels=[p[2] for p in choices],xticks=[2.10,2.15,2.20,2.25],xlim=(2.095,2.285),ylim=(4.48,-.48),xlabel='Nats per character')
bx.xaxis.set_major_formatter(tk.FormatStrFormatter('%.2f'))
save(fig,'retention')
