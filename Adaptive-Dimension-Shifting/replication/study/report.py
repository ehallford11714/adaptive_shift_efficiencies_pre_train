"""Generate the illustrated study from tables/. Run analyze.py first."""
import csv,io,os,math,statistics,json,sys
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import ImageReader
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from matplotlib import mathtext
from matplotlib.font_manager import FontProperties
from matplotlib import get_data_path
from matplotlib import rcParams
rcParams['mathtext.fontset']='stix'
fontdir=Path(get_data_path())/'fonts'/'ttf'
for name,loc,alt in [
('B','/usr/share/fonts/truetype/artifacts/ibm-plex-sans/IBMPlexSans_700Bold.ttf','DejaVuSans-Bold.ttf'),
('S','/usr/share/fonts/truetype/artifacts/ibm-plex-sans/IBMPlexSans_400Regular.ttf','DejaVuSans.ttf'),
('R','/usr/share/fonts/truetype/liberation/LiberationSerif-Regular.ttf','STIXGeneral.ttf'),
('T','/usr/share/fonts/truetype/liberation/LiberationSerif-Bold.ttf','STIXGeneralBol.ttf')]:
    pm.registerFont(TTFont(name,str(Path(loc) if Path(loc).exists() else fontdir/alt)))
pm.registerFontFamily("R",normal='R',bold='T',italic='R',boldItalic='T')
pm.registerFontFamily("S",normal='S',bold='B',italic='S',boldItalic='B')
W,H=565,765
M=51;R=W-M;A=R-M
ink='#162F41';teal='#006B64';rust='#AD482A';mid='#486177';line='#CBD8DC'
light='#F0F5F6';sage='#E1F2ED';paper='#FFFFFF';ochre='#955E03'
out=Path('Dimension-Shifting-Shakespeare.pdf')
c=canvas.Canvas(str(out),pagesize=(W,H),invariant=1)
c.setTitle('Dimension shifting on Tiny Shakespeare')
c.setAuthor('50 Shades of AI | Experimental supplement')
def txt(x,y,s,font='S',size=10,color=ink,align='l',fit=0):
    s=str(s)
    if fit and pm.stringWidth(s,font,size)>fit:size=fit/pm.stringWidth(s,font,1)
    c.setFillColor(HexColor(color));c.setFont(font,size)
    {'l':c.drawString,'r':c.drawRightString,'c':c.drawCentredString}[align](x,H-y,s)
def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,H-y-h,w,h,stroke=0,fill=1)
def seg(x,y,X,Y,col=line,sw=.6,dash=None):
    c.setLineWidth(sw);c.setStrokeColor(HexColor(col));c.setDash(dash or [])
    c.line(x,H-y,X,H-Y);c.setDash([])
def dot(x,y,col=teal,r=3):
    c.setFillColor(HexColor(col));c.circle(x,H-y,r,stroke=0,fill=1)
def para(y,s,size=12.1,lead=15.4,font='R',col=ink,x=M,w=A):
    style=ParagraphStyle('text',fontName=font,fontSize=size,leading=lead,textColor=HexColor(col),splitLongWords=0)
    p=Paragraph(s,style);_,h=p.wrap(w,H)
    p.drawOn(c,x,H-y-h)
    return y+h
def note(y,s):return para(y,s,9.45,12.8,'S',mid)
def sub(y,s):
    txt(M,y+13,s,'B',13.2,teal,fit=A)
    return y+22
def block(y,s):
    pp=Paragraph(s,ParagraphStyle('box',fontName='S',fontSize=10.65,leading=14.8,textColor=HexColor(ink)))
    _,h=pp.wrap(A-30,H)
    rect(M,y,A,h+22,sage);rect(M,y,2.6,h+22,teal)
    pp.drawOn(c,M+14,H-y-h-10);return y+h+22
def equation(y,tex,height=34):
    buf=io.BytesIO()
    mathtext.math_to_image('$'+tex+'$',buf,dpi=330,format='png',prop=FontProperties(size=14),color=ink)
    im=ImageReader(buf);w,h=im.getSize();f=min(A/w,(height-4)/h,72/330*1.13)
    c.drawImage(im,(W-w*f)/2,H-y-(height+h*f)/2,w*f,h*f)
    return y+height
def page(p,label,title):
    global pn
    pn=p
    c.bookmarkPage('p'+str(p));c.addOutlineEntry(title,'p'+str(p))
    txt(M,34,'50 SHADES OF AI','B',9,teal)
    txt(M+93,34,'/    LANGUAGE MODEL TRAINING','S',8.7,mid)
    txt(R,34,'21 DECEMBER 2026','S',8.7,mid,'r')
    seg(M,45,R,45)
    txt(M,68,f'{p:02d}    /    '+label.upper(),'B',9.5,rust)
    txt(M,100,title,'T',25.4,fit=A)
    seg(M,H-45,R,H-45)
    txt(M,H-26,'SHADE THEORY     /     EXPERIMENTAL SUPPLEMENT','S',8.7,mid)
    txt(R,H-26,f'{p}   /   8','B',9.4,teal,'r')
    return 117
def finish(y):
    print('Page',pn,'bottom',round(y,1))
    if y>714:print('PAGE OVERFLOW!',pn)
    c.showPage()
def table(y,head,rows,frac,em=None,height=21,size=10.2):
    assert len(frac)==len(head)
    assert abs(sum(frac)-1)<.00001
    for i,row in enumerate([head]+rows):
        assert len(row)==len(frac)
        marked=em is not None and i-1 in em
        if not i or marked or i%2==0:rect(M,y,A,height,ink if not i else sage if marked else light)
        x=M
        for j,(s,f) in enumerate(zip(row,frac)):
            txt(x+7 if not j else x+A*f-7,y+height*.68,s,'B' if (not i or not j or marked) else 'S',
                size-(.6 if not i else 0),paper if not i else teal if marked else ink,
                'l' if not j else 'r',A*f-12)
            x+=A*f
        y+=height
    seg(M,y,R,y)
    return y
def read(name):
    with open(Path('tables')/(name+'.csv')) as f:return list(csv.DictReader(f))
def get(rows,**kw):return [row for row in rows if all(row[k]==str(v) for k,v in kw.items())]
def one(rows,**kw):
    picked=get(rows,**kw)
    assert len(picked)==1,kw
    return picked[0]
def num(v,f=2):return f'{float(v):.{f}f}'
def pct(v):return num(100*float(v),1)+'%'
def gain(v,f=2):return num(v,f)+'×' if v!='' else '—'
def pf(x):return f'{x:,}'
def val(row):return num(row['full_val'],3)
def system(w,m='adaptive',k=None):
    if k is None:k=100 if m in ['random','adaptive'] else 0
    return one(summ,width=w,method=m,period=k)
def speed(row,t='2.30',what='matmul'):return gain(row[t+'_'+what+'_speedup'])
def widths():return [16,32,64,128,256]
def display(rows,fld,digits=2):
    numbers=[float(r[fld]) for r in rows]
    return num(min(numbers),digits)+'–'+num(max(numbers),digits)
def curve(ax,pts,col,dashed=False):
    last=None
    for x,y in pts:
        X,Y=ax(x,y)
        if last:seg(*last,X,Y,col,1.7,[4,2] if dashed else None)
        last=X,Y
    dot(*last,col,2.5)
def series(y,labels,kind):
    start=y;left=M+31;right=R-6
    x=M
    for label,col,pts in labels:
        seg(x,y+8,x+14,y+8,col,2);txt(x+18,y+11,label,'S',9.3,ink)
        x+=pm.stringWidth(label,'S',9.3)+34
    y+=28
    if kind=='trace':
        bottom=y+127
        def ax(k,l):return left+(right-left)*k/1200,bottom-(l-1.8)/1.2*(bottom-y)
        yt=[1.8,2.1,2.4,2.7,3]
        xt=[0,200,400,600,800,1000,1200]
        xlabel='Training updates';ylab='Validation loss  /  nats per character'
    else:
        bottom=y+129
        def ax(k,l):return left+(right-left)*k/3,bottom-l*(bottom-y)
        yt=[0,.25,.5,.75,1]
        xt=[0,1,2,3]
        xlabel='Dense update  /  sampled pairs';ylab='Gradient energy captured'
    for q in yt:
        h=ax(0,q)[1];seg(left,h,right,h,line)
        txt(left-7,h+3,f'{q:.1f}' if kind=='trace' else str(round(100*q))+'%','S',8.2,mid,'r')
    for k in xt:
        x=ax(k,0)[0]
        txt(x,bottom+13,k if kind=='trace' else [2,101,501,1001][k],'S',8.4,mid,'c')
    if kind=='trace':
        h=ax(0,2.30)[1];seg(left,h,right,h,mid,.8,[3,3])
        txt(right,h-4,'2.30','B',8,mid,'r')
    c.saveState()
    clipping=c.beginPath();clipping.rect(left-3,H-bottom-3,right-left+6,bottom-y+3)
    c.clipPath(clipping,stroke=0,fill=0)
    for label,col,pts in labels:
        curve(ax,pts,col)
        if kind!='trace':
            for k,l in pts:dot(*ax(k,l),col,3)
    c.restoreState()
    txt((left+right)/2,bottom+28,xlabel,'S',9,mid,'c')
    return bottom+35
def load():
    global summ,runs,cross,grad,budget,curves,dense
    summ=read('summary');runs=read('runs');cross=read('crossings')
    grad=read('gradient_summary');budget=read('budget');curves=read('median_curves')
    dense=system(512,'dense')
def protocol():
    y=page(2,'Design','What changes during training?')
    y=para(y,'The dense model is a compact implementation of the nanoGPT architecture. It learns the next character in Tiny Shakespeare [1, 2]. All models start from random initialization. There is no pretrained teacher, external text, or distillation step.')
    y=sub(y+11,'One active model at a time')
    y=para(y,'The shifting methods keep a bank of 512 residual coordinates. Each update runs an actual width-w network, from token embedding through the output logits and backpropagation. A common index set selects the residual stream, Q, K, V, attention output and each of the four groups in the MLP. Both layer norms and both learned embeddings follow those coordinates.')
    y=para(y+8,'At a switch, save the live weights and their two Adam moments to the bank, replace a subset of coordinates, then load the new slices. Retained channels keep their positions. Each head replaces one eighth of its channels, rounded up. With four heads this changes 4 of 16 channels at the smallest width. The remaining widths exchange exactly one eighth.')
    y=sub(y+11,'How the model chooses what to retain')
    y=para(y,'For channel j, sum the squared gradients of the tied character embedding over the 65 characters after clipping. Track this score with an exponential moving average, initialized to zero at each exchange. The outgoing channels have the lowest scores within their heads.')
    y=equation(y+2,r's_{j,t}=0.9s_{j,t-1}+0.1\sum_{v=1}^{65}\left(\partial L_t/\partial E_{vj}\right)^2',35)
    y=para(y+2,'The random control discards the same number uniformly. Both policies draw replacements uniformly from the currently inactive channels in the same head. Neither consults the validation set or dense gradients. A fixed smaller model tests whether the channel changes add value beyond reducing width.')
    y=sub(y+9,'A fair comparison, with one deliberate limitation')
    y=para(y,'For each width and seed, all three policies share their initial tensors, minibatches, optimizer and rate schedule. They are identical until the first switch. The bank preserves dormant weights and moments without weight decay, using the global Adam step on reactivation. The final decoder sees only active channels.')
    y=block(y+12,'<b>Storage and execution differ.</b> At width 16 the active model has 8,368 parameters. A shifting run also keeps a 6,362,624-parameter bank plus two moment arrays. Shrinking active arithmetic does not shrink that persistent storage.')
    finish(y)
def theorem():
    y=page(3,'Derivation','The best possible gradient projection')
    y=para(y,'Fix a nonzero matrix gradient G of shape m by n. Let U and V have r orthonormal columns in the output and input spaces. The lifted update direction is P(G) = UUᵀ G VVᵀ. Orthogonality makes its squared Frobenius norm equal to that of the small core Uᵀ G V.')
    y=sub(y+10,'Sharp upper bound')
    y=equation(y,r'\max_{U,V}\,\frac{\|U^\top G V\|_F^2}{\|G\|_F^2}=\frac{\sum_{j=1}^r\sigma_j(G)^2}{\sum_j\sigma_j(G)^2}\equiv \rho_r^*(G).',54)
    y=para(y+5,'<b>Proof.</b> Left projection cannot expand a norm. Diagonalize GᵀG, writing its orthonormal eigenvectors as q with eigenvalues in descending order. The resulting weights are between zero and one and sum to r.')
    y=equation(y+2,r'\|U^\top GV\|_F^2\leq \mathrm{tr}(V^\top G^\top G V)=\sum_j\sigma_j^2\,\|V^\top q_j\|_2^2.',38)
    y=para(y+3,'Placing all r units of weight on the largest eigenvalues maximizes this expression. Taking the paired leading left and right singular vectors attains it. This is the retained-energy form of the classical low-rank approximation result [3]. The same maximum applies to a rectangular projected core with smaller side r.')
    y=sub(y+9,'What this means for a learning step')
    y=para(y,'For differentiable loss, an infinitesimal plain gradient step has first-order decrease proportional to the squared gradient norm. For an orthogonal projection, the inner product of the gradient with its projection is the squared norm of that projection.')
    y=equation(y+3,r'\lim_{\alpha\to0^+}\frac{L(W)-L(W-\alpha P(G))}{L(W)-L(W-\alpha G)}=\frac{\|P(G)\|_F^2}{\|G\|_F^2}.',45)
    y=para(y+5,'For a square layer at width 512, computing a 16 by 16 core would save 1,024× on that product alone. A 1,000× first-order gain per core FLOP would require at least 1,000 / 1,024 = 97.65625% retention. Independent isotropic rank-16 left and right subspaces retain only 1 / 1,024 in expectation, by averaging each projector.')
    y=block(y+12,'<b>Scope.</b> This is a local statement about a fixed gradient and projected SGD. The experiment uses AdamW and changes the active network. Singular values alone cannot bound total training time or predict generalization.')
    finish(y)

def spectrum_page():
    y=page(4,'Measured gradients','How much survives the next batch?')
    y=para(y,'We measured the best subspace on one batch and reused it on the next, across a single optimizer update. We repeated this at four points in each dense run.')
    y=sub(y+10,'Rank 16   /   fraction of squared gradient norm')
    def fetch(step,w):return one(grad,step=step,rank=w)
    checkpoints=[2,101,501,1001]
    lines=[(name,col,[(j,float(fetch(t,16)[metric])) for j,t in enumerate(checkpoints)]) for name,col,metric in [('Best possible on current gradient',teal,'oracle_mean'),('Previous step’s basis',rust,'transfer_mean')]]
    y=series(y,lines,'energy')
    y=note(y+1,'At each update, sum projected energies over all 12 matrices and divide by their total energy. Lines average those ratios over the three seeds. The horizontal spacing denotes sampled pairs, not elapsed time.')
    y=sub(y+9,'All twelve paired measurements')
    rows=[]
    for w in widths():
        g=fetch('all',w)
        rows.append([w,pct(g['oracle_mean']) if w<128 else ('99.98%' if w==128 else '>99.99%'),pct(g['transfer_mean']),num(100*float(g['oracle_min']),3)+'–'+num(100*float(g['oracle_max']),3)+'%',f"{g['oracle_at_least_1000_of_1024']} / 12"])
    y=table(y,['Rank','Oracle mean','Prior mean','Oracle range','≥ 97.66%'],rows,[.12,.20,.19,.27,.22],{0},height=19)
    y=note(y+5,'The last column uses the width-16 benchmark for all ranks. Larger widths cost more. Percentages are rounded, including values close to 100%.')
    y=para(y+10,'Each layer contributes Q, K, V, attention output and both MLP gradients. We evaluate a separate best rank-r approximation per matrix, which is more flexible than one shared set of coordinates. For transfer we use the previous pair of r-dimensional singular subspaces, including on rectangular MLPs. This diagnostic differs from the channel router used in training.')
    y=para(y+8,'The first pair overstated later retention. Successive pairs differ in minibatch and model weights, so this test cannot separate those effects.')
    finish(y)
def accounting():
    y=page(5,'Compute accounting','Where the factor of 1,024 goes')
    y=para(y,'The training estimate counts one multiplication and one addition as two FLOPs. Let w be the active width, T the context length, L the number of blocks and V the alphabet size. For one training character, dense masked attention gives')
    y=equation(y+4,r'C(w)=72Lw^2+12LTw+6Vw.',36)
    y=para(y+3,'Each block has 12w² linear weights per token across QKV, the output projection and both MLP maps. Applying each weight costs two operations forward and four backward. Attention scores and attention-weighted values contribute two additional products. The vocabulary head operates once per position.')
    y=sub(y+12,'One training update   /   512 character predictions')
    rows=[]
    for w in [512,256,128,64,32,16]:
        r=system(w,'fixed' if w!=512 else 'dense')
        f=lambda a:144*a*a+(6*2*65+6*65)*a
        rows.append([w,pf(int(one(runs,seed=42,width=w,method='fixed' if w!=512 else 'dense')['params'])),num(float(r['train_flops'])/1200/1e6,2),gain((512/w)**2,0),gain(r['step_ratio'],1),gain(f(512)/f(w),1)])
    y=table(y,['Width','Active params','MFLOPs','Square only','All products','Triangular'],rows,[.115,.20,.175,.165,.185,.16],{5},height=21)
    y=note(y+5,'MFLOPs use the full attention square. Triangular accounting counts only causal entries, replacing 12LTw by 6L(T + 1)w. The final three columns are ratios to width 512 at equal update counts.')
    y=sub(y+11,'The extra learning required')
    y=para(y,'For a 1,000× reduction in matrix FLOPs, the width-16 model must reach the target in at most <b>57.23% as many updates</b> as the baseline. Even the square-only ratio leaves little room for extra updates.')
    y=sub(y+9,'What the FLOP estimate omits')
    y=para(y,'Layer normalization, embedding lookups, GELU, softmax, clipping, optimizer arithmetic, sorting and data movement are outside this matrix count. The training timer includes these operations, including transfers and score updates, on a shared CPU. Initialization, creating batches, validation, gradient-file writes and offline decompositions are logged separately or excluded. Validation matrix work has its own column in the run table.')
    y=note(y+8,'The FLOP counts are estimates. Shared CPU timing includes scheduling contention and cannot predict accelerator throughput.')
    finish(y)
def methods():
    y=page(8,'Protocol and references','How to reproduce the test')
    y=para(y,'Start from the code archive. The README gives the exact commands to check the recorded results offline, retrain the models, regenerate the spectrum files, and repeat the exhaustive budget test. The plan was recorded locally before training. It has no external timestamp.')
    y=sub(y+8,'Data and optimization')
    y=para(y,'The 1,115,394-character ASCII file has 65 symbols. Training uses the first 1,003,854 characters. The remaining 111,540 form the validation suffix. With seed 123, we selected 64 windows from a tiling of that suffix. Each window predicts 64 nonoverlapping targets. The last full evaluation scores all 111,488 usable targets, including the smaller validation sample.')
    y=para(y+7,'The training seeds are 42, 43 and 44. Each run draws 1,200 batches of eight 64-character sequences with replacement, giving 614,400 predictions. The two pre-normalized blocks have four causal heads, learned positions, a tied readout, GELU, zero dropout and bias-free linear maps. The primary evaluation occurs at steps 0, 1, 5, every 10 through 100, then every 25 through 1,200.')
    y=para(y+7,'Training uses PyTorch 2.7.1 CPU in float32, one thread per job. AdamW has moment coefficients 0.9 and 0.95, weight decay 0.1 on matrices, and global gradient clipping at 1. The rate warms up linearly for 20 steps to 0.0006 times the square root of 512 / w and follows a cosine to 10% of peak. The choice favors faster learning at smaller widths. Equal-width policy contrasts hold it fixed.')
    y=sub(y+9,'What the experiment establishes')
    y=para(y,'The trial concerns one short-context character task and one channel-selection heuristic. It evaluates a fixed active width with changing coordinate identities. A learned dense rotation, variable width schedule or different optimizer could behave differently. Three initialization seeds reflect variation on one corpus. The validation data were reused, so this is not an independent test of generalization.')
    y=sub(y+9,'Primary sources')
    for name,url in [
        ('[1] A. Karpathy. nanoGPT, character-level Shakespeare data preparation and architecture.','https://github.com/karpathy/nanoGPT'),
        ('[2] A. Karpathy. Tiny Shakespeare, char-rnn input text. The run verifies a fixed SHA-256 digest.','https://raw.githubusercontent.com/karpathy/char-rnn/master/data/tinyshakespeare/input.txt'),
        ('[3] C. Eckart and G. Young (1936). The approximation of one matrix by another of lower rank. Psychometrika 1, 211–218. DOI 10.1007/BF02288367.','https://doi.org/10.1007/BF02288367')]:
        y=para(y+4,f'<link href="{url}" color="{teal}">{name}</link>',9.6,12.4,'S',teal)
    y=note(y+9,'Reproducibility checks cover initialization and minibatch identity, bank indexing and moments, the causal mask, prefix agreement, independent operation counts and projection inequalities.')
    finish(y)

def winner(m):
    eligible=[r for r in summ if r['method']==m and r['2.30_hits']=='3']
    return max(eligible,key=lambda z:float(z['2.30_matmul_speedup']))
def mainpage():
    best=winner('adaptive');fix=winner('fixed')
    assert not any(int(x['success']) for x in budget)
    y=page(1,'Result','Dimension shifting on Tiny Shakespeare')
    y=block(y,'<b>The 1,000× target was missed.</b> At 2.30 nats per character, adaptive width '+best['width']+' reached the target on all three seeds and cut training matrix FLOPs by a factor of '+num(best['2.30_matmul_speedup'])+' against the 512-wide baseline. A fixed model of width '+fix['width']+' achieved a '+speed(fix)+' reduction.')
    y=sub(y+12,'What the comparison measures')
    y=para(y,'Runs within a seed used identical minibatches. Both training passes ran at the active width. We measured the first scheduled check at or below 2.30 nats per character on the same 4,096 held-out characters.')
    y=sub(y+11,'Validation loss   /   nats per character')
    cfg=[('Dense 512',ink,dense),('Adaptive '+best['width'],teal,best),('Fixed '+fix['width'],rust,fix),('Adaptive 16',ochre,system(16))]
    labels=[(key,col,[(int(r['step']),float(r['median'])) for r in get(curves,width=row['width'],method=row['method'],period=row['period'])]) for key,col,row in cfg]
    y=series(y,labels,'trace')
    y=note(y+1,'Median validation loss across three seeds, clipped at 3.0. Adaptive runs switch every 100 updates. Equal update counts use the same number of training tokens.')
    y=sub(y+10,'What made the difference')
    a=system(int(best['width']),'fixed')
    y=para(y,'At width '+best['width']+', the fixed model achieved '+speed(a)+' against the same baseline. The adaptive model scored '+val(best)+' nats on the full validation suffix at the end of training, compared with '+val(a)+' for the fixed model. Reducing the width accounts for most of the observed saving.')
    y=para(y+8,'The best rank-16 subspaces captured '+pct(one(grad,step=2,rank=16)['oracle_mean'])+' of gradient energy at update 2. By update 1,001 that figure fell to '+pct(one(grad,step=1001,rank=16)['oracle_mean'])+'. Reusing the previous step’s basis captured only '+pct(one(grad,step=1001,rank=16)['transfer_mean'])+' at that point. The basis that works after seeing a gradient can be hard to choose in advance.')
    y=note(y+10,'All headline factors are medians of paired matrix-FLOP ratios. They describe this training setup and target. Timing, omitted operations, and the stricter final-loss comparison appear on pages 5–7.')
    finish(y)
def frontier():
    y=page(6,'Matched loss','How much computation did learning take?')
    y=para(y,'The baseline crossed 2.30 nats at steps 250, 250 and 225 for seeds 42, 43 and 44. These cost 4.96, 4.96 and 4.46 trillion training matrix FLOPs. For each seed we divide that cost by the candidate’s cost at its own first recorded crossing. The median of these ratios is reported only for settings where every seed reached the target.')
    y=sub(y+9,'Target 2.30   /   exchanges every 100 updates')
    rows=[]
    for w in widths():
        f=system(w,'fixed');a=system(w);r=system(w,'random')
        rows.append([w,speed(f),speed(r),speed(a),a['2.30_hits']+' / 3',a['2.30_first_step'] or '—',speed(a,what='elapsed')])
    y=table(y,['Width','Fixed','Random','Adaptive','Hits','Step','Time ratio'],rows,[.12,.14,.15,.16,.115,.135,.18],{widths().index(int(winner('adaptive')['width']))},height=21)
    y=note(y+5,'The last three columns concern adaptive runs only. Step is the median first crossing. Time is the ratio of observed training-loop elapsed seconds. Concurrent CPU jobs shared the hardware. A dash signals at least one missed target by the end of 1,200 steps.')
    y=sub(y+10,'Sensitivity to the target')
    rows=[]
    for t in ['3.00','2.50','2.30','2.00','dense-final']:
        items=[t if t!='dense-final' else 'Dense final']
        for m in ['fixed','adaptive']:
            pool=[z for z in summ if z['method']==m and z[t+'_hits']=='3']
            if pool:
                b=max(pool,key=lambda r:float(r[t+'_matmul_speedup']))
                items += [b['width']+(' / '+b['period'] if m=='adaptive' else ''),speed(b,t)]
            else:items+=['—','—']
        rows.append(items)
    y=table(y,['Target','Fixed width','Saving','Adaptive w / k','Saving'],rows,[.20,.185,.17,.27,.175],{2},height=20)
    y=note(y+6,'Best observed settings across full runs, selected separately per target. The adaptive entry gives width and exchange period. Dense final uses each 512-wide run’s own step-1,200 loss and its complete training cost. The upper rows use a common threshold. These are descriptive comparisons without a separate selection set.')
    z=get(cross,method='dense',target='dense-final')
    y=para(y+10,'The three final dense losses ranged from '+display(z,'tau',3)+' nats on the monitoring sample. Matching a loose early threshold can take far fewer operations than matching those stronger endpoints. A first crossing can also be temporary. The full-suffix results on the next page measure the final state separately.')
    y=note(y+8,'The 25-step grid limits comparisons between near ties. The file crossings.csv gives the previous check and observed loss. Page 7 addresses unsampled steps specifically for the 1,000× test.')
    finish(y)
def stress():
    y=page(7,'Ablations and checks','Could an earlier crossing have been missed?')
    y=para(y,'For each seed and width, take the dense cost at its first recorded crossing and divide by 1,000. Round down to a whole number of narrow steps. We replayed every affordable update, including step zero, on the identical validation sample. Using the recorded dense crossing gives a candidate at least as much budget as using an earlier, unobserved crossing.')
    y=sub(y+9,'Best loss anywhere within the 1,000× allowance')
    rows=[]
    for w in widths():
        a=get(budget,width=w,target='2.30',accounting='square')
        b=get(budget,width=w,target='2.30',accounting='triangular')
        rows.append([w,display(a,'allowance_steps',0),num(min(float(z['best_val']) for z in a),3),display(b,'allowance_steps',0),num(min(float(z['best_val']) for z in b),3)])
    y=table(y,['Width','Steps','Best loss','Triangular steps','Best loss'],rows,[.135,.18,.195,.285,.205],height=18.5)
    y=note(y+5,'Best across seeds, policies, schedules and affordable updates. The 2.763 minimum came at step 143 without any exchange. It was shared by the fixed model and period-1,000 policies.')
    y=para(y+9,'We ran 66 full trajectories and checked another 72 settings within the affordable budgets. That covers five widths, four periods, two policies and three seeds, plus 15 fixed narrow runs and three dense references. We reused identical prefixes. No setting saved 1,000× at any declared target.')
    y=sub(y+9,'Final loss on all 111,488 held-out targets')
    rows=[]
    for w in widths():
        f=system(w,'fixed');a=system(w);r=system(w,'random')
        rows.append([w,val(f),val(r),val(a),num(a['full_val_min'],3)+'–'+num(a['full_val_max'],3)])
    y=table(y,['Width','Fixed','Random','Adaptive','Adaptive range'],rows,[.135,.185,.185,.19,.305],height=18.5)
    y=note(y+5,'Medians and ranges across seeds after 1,200 updates, with period 100. Dense median '+val(dense)+'. Width 64 illustrates why a full-suffix score can clear 2.30 even when the smaller monitoring sample did not.')
    y=para(y+8,'For width 16, exchanging every 1, 10, 100 or 1,000 updates gave adaptive medians of '+', '.join(val(system(16,'adaptive',k)) for k in [1,10,100])+' and '+val(system(16,'adaptive',1000))+'. Random exchange every update reached '+val(system(16,'random',1))+'. Adaptive retention limited damage from frequent replacement. The fixed 16-wide control reached '+val(system(16,'fixed'))+'.')
    comparisons=[(float(one(runs,width=w,seed=s,method='fixed')['full_val']),float(one(runs,width=w,seed=s,method='adaptive',period=100)['full_val']),float(one(runs,width=w,seed=s,method='random',period=100)['full_val'])) for w in widths() for s in [42,43,44]]
    y=note(y+7,f"At period 100, adaptive switching beat random switching on {sum(b<d for a,b,d in comparisons)} of 15 matched seed and width pairs. The fixed model beat adaptive switching on {sum(a<b for a,b,d in comparisons)} of 15. These are descriptive counts.")
    finish(y)
if __name__=='__main__':
    load()
    mainpage();protocol();theorem();spectrum_page();accounting();frontier();stress();methods()
    c.save()
