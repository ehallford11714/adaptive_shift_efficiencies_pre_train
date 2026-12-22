"""Generate the proof supplement. Run analyze_proof.py first."""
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
out=Path('Dimension-Shifting-at-10-Trillion.pdf')
c=canvas.Canvas(str(out),pagesize=(W,H),invariant=1)
c.setTitle('Dimension shifting at ten trillion | Proofs and interventions')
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
    txt(M,H-26,'SHADE THEORY     /     PROOFS AND INTERVENTIONS','S',8.7,mid)
    txt(R,H-26,f'{p}   /   8','B',9.4,teal,'r')
    return 117
def finish(y):
    print('Page',pn,'bottom',round(y,1))
    assert y<711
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
from statistics import mean,median
def read(name):
    with open(Path('data')/(name+'.csv')) as f:return list(csv.DictReader(f))
cost=read('cost')
su=read('summary')
ev=read('decisions')
stats={k:float(v) for k,v in su[-1].items() if k!='seed'}
paths=read('paths')
def policy(m='adaptive',mode='strict',w=128):
    return [r for r in cost if r['mode']==mode and r['method']==m and int(r['width'])==w]
def speed(*args):return median(float(r['ratio']) for r in policy(*args))
def meanpath(method,k):return mean(float(r[k]) for r in paths if r['method']==method)

def main():
    y=page(5,'Tiny Shakespeare   /   Compute at matched loss','Why the narrower model saved compute')
    y=block(y,'<b>Two effects can be measured separately.</b> Narrowing a transformer from 512 to 128 channels reduced matrix FLOPs per update by a factor of 14.86. The channel selection rule determined how much of the learned behavior survived a switch.')
    y=sub(y+12,'Proposition 1    /    The condition for a saving')
    y=para(y,'Let N(w, τ) be the first scheduled update at which width w reaches validation loss at most τ. For a fixed policy, let C(w) be matrix FLOPs per update. Assume both runs reach the target at positive steps. A narrow run saves compute exactly when')
    y=equation(y+1,r'\frac{N(w,\tau)}{N(D,\tau)} < \frac{C(D)}{C(w)}.',37)
    y=para(y+3,'<b>Proof.</b> The cost through a crossing is N times C. Divide the inequality between the two totals by the positive product N(D, τ)C(w). The reduction factor is the right side divided by the left side. A missed target earns no finite crossing estimate.')
    y=sub(y+10,'The arithmetic in this model')
    y=para(y,'A block has 12w² linear weights per token from its attention and feedforward matrices. Forward, input gradient and weight gradient cost six FLOPs per weight. Two attention products add 12Tw per block and the tied head adds 6Vw. With two blocks, T = 64, V = 65 and 512 target characters per update,')
    y=equation(y+2,r'C(w)=512(144w^2+1926w),\qquad C(512)/C(128)=14.8647\ldots',27)
    y=sub(y+8,'A stricter check at the dense model’s actual score')
    rows=[[r['seed'],r['dense_step'],f"{float(r['dense_loss']):.5f}",r['step'],f"{float(r['loss']):.5f}",f"{float(r['ratio']):.2f}×"] for r in policy()]
    y=table(y,['Seed','Dense step','Dense loss','Adaptive step','Adaptive loss','Saving'],rows,[.1,.17,.18,.2,.2,.15],height=20)
    y=para(y+8,f"At the original 2.30 threshold the median saving was {speed('adaptive','main'):.2f}×. Using the dense score at that crossing as the new target gives {speed():.2f}×. Fixed width 128 reached all three stricter targets earlier, with a median saving of {speed('fixed'):.2f}×.")
    y=note(y+9,'Loss is in nats per character on the same 4,096 validation targets. Counts use full masked attention and omit routing, memory, optimizer and elementwise work. These are observed crossings, with no interpolation. The stricter comparison was made after the original experiment.')
    finish(y)
def selection():
    y=page(6,'Selection rule','What the adaptive rule guarantees')
    y=para(y,'The width-128 model uses four attention heads. Every 100 updates it retires four of the 32 active channels in each head. New channels come from inactive positions in a width-512 bank. The adaptive policy selects which channels leave. It draws the incoming channels at random.')
    y=sub(y+11,'Proposition 2    /    Maximum retention of recent scores')
    y=para(y,'Write g for the clipped training gradient of the tied character embedding. Each score starts at zero after an exchange, then follows a moving average across the 65 symbol rows.')
    y=equation(y+3,r's_{j,t}=0.9s_{j,t-1}+0.1\sum_{v=1}^{65}g_{vj,t}^2.',38)
    y=para(y+4,'In one head, let n channels have scores s and let A be the m lowest. For any other set D of m retirements, replace each element of D outside A with a missing element of A. Each exchange weakly decreases the removed sum. Thus keeping the complement of A maximizes the total retained score, exactly and without a distributional assumption.')
    y=para(y+8,'A uniform retirement R includes each channel with probability m/n. Subtracting the expected score left by R from the score left by A gives')
    y=equation(y+2,r'\frac{m}{n}\sum_{j=1}^n s_j-\sum_{j\in A}s_j=\frac{m(n-m)}{n}(\bar{s}_{\rm kept}-\bar{s}_{\rm dropped})\geq 0.',44)
    y=para(y+3,'Summing over heads proves the claim. At m = 4 and n = 32, random retirement retains 87.5% in expectation for any fixed nonzero energy vector.')
    y=sub(y+11,'When does the score predict the next gradient?')
    y=para(y,'Normalize historical scores to a probability vector p and the next batch’s channel energies to u. Let K contain all retained channels. For any distributions, the sum of the positive entries of p − u is half its absolute sum. Therefore')
    y=equation(y+2,r'u(K)-0.875\;\geq\;p(K)-0.875-\frac{1}{2}\|p-u\|_1.',33)
    y=para(y+3,'A historical advantage larger than this distributional change guarantees an advantage on the next batch. This is sufficient, and the exact test is simply whether u(K) exceeds 0.875.')
    y=block(y+12,f"<b>Measured on the unchanged network.</b> The rule retained {stats['adaptive_retained_score']:.2%} of historical scores and {stats['adaptive_next_energy']:.2%} of next-batch embedding gradient energy on average. The latter exceeded 87.5% at {stats['future_above_chance']:.0f} of 33 switches. The next batch was used only for this diagnostic.")
    finish(y)
def changes():
    y=page(7,'Paired interventions','Why the loss changed at a switch')
    y=para(y,'For each of the 33 adaptive checkpoints, we used the same network, incoming bank channels and validation characters. We evaluated the actual retirement, 16 uniformly random retirements and one retirement of the highest scores. Each alternative starts from the same state. We measured the effect before the next optimizer update.')
    y=sub(y+10,'Proposition 3    /    Exact cross-entropy change')
    y=para(y,'Consider one character with one-hot label y, original logits z and logit change d. Let p be the softmax of z, q the softmax of z + d and F the log of the sum of exponentials. Then')
    y=equation(y+2,r'\ell(z+d,y)-\ell(z,y)=(p-y)^\top d+D_{\rm KL}(p\Vert q).',28)
    y=para(y+3,'<b>Proof.</b> Subtracting log probabilities gives log(p[i]/q[i]) = F(z + d) − F(z) − d[i]. Weighting by p and summing gives the divergence. The loss change is F(z + d) − F(z) − the inner product of y and d. Subtract the divergence to obtain the linear term. Averaging over tokens preserves equality.')
    y=sub(y+12,'Immediate change in validation loss   /   nats per character')
    rows=[['Keep all channels','0','0','0']]
    for k,label in [('adaptive','Drop lowest scores'),('uniform','Drop at random'),('highest','Drop highest scores')]:
        rows.append([label]+[f'{stats[k+"_"+item]:+.5f}' for item in ['linear','kl','jump']])
    y=table(y,['Action','Linear term','KL divergence','Loss change'],rows,[.36,.205,.225,.21],{1},height=22)
    y=note(y+5,'Means give each of the 33 checkpoints equal weight. For uniform retirement, first average over the 16 draws at that checkpoint. Values are rounded after aggregation.')
    kl=(stats['uniform_kl']-stats['adaptive_kl'])/stats['uniform_minus_adaptive']
    y=para(y+11,f"Adaptive selection lowered the mean immediate penalty by {stats['uniform_minus_adaptive']:.5f} nats relative to random retirement. The difference in divergence accounts for {kl:.1%} of that gap. In practical terms, replacing low-scoring channels changed the model’s predictive distribution much less.")
    y=block(y+13,f"<b>What happened at individual switches?</b> Adaptive selection beat the random average at {stats['better_than_average']:.0f} of 33 checkpoints and beat {stats['total_pair_wins']:.0f} of the 528 random draws. It improved on leaving the model unchanged at {stats['beneficial_vs_no_swap']:.0f} of 33 checkpoints. The draws share training histories and cannot be counted as independent training runs.")
    finish(y)
def cumulative():
    y=page(8,'Training trajectory','How switch costs add up over training')
    y=para(y,'A switch can damage predictions immediately and still be profitable if later updates recover enough. To measure the combined effect, replay both original policies from initialization. The uniform policy here follows its own training history. Page 7 instead compares actions at the adaptive policy’s checkpoints.')
    y=sub(y+11,'Proposition 4    /    A necessary and sufficient condition')
    y=para(y,'Measure loss on a fixed panel. Let J equal the sum of the 11 signed changes at switches. Let G equal the sum of loss decreases between switches, including the initial and final training intervals. Adding consecutive differences cancels every intermediate loss.')
    y=equation(y+3,r'\ell_{\rm end}=\ell_{\rm start}+J-G.',27)
    y=para(y+4,'For a fixed network F and an adaptive network A with a common initial loss, J for F is zero. At equal update count A ends with a lower loss exactly when')
    y=equation(y+2,r'G_A-G_F>J_A.',27)
    y=sub(y+8,'Observed means across seeds   /   width 128 at update 1,200')
    fx=[float(r['loss']) for r in read_reference if r['width']=='128' and r['method']=='fixed' and r['step']=='1200']
    assert len(fx)==3
    rows=[]
    for m in ['fixed','adaptive','random']:
        initial=meanpath('adaptive','initial')
        j=meanpath(m,'shock') if m!='fixed' else 0
        g=meanpath(m,'between_gain') if m!='fixed' else initial-mean(fx)
        final=meanpath(m,'final') if m!='fixed' else mean(fx)
        assert abs(initial+j-g-final)<1e-9
        rows.append([m.capitalize()]+[f'{a:.4f}' for a in (initial,j,g,final)])
    y=table(y,['Policy','Start','Switches J','Recovery G','End'],rows,[.245,.15,.215,.22,.17],{1},height=21)
    y=para(y+9,f"The random policy incurred {meanpath('random','shock')-meanpath('adaptive','shock'):.4f} more nats of accumulated disruption than the adaptive policy. It recovered {meanpath('random','between_gain')-meanpath('adaptive','between_gain'):.4f} more between switches, leaving it {meanpath('random','final')-meanpath('adaptive','final'):.4f} nats behind. Fixed width still achieved the lowest final loss.")
    y=sub(y+12,'Scope and replication')
    y=para(y,'The six replays reproduced all original training losses, channel histories, scheduled validation losses and final full-suffix losses exactly. Forks used the next training batch only to audit retention. They never updated the original optimizer or influenced its selections.')
    y=note(y+10,'Source data come from the Tiny Shakespeare runs in the accompanying archive. Seeds 42–44 share a corpus and a monitoring panel. The replay is a follow-up analysis. It establishes no universal savings rate. The scores concern the tied embedding, while the actual swap affects the entire active network. The earlier dense rank-16 projection measures a different object.')
    finish(y)
with open('reference/curves.csv') as f:read_reference=list(csv.DictReader(f))
def scale():
    y=page(1,'Scaling result','Does the saving survive at 10 trillion?')
    y=block(y,'<b>The arithmetic scales. Matching the loss depends on the data.</b> For an example transformer with exactly 10 trillion stored weights, quarter width cuts matrix FLOPs per token by a factor of 15.37 at context 4,096. Two tasks with 10 trillion prediction targets give opposite answers about whether the narrow model can reach 2.30 nats.')
    y=sub(y+12,'The conditional scaling law')
    y=para(y,'Let D be the full width, w the active width, L the number of blocks, V the vocabulary size and T the context in use. For a standard 4× feedforward expansion and full attention products, the forward and backward matrix count per token is')
    y=equation(y+2,r'c(x)=72Lx^2+(12LT+6V)x=ax^2+bx.',29)
    y=para(y+3,'If both models reach the target, let m be the narrow model’s token count divided by the dense model’s count at that loss. Divide their total costs to obtain the saving S.')
    y=equation(y+3,r'S=\frac{c(D)}{m\,c(w)},\qquad w=D/4\quad\Longrightarrow\quad 4<\frac{c(D)}{c(w)}=16\frac{aD+b}{aD+4b}<16.',37)
    y=para(y+3,'Both coefficients are positive, proving the strict bounds. At equal token counts m is one, so the total number of tokens cancels. At equal loss m is a learning outcome. If the narrow model never reaches the target, it has no saving at that target.')
    y=sub(y+10,'A transformer with exactly 10 trillion parameters')
    y=para(y,'Take 333 blocks, 50,000 channels, 20,000 tokens in the vocabulary and 178,666 learned positions. The tied head shares the token table. Linear layers have no bias. Two layer norms per block and one final norm each have a scale and a bias. The count is')
    y=equation(y+2,r'P(x)=x(12Lx+V+T_{\max}+4L+2),\quad P(50{,}000)=10^{13}.',27)
    y=para(y+3,'Width 12,500 activates 626,875,000,000 parameters. The full bank remains stored. At context 4,096 a 5.13× saving requires m ≤ 2.99693 approximately. For 1,000×, the narrow model must match a 10-trillion-token run in at most 153,742,595,155 tokens, even before switching costs.')
    y=table(y+9,['Context','Dense FLOPs/token','Narrow FLOPs/token','Ratio'],[
        ['4,096','60,764,380,800,000','3,952,345,200,000','15.37×'],
        ['178,666','95,643,466,800,000','12,672,116,700,000','7.55×']],[.157,.341,.342,.16],height=20)
    y=note(y+10,'This is a constructed architecture. No 10-trillion-scale training run was performed. The proofs use real arithmetic. Pages 2–4 address representability and pages 5–8 report the smaller experiments.')
    finish(y)
def examples():
    y=page(2,'Construction','Two tasks with identical budgets')
    y=para(y,'Fix V = 20,000 symbols. Each input symbol occurs 500,000,000 times, giving exactly 10¹³ next-token prediction targets. Score each target using only its immediately preceding symbol. Each count table also specifies a stationary Markov source with uniform symbol probabilities, since it is symmetric with identical row sums.')
    y=sub(y+11,'A controlled change in the number of predictive classes')
    y=para(y,'Divide the symbols into disjoint groups of size g. For any input symbol, each next symbol from the same group has probability p, and each other symbol has probability q. Divide the following per-symbol counts by 500,000,000 to obtain these probabilities.')
    y=table(y+9,['Task','Group size','Same group','Other','Total per row'],[
        ['Paired','2','217,003,300','3,300','500,000,000'],
        ['Individual','1','407,984,601','4,601','500,000,000']],[.18,.16,.23,.15,.28],height=23)
    y=para(y+10,'The optimal mean cross-entropy is the conditional entropy H. Every predictor pays H plus a nonnegative average relative entropy. Both optimal losses are just below the same threshold.')
    y=equation(y+2,r'H=-gp\log p-(V-g)q\log q,\qquad \lambda=\log(p/q).',30)
    y=sub(y+10,'A constructive proof that the wide model fits both')
    y=para(y,'Let M = V/g and let e be a standard basis vector. Use the same embedding for every symbol in group k. Pad the following vector with zeros to the model width x ≥ M.')
    y=equation(y+1,r'u_k=e_k-\frac{1}{M}\sum_{i=1}^{M}e_i,\qquad u_k^\top u_j=\mathbf{1}_{k=j}-\frac{1}{M}.',41)
    y=para(y+3,'Set positional embeddings and the outputs of attention and feedforward branches to zero. The residual stream carries the input vector unchanged. Its coordinate mean is zero with variance v = (1 − 1/M)/x. Set the final normalization bias to zero and its gain to λ√(v + ε), where ε is the normalization constant.')
    y=para(y+8,'The normalized vector is now λ times the embedding. The tied head gives logits differing by λ between the two groups of outcomes, so their probability ratio is p/q. Normalization recovers every entry exactly. For the paired task M = 10,000, so width 12,500 also realizes the optimum.')
    y=note(y+10,'One way to construct these weights from the count table is to group identical rows and read off the two probabilities. This establishes existence. It gives no convergence-time estimate for AdamW.')
    finish(y)
def limit():
    y=page(3,'Quantitative proof','A loss floor for a narrow output layer')
    y=para(y,'Consider the individual-symbol task. Let P denote its conditional probability matrix. A frozen predictor returns Q using one affine softmax head of width w, even if its internal network is arbitrarily powerful. All logarithms of matrices below act entry by entry.')
    y=sub(y+10,'Theorem    /    Excess loss forced by the output width')
    y=equation(y+1,r'\mathcal{L}(Q)-H\ \geq\ \frac{(V-w-2)_+}{V}\,q\left(\lambda-1+e^{-\lambda}\right).',37)
    y=para(y+4,'<b>Step 1. Count the missing directions.</b> Let C subtract the row mean under right multiplication. Log probabilities equal logits minus one constant per row. Multiplying by C removes these constants. The hidden features have w columns and a bias can add one rank.')
    y=equation(y+3,r'C=I-\mathbf{1}\mathbf{1}^\top/V,\qquad (\log P)C=\lambda C,\qquad \mathrm{rank}((\log Q)C)\leq w+1.',27)
    y=para(y+3,'Let Π project orthogonally onto the intersection of the kernel of (log Q)C and the subspace perpendicular to the all-ones vector. This intersection has dimension at least V − w − 2. Put A = log Q − log P. Since CΠ = Π, we have AΠ = −λΠ. For each row i this implies')
    y=equation(y+2,r'\|A_{i,:}\|_2^2\geq\|(A\Pi)_{i,:}\|_2^2=\lambda^2\Pi_{ii},\qquad 0\leq\Pi_{ii}\leq 1.',27)
    y=para(y+5,'<b>Step 2. Convert the discrepancy into loss.</b> Set f(t) = exp(t) − 1 − t. Each row of Q and P sums to one. Adding their difference to the expression for relative entropy gives')
    y=equation(y+2,r'\mathcal{L}(Q)-H=\frac{1}{V}\sum_{i,j}P_{ij}f(A_{ij}),\quad f(t)\geq f(-\lambda)\min\{1,t^2/\lambda^2\}.',38)
    y=para(y+3,'For |t| ≤ λ the inequality follows from the integral below by replacing t in the exponential by −λ. Outside that interval use monotonicity on either side of zero and f(λ) ≥ f(−λ).')
    y=equation(y+1,r'f(t)=t^2\int_0^1(1-s)e^{st}\,ds.',35)
    y=para(y+5,'Sum the truncated squares across each row. Their sum is at least the minimum of one and the untruncated sum, hence at least Π[i,i]. Every entry of P is at least q. Summing the diagonal of Π gives its dimension. Substitution yields the stated bound.')
    y=note(y+10,'The positive part in the theorem is zero when w ≥ V − 2. The rank obstruction is the softmax bottleneck. The inequality above quantifies its loss cost for this particular family of conditional probabilities. See page 4 for the source and verification.')
    finish(y)
def certificate():
    y=page(4,'Verification and scope','One target, opposite outcomes')
    y=para(y,'For individual symbols, the shared affine output layer misses at least 20,000 − 12,500 − 2 = 7,498 directions. Substituting the exact counts into the theorem gives a loss increase of at least 0.00003585312 nats. That exceeds the dense model’s margin below 2.30.')
    y=table(y+11,['Source','Wide optimum','Narrow result','Can reach 2.30?'],[
        ['Paired','2.298923489','2.298923489','Yes'],
        ['Individual','2.299988371','≥ 2.300024224','No']],[.20,.235,.30,.265],{1},height=24)
    y=note(y+6,'Loss in nats per prediction. The optima are rounded for display. The lower bound is rounded down. Both cases use the same architecture, nominal parameter count and number of prediction targets.')
    y=sub(y+10,'What this disproves')
    y=para(y,'No rule that ends with a single fixed width-12,500 affine softmax head can guarantee the target across these two sources. This includes any training-time choice of active channels that freezes one such head for evaluation. A per-input mixture, a nonlinear decoder or a return to full width changes the hypothesis and requires separate cost accounting.')
    y=sub(y+10,'Longer contexts and fresh data')
    y=para(y,'The finite count-table result scores one-symbol contexts. For the stationary Markov source, the population claim holds with longer histories too. Conditional on the final token, the next-token distribution is independent of earlier history. Average the hidden state given that token. An affine head maps this average to the mean logits.')
    y=para(y+7,'Cross-entropy is convex in logits because the Hessian of log-sum-exp is a categorical covariance matrix. Jensen’s inequality shows that replacing each state by its conditional mean cannot increase expected loss. These V mean states satisfy the same rank proof. This argument does not assume that a memorized finite sequence has the Markov property.')
    y=sub(y+10,'How to check the numerical separation')
    y=para(y,'The standard-library verifier bounds logs by rational arithmetic. Reduce the argument to [1, 2] by powers of two. With t = (x − 1)/(x + 1), sum the first 32 terms of the series for log x. A geometric tail bounds the remainder.')
    y=equation(y+2,r'0\leq\log x-2\sum_{j=0}^{31}\frac{t^{2j+1}}{2j+1}\leq\frac{2t^{65}}{65(1-t^2)}.',40)
    y=note(y+8,'Related work     Z. Yang, Z. Dai, R. Salakhutdinov and W. W. Cohen, “Breaking the Softmax Bottleneck: A High-Rank RNN Language Model,” ICLR 2018. arXiv:1711.03953.')
    c.linkURL('https://arxiv.org/abs/1711.03953',(M,H-y-2,R,H-y+27),relative=0)
    finish(y)
scale()
examples()
limit()
certificate()
main()
selection()
changes()
cumulative()
c.save()
