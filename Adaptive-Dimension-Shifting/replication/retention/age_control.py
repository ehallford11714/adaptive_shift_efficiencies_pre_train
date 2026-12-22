"""Follow-up at width 128. Replay each policy through its first switch,
then always replace only the cohort introduced on the preceding exchange.
Examples: python age_control.py 42 adaptive ; python age_control.py 43 random.
"""
from pathlib import Path
import torch,sys,os,json
here=Path(__file__).resolve().parent
os.chdir(here.parent/'study')
sys.path.insert(0,str(Path.cwd()))
import train as tr
from routing import Bank
def run(seed,policy):
    assert seed in tr.SEEDS and policy in ('adaptive','random')
    torch.set_num_threads(1)
    original=Bank.exchange
    def cohort(self,net,opt,step):
        previous=getattr(self,'last_admitted',None)
        if previous is not None:
            mask=torch.isin(self.idx,previous)
            assert mask.sum().item()==16
            self.ema.copy_((~mask).to(dtype=self.ema.dtype))
            old=self.method
            self.method='adaptive'
            event=original(self,net,opt,step)
            self.method=old
            assert set(event['retired'])==set(previous.tolist())
        else:
            event=original(self,net,opt,step)
        self.last_admitted=torch.tensor(event['incoming'])
        return event
    # The original driver calls observe before each optimizer step on the
    # adaptive branch. After the first switch no live score is needed.
    observe=Bank.observe
    def first_only(self,net):
        if not hasattr(self,'last_admitted'):observe(self,net)
    Bank.observe=first_only
    Bank.exchange=cohort
    key=tr.tag(seed,128,policy,100)
    root=here/'records'
    try:
        tr.run(seed,128,policy,100,root,None,tr.data(),save=False)
    finally:
        Bank.exchange=original
        Bank.observe=observe
    # Output filenames encode the policy at the first exchange.
    a=json.loads((root/key/'result.json').read_text())
    b=json.loads((Path('results')/key/'result.json').read_text())
    assert a['initial']==b['initial'] and a['stream']==b['stream']
    assert a['train_losses'][:200]==b['train_losses'][:200]
    assert a['shifts'][0]==b['shifts'][0]
    assert all(set(x['incoming'])==set(y['retired']) for x,y in zip(a['shifts'],a['shifts'][1:]))
    print('verified',key,a['full_validation_loss'],b['full_validation_loss'])
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
