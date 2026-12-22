"""Check saved models, validate the final monitoring score, or sample text."""
import argparse,json
from pathlib import Path
import torch
from train import GPT,evaluate,data,batches,T,SEEDS,runs,tag
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--sample',help='name of the model to sample from, e.g. 42_128_adaptive_100')
    p.add_argument('--root',type=Path,default=Path('results'))
    p.add_argument('--full',action='store_true',help='also check every final validation target')
    args=p.parse_args()
    torch.set_num_threads(1)
    tr,va,chars=data()
    _,mon,whole=batches(tr,va,SEEDS[0])
    n=0;err=0
    for s in SEEDS:
        for job in runs(s):
            ident=tag(*job)
            if args.sample and args.sample!=ident:continue
            folder=args.root/ident
            saved=torch.load(folder/'final.pt',map_location='cpu',weights_only=True)
            assert saved['width']==job[1] and saved['alphabet']==chars
            model=GPT(job[1])
            model.load_state_dict(saved['state'],strict=True)
            if args.sample:
                torch.manual_seed(0);model.eval()
                seq=torch.tensor([[chars.index('\n')]])
                with torch.no_grad():
                    for _ in range(350):
                        probs=model(seq[:,-T:])[:,-1,:].softmax(-1)
                        seq=torch.cat((seq,torch.multinomial(probs,1)),1)
                print(''.join(chars[i] for i in seq[0]))
                return
            record=json.loads((folder/'result.json').read_text())
            err=max(err,abs(record['curve'][-1]['loss']-evaluate(model,mon)))
            if args.full:err=max(err,abs(record['full_validation_loss']-evaluate(model,whole)))
            assert err<2e-6,ident
            n+=1
    assert n==66, 'Unknown sample name or missing file'
    print(n,'models checked. Maximum absolute validation difference',err,'full suffix included',args.full)
if __name__=='__main__':main()
