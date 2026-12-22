"""Download the two public, pinned model revisions or check an existing local copy."""
from pathlib import Path
import json,sys,hashlib,shutil,urllib.request
base=Path(__file__).resolve().parent
target=Path(sys.argv[1]) if len(sys.argv)>1 else base/'models'
for model,c in json.loads((base/'checkpoints.json').read_text()).items():
    d=target/model
    d.mkdir(exist_ok=True,parents=True)
    for name,value in c['sha256'].items():
        p=d/name
        src=p if p.exists() else d/(name+'.part')
        if src!=p:
            with urllib.request.urlopen('https://huggingface.co/'+c['repo']+'/resolve/'+c['revision']+'/'+name,timeout=300) as f, src.open('wb') as out:
                shutil.copyfileobj(f,out)
        with src.open('rb') as f:
            if hashlib.file_digest(f,'sha256').hexdigest()!=value:
                raise ValueError('Digest mismatch: '+str(src))
        if src!=p:src.rename(p)
        print(model,name,'verified')
