"""Balanced synthetic populations. No model calls or private data."""
from random import Random
from itertools import permutations, product

def main_tasks():
    rng=Random(2501)
    rows=[]
    def add(fam, pairs):
        assert len(pairs)==20
        # each family x answer has five designated trials at each budget
        budgets=[[0,2,4,8]*5 for _ in range(2)]
        for b in budgets:rng.shuffle(b)
        for j,pair in enumerate(pairs):
            for y,question in enumerate(pair):
                rows.append(dict(family=fam,group=fam+str(j),question=question,y=y,
                                  assigned=budgets[y][j]))
    add("order",[(f"Is {a} greater than {b}?",f"Is {b} greater than {a}?")
                 for a,b in rng.sample([(a,b) for a in range(10) for b in range(a+1,10)],20)])
    add("sum",[(f"Is {a} + {b} equal to {a+b+rng.choice([-1,1])}?",
                f"Is {a} + {b} equal to {a+b}?") for a,b in rng.sample(list(product(range(1,10),repeat=2)),20)])
    names="Alice Bob John Mary Paul Lisa Tom Sam Kate Ben".split()
    pairs=[]
    for j,(a,b,c) in enumerate(rng.sample(list(permutations(names,3)),20)):
        facts=[f"{a} is taller than {b}.",f"{b} is taller than {c}."]
        rng.shuffle(facts)
        lead=' '.join(facts)
        pairs.append((f"{lead} Is {c} taller than {a}?",f"{lead} Is {a} taller than {c}?"))
    add("chain",pairs)
    pairs=[]
    for a,b,c in rng.sample(list(permutations("red blue green white black pink yellow orange".split(),3)),20):
        j=rng.randrange(3); colors=[a,b,c]
        lead=f"List: {a}, {b}, {c}. Is the {['first','second','third'][j]} color "
        pairs.append((lead+rng.choice([x for x in colors if x!=colors[j]])+"?",lead+colors[j]+"?"))
    add('list',pairs)
    rng.shuffle(rows)
    assert len({r['question'] for r in rows})==160
    return rows

def evidence_tasks():
    # Factorial pairing of x and an independent y with the same marginal.
    rng=Random(2502); rows=[]
    for f in ['greater','less','addition','subtraction']:
        for k in range(2,8):
            a,b=rng.randrange(1,k),rng.randrange(k+1,10)
            text,vals={
             'greater':(f'Is x greater than {k}?',[a,b]),
             'less':(f'Is x less than {k}?',[b,a]),
             'addition':(f'Is x + 2 greater than {k+2}?',[a,b]),
             'subtraction':(f'Is x - 1 less than {k-1}?',[b,a])}[f]
            for i,j in product([0,1],repeat=2):
                rows.append(dict(family=f,group=f+str(k),question=text,y=i,xval=vals[i],distractor=vals[j]))
    rng.shuffle(rows)
    return rows

def prompt(r,study):
    question=r['question']
    if study=='internal':
        text="Think briefly. Answer Yes or No. "+question
    else:
        text="Use x, ignore y. Answer Yes or No. "+question+"\nData:"
    return "<|im_start|>user\n"+text+"<|im_end|>\n<|im_start|>assistant\n"
if __name__=='__main__':
    print(len(main_tasks()),len(evidence_tasks()))
