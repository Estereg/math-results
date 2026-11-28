import urllib.request as r, urllib.parse as u,json,time
from pathlib import Path
D=Path(__file__).parent
names=['Monte Carlo studies of polymer chain dimensions in the melt','The Hamiltonian path graph is connected for simple s,t paths in rectangular grid graphs','Note on Hamilton Circuits','Some Theorems on Abstract Graphs','Complexity of Hamiltonian Cycle Reconfiguration','Hamiltonian Square-Paths','Hamiltonian circuits in random graphs','A method in graph theory','Unbiased sampling of lattice Hamilton path ensembles','Secondary structures in long compact polymers','A sufficient condition for cyclability in directed graphs','The pivot algorithm: A highly efficient Monte Carlo method for the self-avoiding walk','Switch-Based Markov Chains for Sampling Hamiltonian Cycles in Dense Graphs','Reconfiguration of Spanning Trees with Degree Constraint or Diameter Constraint','Monte Carlo simulation of a hypercubic lattice polymer with explicit vacancies','Hamiltonian paths through a cubic lattice','Hamiltonian cycles and uniquely edge colourable graphs','1-complex s,t Hamiltonian paths structure and reconfiguration in rectangular grids']
with open(D/'biblio.log','w') as f:
 for i,name in enumerate(names):
    h='https://api.crossref.org/works?'+u.urlencode({'query.title':name,'rows':2})
    try:
        b=r.urlopen(h,timeout=12).read()
        (D/'dl-records'/f'bib{i}.json').write_bytes(b)
        hits=json.loads(b)['message']['items']
        s='; '.join(str([x.get(k) for k in ['title','DOI','published','container-title','volume','issue','page','article-number']])+str([v.get('family','') for v in x.get('author',[])]) for x in hits)
    except Exception as e:s=repr(e)
    print(name,h,s,sep=' | ',file=f,flush=True);time.sleep(1.3)
