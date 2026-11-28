from urllib.request import urlopen,Request
from urllib.parse import urlencode
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json,re
from xml.etree import ElementTree as E
D=Path(__file__).resolve().parent
jobs=[]
def add(site,url,**kw):jobs.append((site,url+('?' + urlencode(kw) if kw else '')))
for q in ['Hamiltonian path reconfiguration','Pósa rotation connectivity Dirac','backbite Hamiltonian path','Hamiltonian path edge exchange']:add('arXiv search full_text','https://arxiv.org/search/',query=q,searchtype='full_text',size=50)
for q in ['(cat:math.CO OR cat:cs.DM OR cat:cs.CC) AND (ti:Hamiltonian OR ti:Hamilton) AND (ti:reconfiguration OR abs:backbite OR ti:switch) AND submittedDate:[202501010000 TO 202611282359]','all:"bounded degree spanning tree" AND all:reconfiguration','all:"plane spanning path" AND all:reconfiguration']:add('arXiv Atom','https://export.arxiv.org/api/query',search_query=q,max_results=50)
for q in ['backbite','"backbite" in:readme','"Pósa rotations" Hamiltonian in:readme','"Hamiltonian path reconfiguration" in:readme']:add('GitHub repo search','https://api.github.com/search/repositories',q=q,per_page=100)
for q in ['backbite repo:google-deepmind/formal-conjectures','Kazazi repo:google-deepmind/formal-conjectures','kazazi_ore language:Lean','backbite language:Lean']:
 import subprocess
 p=subprocess.run(['gh','search','code',q,'--limit','40','--json','url'],capture_output=True,text=True)
 with open(D/'formal-search.log','a') as f:print(q,p.returncode,p.stdout,p.stderr,file=f)
add('Semantic Scholar fallback','https://api.semanticscholar.org/graph/v1/paper/ARXIV:2610.05068',fields='title,citations.title,references.title')
add('OpenAlex target','https://api.openalex.org/works/https://doi.org/10.48550/arxiv.2610.05068')
add('arXiv versions','https://arxiv.org/abs/2610.05068')
def go(job):
 i,(site,url)=job
 try:
  b=urlopen(Request(url,headers={'User-Agent':'LiteratureAudit/1.0'}),timeout=18).read()
  (D/'dl-records'/f'extra{i}.dat').write_bytes(b)
  if 'full_text' in site:
   s=b.decode('latin-1'); fragment=s.split('Full Text Search Results</h2>')[-1].split('function installSearch')[0]; msg=' '.join(re.sub('<[^>]+>',' ',fragment).split())[:240]+' | IDs: '+', '.join(dict.fromkeys(re.findall(r'arxiv.org/abs/([a-zA-Z0-9/.-]+)',fragment)))
  elif 'Atom' in site:
   msg='; '.join(x.find('{*}title').text.strip()+' '+x.find('{*}id').text for x in E.fromstring(b).findall('{*}entry')) or '0 entries'
  elif 'GitHub' in site:
   j=json.loads(b);msg=f"total {j['total_count']}; "+' '.join(x['full_name'] for x in j['items'])
  elif 'OpenAlex' in site:
   j=json.loads(b);msg=str((j['display_name'],j['id'],j['cited_by_count']))
  elif 'versions' in site:msg=str(re.findall(r'\[v\d+\]',b.decode())[-8:])
  else:msg=str(json.loads(b))[:3000]
 except Exception as e:msg=repr(e)
 return site+' | '+url+' | '+msg
with ThreadPoolExecutor(3) as pool:
 (D/'extra.log').write_text('\n'.join(pool.map(go,enumerate(jobs)))+'\n')
