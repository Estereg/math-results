from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urlencode
import urllib.request as req, urllib.error as err
import json, re, subprocess
from html import unescape
from xml.etree import ElementTree as ET
D=Path(__file__).resolve().parent
dl=D/'dl-records'
jobs=[]
def add(site,url,qs):
    for q,p in qs: jobs.append((site,q,url+'?'+urlencode(p)))
Q=['backbite Hamiltonian paths','Hamiltonian path reconfiguration Dirac','Hamiltonian cycle switch dense graphs','Pósa rotation connectivity','Hamiltonian path reconfiguration Ore degree sum']
add('Crossref','https://api.crossref.org/works',[(q,{'query.bibliographic':q,'rows':8}) for q in Q+['Monte Carlo studies of polymer chain dimensions in the melt','Switch-based Markov Chains for Sampling Hamiltonian Cycles in Dense Graphs','The Hamiltonian Path Graph is Connected for Simple s,t Paths in Rectangular Grid Graphs','Note on Hamilton circuits','Some theorems on abstract graphs','Complexity of Hamiltonian cycle reconfiguration','Hamiltonian square-paths','Hamiltonian circuits in random graphs','A method in graph theory Bondy Chvatal','Unbiased sampling of lattice Hamilton path ensembles','Secondary structures in long compact polymers']])
add('OpenAlex','https://api.openalex.org/works',[(q,{'search':q,'per_page':8}) for q in Q])
add('Semantic Scholar','https://api.semanticscholar.org/graph/v1/paper/search',[(q,{'query':q,'limit':6,'fields':'title,url,year'}) for q in Q[:2]])
add('zbMATH','https://api.zbmath.org/v1/document/_search',[(q,{'search_string':q,'results_per_page':8}) for q in ['ti: Hamiltonian path graph','ti: reconfiguration of Hamiltonian paths','ti: Hamiltonian cycles & ti: switch']])
add('arXiv API','https://export.arxiv.org/api/query',[(q,{'search_query':q,'max_results':12}) for q in ['ti:"Hamiltonian" AND (ti:reconfiguration OR ti:"path graph")','abs:backbite AND abs:Hamiltonian','all:"Pósa rotation" AND all:connectivity','(abs:reconfiguration OR abs:"switch chain") AND abs:Hamiltonian AND (abs:Dirac OR abs:Ore)','id:2610.05068']])
add('Scholar','https://scholar.google.com/scholar',[(q,{'q':q}) for q in Q[:2]])
for site in ['math','mathoverflow']:
    add(site,'https://api.stackexchange.com/2.3/search/advanced',[(q,{'q':q,'site':site,'pagesize':8}) for q in ['backbite','Hamiltonian path reconfiguration','Hamiltonian path rotation']])
add('Zenodo','https://zenodo.org/api/records',[(q,{'q':q,'size':8}) for q in ['"backbite" AND "Hamiltonian"','"2610.05068"']])
add('OEIS','https://oeis.org/search',[(q,{'q':q,'fmt':'json'}) for q in ['backbite','Hamiltonian paths in a grid']])
add('DBLP proceedings','https://dblp.org/search/publ/api',[(q,{'q':q,'format':'json','h':10}) for q in ['Hamiltonian path graph','Hamiltonian reconfiguration']])
def strip(s):return unescape(re.sub('<[^>]+>',' ',s)).strip()
def parse(site,b):
    def fmt(x):return ' '.join(str(x).split())
    if site=='arXiv API':
        root=ET.fromstring(b); ns={'a':'http://www.w3.org/2005/Atom'}
        return '; '.join(fmt(e.find('a:title',ns).text)+' '+e.find('a:id',ns).text for e in root.findall('a:entry',ns)) or '0 entries'
    if site=='Scholar':
        s=b.decode(errors='replace'); h=re.findall(r'<h3[^>]*class="gs_rt"[^>]*>(.*?)</h3>',s,re.S)
        return '; '.join(strip(x) for x in h) or 'no parseable results (challenge or unavailable)'
    a=json.loads(b)
    if site=='Crossref':return '; '.join(fmt((w.get('title')or [''])[0])+' '+w['DOI'] for w in a['message']['items'])
    if site=='OpenAlex':return '; '.join(fmt(w['display_name'])+' '+str(w['doi']) for w in a['results'])
    if site=='Semantic Scholar':return '; '.join(w['title'] for w in a['data'])
    if site=='DBLP proceedings':return '; '.join(str(w['info']['title']) for w in a['result']['hits'].get('hit',[]))
    if site in ['math','mathoverflow']:return '; '.join(unescape(w['title'])+' '+w['link'] for w in a['items']) or '0 hits'
    if site=='Zenodo':return '; '.join(w['metadata']['title'] for w in a['hits']['hits']) or '0 hits'
    if site=='zbMATH':return '; '.join(str(w.get('title'))+' '+str(w.get('id')) for w in a['result']) or '0 hits'
    return fmt(str(a))[:700]
def run(job):
    i,(site,q,url)=job
    try:
        with req.urlopen(req.Request(url,headers={'User-Agent':'LiteratureAudit/1.0'}),timeout=18) as f: b=f.read()
        (dl/f'{i:03d}.dat').write_bytes(b)
        out=parse(site,b)
    except Exception as e:out=type(e).__name__+': '+str(e)
    return f'{i:03d} | {site} | {q} | {url} | {out or "0 records parsed"}\n'
with ThreadPoolExecutor(5) as p: lines=list(p.map(run,enumerate(jobs)))
(D/'queries.log').write_text('Literature audit 2026-11-28. Records are ranked first pages, not bulk dumps.\n'+''.join(lines))
