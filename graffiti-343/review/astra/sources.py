"""Read-only checks of public mathematical sources. No credentials."""
import json, re, urllib.parse as P, urllib.request as U
def read(url):
    return U.urlopen(U.Request(url, headers={'User-Agent':'mathematical-reference-check'}), timeout=25).read().decode()
def js(url): return json.loads(read(url))
g='https://api.github.com/repos/'
for repo,rev in [('levzzz5154/open-problems-lean','5fac952e5e'),('Estereg/math-results','ca64beb')]:
    meta=js(g+repo); commit=js(g+repo+'/commits/'+rev)
    print(repo, meta['created_at'], 'currently private:',meta['private'],commit['sha'], commit['commit']['committer']['date'])
    print('commit REPORT.md present:', any(f['filename']=='graffiti-343/REPORT.md' for f in commit['files']))
    if repo.startswith('lev'):
        print('CI',[(x['conclusion'],x['html_url']) for x in js(g+repo+'/actions/runs?head_sha='+commit['sha'])['workflow_runs']])
        raw=read('https://raw.githubusercontent.com/'+repo+'/'+rev+'/Graffiti343.lean')
        print(re.search(r'theorem graffiti343.*? :=',raw,re.S)[0])
        for word in ['sorry','admit','axiom','native_decide']: print(word,len(re.findall(r'\b'+word+r'\b',raw)))
    else:
        print('public HEAD includes local Main.lean?',any(x['path']=='lean/Graffiti343/Main.lean' for x in js(g+repo+'/git/trees/HEAD?recursive=1')['tree']))
for n in [342,344]:
    repo='vjdad4m/maths'; path=f'graffiti-{n}/Proof{n}.lean'
    commit=js(g+repo+'/commits?path='+path)[-1]; rev=commit['sha']; raw=read(f'https://raw.githubusercontent.com/{repo}/{rev}/{path}')
    print(path,rev,commit['commit']['committer']['date'],re.search('theorem conjecture'+str(n)+r' .*? :=',raw,re.S)[0])
base='https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/'
for name,ids in [('conjectures',[332,342,343,344]),('definitions',[31,89,94,100,117]),('comments',[343])]:
    from pathlib import Path
    url=base+name+'.json'
    arr=next(iter(js(url).values())); local=next(iter(json.loads((Path(__file__).parent/'../../dl'/Path(name+'.json')).read_text()).values()))
    for i in ids:
        x=next(x for x in arr if x['id']==i); print(url,i,'same as local:',x==next(x for x in local if x['id']==i),x.get('status',''))
for a in ['"Graffiti.pc" AND "343"','"Graffiti.pc" AND "342"','"Graffiti.pc" AND "344"','"annihilation number" AND "complement of a tree"']:
    q=P.quote(a); url='https://zenodo.org/api/records?size=5&q='+q
    try: print('zenodo',a,js(url)['hits']['total'])
    except OSError as e: print('zenodo failed:',e)
    q=P.quote(' AND '.join('all:'+s for s in a.split(' AND ')))
    url='https://export.arxiv.org/api/query?search_query='+q+'&max_results=5'
    try: print('arxiv',a,re.findall(r'<opensearch:totalResults>(\d+)',read(url)))
    except OSError as e: print('arxiv failed:',e)
