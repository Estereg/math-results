import sys, os, time, json, urllib.request, urllib.parse, hashlib
C='cache'
def get(q, start=0):
    key=hashlib.md5(f"{q}|{start}".encode()).hexdigest()
    p=f"{C}/{key}.json"
    if os.path.exists(p): return json.load(open(p))
    url="https://oeis.org/search?"+urllib.parse.urlencode({'q':q,'fmt':'json','start':start})
    req=urllib.request.Request(url, headers={'User-Agent':'research-script/1.0'})
    d=urllib.request.urlopen(req, timeout=60).read().decode()
    open(p,'w').write(d); time.sleep(3)
    return json.loads(d)
if __name__=='__main__':
    q=sys.argv[1]; st=int(sys.argv[2]) if len(sys.argv)>2 else 0
    r=get(q,st)
    if isinstance(r,dict): r=r.get('results') or []
    for e in r or []:
        n="A%06d"%e['number']
        for sec in ('comment','formula'):
            for l in e.get(sec,[]):
                if 'onjecture' in l or 'mpirical' in l or 'pparently' in l:
                    print(n, e.get('time','')[:10], '|', e['name'][:70], '||', l[:400])
