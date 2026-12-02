import json,sys,urllib.parse as P,urllib.request as U,datetime,pathlib,time
D=pathlib.Path(__file__).resolve().parent.parent
wid=sys.argv[1]; label=sys.argv[2]
url=f'https://api.openalex.org/works?filter=cites:{wid}&per-page=200&select=id,title,publication_year,doi,authorships'
j=json.loads(U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=60).read())
(D/'dl-api'/f'citers-{label}.json').write_text(json.dumps(j))
open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\topenalex-citers\t{wid} ({label})\tok\tn={j['meta']['count']}\n")
print('##',label,wid,'citing works:',j['meta']['count'])
for r in sorted(j['results'],key=lambda r:r['publication_year'] or 0):
  print('  ',r['publication_year'],'|',(r['title'] or '')[:120],'|',', '.join(a['author']['display_name'] for a in r['authorships'][:3]),'|',r['doi'])
