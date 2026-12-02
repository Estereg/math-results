import json,sys,glob,hashlib,urllib.request as U,datetime,pathlib
D=pathlib.Path(__file__).resolve().parent.parent
wid=sys.argv[1]; url='https://api.openalex.org/works/'+wid
raw=U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=40).read().decode()
(D/'dl-api'/('oa-work-'+wid.replace('/','_').replace(':','_')+'.json')).write_text(raw)
open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\topenalex-work\t{wid}\tok\n")
j=json.loads(raw)
for k in ['id','title','publication_date','type','doi','authorships','primary_location','locations','abstract_inverted_index','referenced_works','cited_by_count','created_date']:
  v=j.get(k)
  if k=='abstract_inverted_index' and v:
    w={};[w.__setitem__(p,t) for t,ps in v.items() for p in ps];v=' '.join(w[i] for i in sorted(w))
  if k=='authorships' and v: v=[(a['author']['display_name'],[i.get('display_name') for i in a.get('institutions',[])]) for a in v]
  if k=='locations' and v: v=[(l.get('landing_page_url'),l.get('pdf_url'),(l.get('source') or {}).get('display_name')) for l in v]
  if k=='primary_location' and v: v=(v.get('landing_page_url'),(v.get('source') or {}).get('display_name'))
  print(k,':',json.dumps(v,ensure_ascii=False)[:2500])
