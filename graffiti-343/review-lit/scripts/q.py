"""Literature query helper. Usage: q.py SOURCE QUERY [n]. Logs to ../queries.log, saves raw to ../dl-api/."""
import sys, json, re, hashlib, time, urllib.parse as P, urllib.request as U, pathlib, datetime
D = pathlib.Path(__file__).resolve().parent.parent
UA = {'User-Agent': 'math-literature-check/1.0'}
def get(url):
    return U.urlopen(U.Request(url, headers=UA), timeout=40).read().decode('utf-8', 'replace')
src, q = sys.argv[1], sys.argv[2]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 25
e = P.quote(q)
if src == 'zb':   url = f'https://api.zbmath.org/v1/document/_search?search_string={e}&page=0&results_per_page={n}'
elif src == 'ax': url = f'https://export.arxiv.org/api/query?search_query={e}&max_results={n}'
elif src == 'cr': url = f'https://api.crossref.org/works?query.bibliographic={e}&rows={n}&select=DOI,title,author,container-title,issued'
elif src == 'oa': url = f'https://api.openalex.org/works?search={e}&per-page={n}'
elif src == 'ss': url = f'https://api.semanticscholar.org/graph/v1/paper/search?query={e}&limit={n}&fields=title,year,venue,authors,externalIds,abstract'
elif src == 'zen': url = f'https://zenodo.org/api/records?size={n}&q={e}'
else: url = q
try:
    raw = get(url); ok = 'ok'
except Exception as ex:
    raw = ''; ok = f'ERR {ex}'
h = hashlib.sha1(url.encode()).hexdigest()[:10]
(D / 'dl-api' / f'{src}-{h}.txt').write_text(raw)
out = []
try:
    if src == 'zb':
        j = json.loads(raw); tot = j.get('status', {}).get('nr_total_results')
        for r in j.get('result', []):
            t = r.get('title', {}).get('title') if isinstance(r.get('title'), dict) else r.get('title')
            au = '; '.join(a.get('name', '') for a in r.get('contributors', {}).get('authors', []))
            so = r.get('source', {}).get('series', [{}])
            yr = r.get('year'); zid = r.get('identifier')
            out.append(f'{zid} | {yr} | {au} | {t}')
    elif src == 'ax':
        tot = re.findall(r'<opensearch:totalResults[^>]*>(\d+)', raw)
        for ent in raw.split('<entry>')[1:]:
            t = re.sub(r'\s+', ' ', re.search(r'<title>(.*?)</title>', ent, re.S).group(1))
            i = re.search(r'<id>(.*?)</id>', ent).group(1)
            au = '; '.join(re.findall(r'<name>(.*?)</name>', ent))
            out.append(f'{i} | {au} | {t}')
    elif src == 'cr':
        j = json.loads(raw); tot = j['message']['total-results']
        for r in j['message']['items']:
            au = '; '.join((a.get('given','')+' '+a.get('family','')) for a in r.get('author', []))
            yr = r.get('issued', {}).get('date-parts', [[None]])[0][0]
            out.append(f"{r['DOI']} | {yr} | {au} | {(r.get('title') or [''])[0]} | {(r.get('container-title') or [''])[0]}")
    elif src == 'oa':
        j = json.loads(raw); tot = j['meta']['count']
        for r in j['results']:
            au = '; '.join(a['author']['display_name'] for a in r.get('authorships', []))
            out.append(f"{r['id']} | {r.get('publication_year')} | {au} | {r.get('title')} | doi={r.get('doi')} | cited_by={r.get('cited_by_count')}")
    elif src == 'ss':
        j = json.loads(raw); tot = j.get('total')
        for r in j.get('data', []):
            au = '; '.join(a['name'] for a in r.get('authors', []))
            out.append(f"{r['paperId']} | {r.get('year')} | {au} | {r.get('title')} | {r.get('venue')} | {r.get('externalIds')}")
    elif src == 'zen':
        j = json.loads(raw); tot = j['hits']['total']
        for r in j['hits']['hits']:
            out.append(f"{r.get('doi')} | {r['metadata'].get('publication_date')} | {r['metadata'].get('title')}")
    else:
        tot = len(raw)
except Exception as ex:
    tot = f'parse-error {ex}'
with open(D / 'queries.log', 'a') as f:
    f.write(f"{datetime.datetime.now(datetime.UTC).replace(tzinfo=None).isoformat()}Z\t{src}\t{q}\t{ok}\ttotal={tot}\traw=dl-api/{src}-{h}.txt\n")
print(f'== {src} [{q}] {ok} total={tot}')
for o in out: print('  ', o)
if src not in ('zb','ax','cr','oa','ss','zen'): print(raw[:3000])
