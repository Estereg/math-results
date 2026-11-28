import sys, time, urllib.request, urllib.parse, os
out, q = sys.argv[1], sys.argv[2]
url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode({'search_query': q, 'sortBy':'submittedDate','sortOrder':'descending','max_results':'500'})
for attempt in range(6):
    try:
        req = urllib.request.Request(url, headers={'User-Agent':'lit-search-script/0.1'})
        data = urllib.request.urlopen(req, timeout=90).read()
        if data and b'<feed' in data:
            open(out,'wb').write(data); print('ok', len(data)); break
    except Exception as e:
        print('err', e, file=sys.stderr)
    time.sleep(10*(attempt+1))
else:
    print('FAILED')
