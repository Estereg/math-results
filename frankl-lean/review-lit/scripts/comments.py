import sys, re, html
from html.parser import HTMLParser
src=open(sys.argv[1],encoding='utf-8',errors='replace').read()
# split on comment li elements
parts=re.split(r'<li[^>]*id="(?:li-)?comment-(\d+)"', src)
def strip(s):
    s=re.sub(r'<script.*?</script>','',s,flags=re.S)
    s=re.sub(r'<img[^>]*alt="([^"]*)"[^>]*>',r' \1 ',s)
    s=re.sub(r'<[^>]+>',' ',s)
    return ' '.join(html.unescape(s).split())
# post body
body=parts[0]
m=re.search(r'<div class="entry[^"]*">(.*?)<div id="comments',body,re.S) or re.search(r'class="entry-content">(.*?)</article',body,re.S)
print('POST:', strip(m.group(1))[:200000] if m else strip(body)[:3000])
for i in range(1,len(parts),2):
    cid=parts[i]; c=parts[i+1]
    c=c.split('<ul class="children"')[0]
    a=re.search(r"<cite[^>]*>(.*?)</cite>",c,re.S)
    d=re.search(r'(\w+ \d{1,2}, \d{4} at [\d:]+ ?[ap]m)',c)
    t=re.search(r'<div class="comment-content">(.*?)</div>',c,re.S) or re.search(r'</cite>(.*)',c,re.S)
    print(f'\n### C{cid} | {strip(a.group(1)) if a else "?"} | {d.group(1) if d else "?"}')
    print(strip(t.group(1) if t else c)[:20000])
