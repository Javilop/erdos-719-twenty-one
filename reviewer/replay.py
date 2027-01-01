"""Independent FinalSearch integration tests for u3qaa6, Python 3.12.

The exclusion algorithm belongs to the EPAD reviewers. This driver authenticates
its published bytes, regenerates their catalogue, and cross-checks the records
against the sizes in this project's ten-row verifier. Never renumber or edit a log.
"""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time
from urllib.request import urlopen

REVISION = '116e5436e9dcfbec04ab586cb170b35b8d062afe'
SOURCE = 'https://raw.githubusercontent.com/pw/erdosproblemaday-verification/' + REVISION + '/719/u3qaa6-finalsearch/'
FILES = {
    "ex.py": "bfffff5d54f3f6c6253b0c2e01a6d0e8d382bf0c01e0935a26ce8950162e3d62",
    "prop.py": "e21a88edb5fc66a66c29fc19f23e8c8c013c4eeff8322966290ab2a012d7a2b7",
    "stage.py": "f78fdf1b24358a7dd34f26c870fb2f3a273e54ac4cdb12ba72b95aa424d771d2",
    "chunk.sh": "e9edae853168ddecc22071fc1a22c7237893a2a5cd5eeab43396823c21ab81a0",
    "CATALOGUE.sha256": "30369d4519a08394285e14391b7761da5effa1eb9c7d03db6de9b1d1693eb838",
    "hashes_frozen.txt": "e662b00e2e6932323d6fb25b83f052e894aa9bfa99b7eafdfebc54725a1b8049",
}
CATALOGUES = {
    12: "2019bc93008e4dff823e5fe6744625a8ee3ad415ff4c83c188d35c2c012cea7f",
    13: "c83b50fe6543d407ab68b4b0a02f3d27ba7c47477ef04bfabd5cfedc17c7eca4",
    14: "82bc03d4a7c4922d521ae1242fa4248b4f87c83cc506a740f3295cb5a36c051e",
    15: "138f6582a7be6d4f906f4967bb7cc3dca8e521bfe6a96ccf282c05864f29ff7c",
    16: "568ac04b90c260e353b685a9a033ce9e17922ce16b1128842fc0098c4872d7d0",
    17: "6c5c8bf44a6cc5674d70fd9dc227edd1599715e3b882a7a0fd37f2bee3c2a5cb",
    18: "ddf9789969912381d740ab9fac86204c6ddec4b2455a731485abe26079ab4472",
    19: "672ec14d75f3478ba00cfd5096585826c14c9b3d95c8ff1f33c5aca6963b3f09",
    20: "c3f65b0227c70cd9283f45ff07a559cf168177a032600af60e3bea1b259b593a",
    21: "98e1c3b66c51c62871c64a95c64749b4380aad5f608a7b9f1496576a6e473d1e",
}
SIZE = dict(enumerate((4,328,11291,102338,368144,680217,758705,565313,
                       300850,118946,35423,7651,1037), 9))
START = {p: (410937 if p == 14 else 0) for p in range(14,22)}
SPLIT = {14:4, 15:16, 16:16, 17:16, 18:4, 19:2, 20:1, 21:1}
FULL = [(p,r,k) for p,k in SPLIT.items() for r in range(k)]
PILOT = [(14,0,50000),(15,0,50000),(16,0,25000),(17,0,5000),
         (18,0,10000),(19,0,2300),(20,0,520),(21,0,103)]
# Interleave successive residues of one order to share the catalogue across four cores.
GROUPS = {'pilot': PILOT, **{f'b{i//4:02}':FULL[i:i+4] for i in range(0,len(FULL),4)}}
OK = {b'EXCL',b'EXCL1',b'EXCL2'}
STAMP = re.compile(rb' [0-9]+\.[0-9]{3}( |$)')
HERE = Path(__file__).resolve().parent


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sha(path):
    with path.open('rb') as f:
        return sha256_stream(f)


def sha256_stream(f):
    digest = sha256()
    for block in iter(lambda: f.read(1048576), b''):
        digest.update(block)
    return digest.hexdigest()


def indices(item):
    p,r,k = item
    check(p in START and 0 <= r < k, 'invalid selector')
    return range(START[p]+r, SIZE[p], k)


def stem(item):
    return 'chunk_%d_%d_%d' % item


def plan():
    tree = ast.parse((HERE.parent/'ci'/'triples.py').read_text())
    reference = next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
                     and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='BY_ORDER')
    check(SIZE == dict(enumerate(reference,9)), 'order counts changed')
    check(len(FULL)==len(set(FULL))==60 and len(GROUPS)==16, 'manifest')
    for p,k in SPLIT.items():
        check({r for q,r,t in FULL if q==p and t==k} == set(range(k)), 'incomplete residues')
    past = sum(SIZE[p] for p in range(9,14)) + START[14]
    left = sum(len(indices(i)) for i in FULL)
    check(past == 893042 and left == 2057205 and past + left == sum(SIZE.values()) == 2950247,
          'mismatch between the two separately ordered catalogues')
    print('Independent review, previous classes:',past,'remaining:',left,
          'pilot sample (not counted):',sum(len(indices(i)) for i in PILOT), flush=True)


def setup(work, chunks):
    check(not Path('/home/exedev/MathDyad/subs-1228/D30K/own').exists(), 'unexpected upstream import path')
    work.mkdir(parents=True,exist_ok=False)
    for name,pin in FILES.items():
        for attempt in range(3):
            try:
                with urlopen(SOURCE+name, timeout=30) as f:
                    check(f.geturl()==SOURCE+name, 'upstream redirect')
                    data=f.read(60000)
                break
            except OSError:
                if attempt==2:
                    raise
                time.sleep(3*(attempt+1))
        check(sha256(data).hexdigest()==pin, 'frozen byte mismatch: '+name)
        (work/name).write_bytes(data)
        print(name,pin)
    check(sys.version_info[:2]==(3,12),'use Python 3.12')
    (work/'cat').mkdir()
    for p in sorted({i[0] for i in chunks}):
        f=work/'cat'/f'p{p}.g6'
        with f.open('xb') as out:
            sp.run(['nauty-genbg','-c','-Z1','-d1:3','-D10:3',str(p),'10','30:30'],stdout=out, check=True)
        check(sha(f)==CATALOGUES[p], 'catalogue digest for p='+str(p))
        with f.open('rb') as fh:
            check(sum(1 for _ in fh)==SIZE[p], 'catalogue size')
        print('Catalogue',p,SIZE[p],CATALOGUES[p],flush=True)


def validate(folder,item):
    p,r,k=item
    log=folder/(stem(item)+'.log')
    head=folder/(stem(item)+'.head')
    check(all(f.is_file() and not f.is_symlink() for f in (head,log)), 'unsafe or missing file')
    lines=head.read_text('ascii').splitlines()
    check(len(lines)>=9 and lines[0]==f'chunk P={p} R={r} K={k} base={START[p]}',head.name)
    digests=[FILES[n]+'  '+n for n in ('ex.py','prop.py','stage.py')]
    check(lines[1:5]==digests+[CATALOGUES[p]+f'  cat/p{p}.g6'],'program or catalogue digest')
    h=sha256()
    raw=sha256()
    elapsed=0.0
    count=0
    with log.open('rb') as stream:
        for i in indices(item):
            line=stream.readline(65537)
            check(len(line)<=65536 and line.endswith(b'\n') and b'\r' not in line and b'\0' not in line,
                  'missing or malformed row '+str(i))
            fields=line.split()
            check(len(fields)>=4 and fields[0]==str(i).encode() and fields[1]==str(p).encode(),
                  'wrong order or index '+str(i))
            if fields[2] not in OK:
                print('REVIEW:',stem(item),repr(line[:1300]),flush=True)
                raise ValueError('not excluded')
            t=4 if fields[2]==b'EXCL1' else 3
            check(len(fields)>t and re.fullmatch(rb'[0-9]+\.[0-9]{3}',fields[t]), 'timing')
            elapsed+=float(fields[t])
            raw.update(line)
            h.update(STAMP.sub(rb'\1',line,count=1))
            count+=1
        check(not stream.read(1), 'extra row')
    check(lines[5:8]==['lines '+str(count),'verdicts_sha256 '+h.hexdigest(),'not_excluded 0'],
          'log/head mismatch '+log.name)
    check(lines[8].startswith('pysat 1.9.dev7 python 3.12.'), 'unexpected solver')
    return dict(p=p,r=r,k=k,base=START[p],start=START[p]+r,stop=SIZE[p],count=count,
                log=raw.hexdigest(),head=sha(head),verdicts=h.hexdigest(),solver=lines[8],
                catalogue=CATALOGUES[p],seconds=round(elapsed,3))

def execute(work,out,item):
    log=work/(stem(item)+'.log')
    begin=time.monotonic()
    print('Start',stem(item),'expected',len(indices(item)),flush=True)
    env={k:os.environ[k] for k in ('PATH','HOME','VIRTUAL_ENV') if k in os.environ}
    env.update(LC_ALL='C',PYTHONDONTWRITEBYTECODE='1',PYTHONNOUSERSITE='1',
               PYTHONHASHSEED='0',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    cmd=['bash','chunk.sh',*map(str,item)]
    with sp.Popen(cmd,cwd=work,env=env) as proc:
        offset=0
        while proc.poll() is None:
            if log.is_file():
                with log.open('rb') as f:
                    f.seek(offset)
                    for line in f:
                        if not line.endswith(b'\n'):
                            break
                        pieces=line.split()
                        if len(pieces)>2 and pieces[2] not in OK:
                            print('::error::Review '+stem(item)+' '+repr(line[:1100]),flush=True)
                        offset+=len(line)
            time.sleep(2)
        rc=proc.wait()
    for ext in ('.log','.head'):
        f=work/(stem(item)+ext)
        if f.is_file():
            shutil.copyfile(f,out/f.name)
    check(rc==0,stem(item)+' exit '+str(rc))
    record=validate(out,item)
    print('Verified',stem(item),'classes',record['count'],'wall seconds',
          round(time.monotonic()-begin,3),flush=True)
    return record


def sample(work,out,item):
    p,_,_=item
    lines=(out/(stem(item)+'.log')).read_bytes().splitlines(keepends=True)
    offset=len(lines)//2
    i=indices(item)[offset]
    fresh=sp.check_output(['python3','stage.py',f'cat/p{p}.g6',str(i),'1000000000','sat'],cwd=work)
    check(STAMP.sub(rb'\1',fresh,count=1)==STAMP.sub(rb'\1',lines[offset],count=1),
          'direct sample mismatch')
    print('Recomputed single class',p,i,'matching apart from time')


def bundle(out,mode):
    chunks=PILOT if mode=='pilot' else FULL
    expected={stem(i)+suffix for i in chunks for suffix in ('.head','.log')}
    check(set(f.name for f in out.iterdir())==expected,'unexpected bundle')
    rows=[validate(out,i) for i in chunks]
    count=sum(row['count'] for row in rows)
    check(count==sum(len(indices(i)) for i in chunks),'wrong total')
    manifest={'mode':mode,'revision':REVISION,'files':FILES,'classes':count,'chunks':rows}
    content=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
    target=out.parent/('manifest-'+mode+'.json')
    target.write_bytes(content)
    print('Exact coverage of',count,'classes in',len(rows),'chunks')
    print('Canonical manifest sha256',sha256(content).hexdigest())
    print('Seconds from raw timing fields',round(sum(x['seconds'] for x in rows),3))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['plan','group','collect'])
    parser.add_argument('--mode',choices=['pilot','remaining'],default='pilot')
    parser.add_argument('--group',choices=GROUPS)
    parser.add_argument('--output',type=Path,default=Path('output'))
    parser.add_argument('--work',type=Path,default=Path('scratch'))
    args=parser.parse_args()
    plan()
    if args.action=='collect':
        bundle(args.output,args.mode)
    if args.action=='group':
        check(args.group in GROUPS,'select one group')
        chunks=GROUPS[args.group]
        work,out=args.work.resolve(),args.output.resolve()
        out.mkdir(exist_ok=False)
        setup(work,chunks)
        jobs=min(4,len(chunks),os.cpu_count() or 1)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(lambda item:execute(work,out,item), chunks))
        if args.group=='pilot':
            for item in chunks:
                sample(work,out,item)
            bundle(out,'pilot')


if __name__=='__main__':
    main()
