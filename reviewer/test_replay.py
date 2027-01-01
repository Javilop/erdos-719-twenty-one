"""Synthetic negative controls only. Never count them as evidence."""
from pathlib import Path
import tempfile
from hashlib import sha256
import runpy
import unittest

R = runpy.run_path(str(Path(__file__).with_name('replay.py')))


class Controls(unittest.TestCase):
    def test_pilot_shape(self):
        self.assertEqual(len(R['FULL']),60)
        self.assertEqual(len(R['PILOT']),8)
        self.assertEqual(sum(len(R['indices'](i)) for i in R['PILOT']),160)
        self.assertEqual(sum(len(R['indices'](i)) for i in R['FULL']),2057205)
        self.assertEqual(list(R['indices']((14,1,100000))),[410938,510938,610938])

    def test_lines(self):
        item=(21,0,600)
        filename=R['stem'](item)
        with tempfile.TemporaryDirectory() as d:
            base=Path(d)
            log=base/(filename+'.log')
            head=base/(filename+'.head')
            data=b"0 21 EXCL1 link_floor 0.235\n600 21 EXCL2 2.441 {'iters': 1} \n"
            normalized=b"0 21 EXCL1 link_floor\n600 21 EXCL2 {'iters': 1} \n"
            text='\n'.join(['chunk P=21 R=0 K=600 base=0']+
                [R['FILES'][f]+'  '+f for f in ('ex.py','prop.py','stage.py')]+
                [R['CATALOGUES'][21]+'  cat/p21.g6','lines 2',
                 'verdicts_sha256 '+sha256(normalized).hexdigest(),
                 'not_excluded 0','pysat 1.9.dev7 python 3.12.3'])+'\n'
            head.write_text(text)
            log.write_bytes(data)
            self.assertEqual(R['validate'](base,item)['count'],2)
            for before,after in [(b'600 ',b'601 '),(b'600 ',b'0 '),(b'link_floor',b'other'),
                                 (b'21 EXCL1',b'20 EXCL1'),(b'0.235',b'0.23'),
                                 (b'EXCL2',b'UNRES2'),(b'EXCL1',b'SURV2')]:
                log.write_bytes(data.replace(before,after))
                with self.assertRaises(ValueError):
                    R['validate'](base,item)
            for altered in [data[:-1],data+data,data.splitlines(keepends=True)[0]]:
                log.write_bytes(altered)
                with self.assertRaises(ValueError):
                    R['validate'](base,item)
            log.write_bytes(data)
            for before,after in [('lines 2','lines 1'),('base=0','base=1'),('not_excluded 0','not_excluded 1'),
                                 ('ex.py','x.py'),('3.12.3','3.11.3')]:
                head.write_text(text.replace(before,after))
                with self.assertRaises(ValueError):
                    R['validate'](base,item)


if __name__=='__main__':
    unittest.main()
