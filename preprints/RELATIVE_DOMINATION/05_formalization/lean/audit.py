"""Recompile the project in isolation and check the axioms of every theorem.
Run with lake env python3 audit.py in a configured Lean 4.26.0 environment.
"""
import os
from concurrent.futures import ThreadPoolExecutor
import re
import sys
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
os.chdir(root)
main_modules = ('Basic Lift Rank Triple Family Geometry Weights Primal Repair Projection '
           'Table Minimum Local Replace Universal Product Static Inherit Extension Input Frontier Models Words Circuit Types Reserve Reflect Six1 Six3 Six6 Six8 Six12 Six15 GOne Mix0 Mix2 Mix4 Mix5 Mix7 Mix9 Mix10 Mix11 Mix13 Mix14 Mix16 Alphabet '
           'Bags TwoMasks Pack0 Pack1 Pack2 Pack3 Pack4 Pack5 Pack6 Pack7 Pack8 Pack9 Pack10 Pack11 Pack12 Pack13 Pack14 Packed PairBound Compact0 Compact1 Compact2 Compact3 Compact4 Compact5 Compact6 Compact7 Compact8 Compact9 Compact10 Compact11 CompactLower CompactUpper SupportBound').split()
four_modules = ('Basic Repair Projection Table Minimum Local Replace Universal Product '
                'Words FourWords FourSound FourPass').split()
static_modules = ('Basic Rank Words Static AnchorTree AnchorCert AnchorBounds StaticGraph').split()
nine_modules = ('Basic Repair Projection Table Minimum Local Replace Universal Product Inherit '
                'Saturation Isolates FrameGraph BinaryRepair Absorb Shared Residual Physical Small Leaves Pairing FullLoss ThreeColors SeparateTail SixCase SixTransfer Focus ShapeTree Interpret TreeSound SevenTree').split()
pieces = [f'Oct{i}' for i in range(8)]
eight_modules = nine_modules + ['Eight', 'EightSound'] + pieces + ['Octagon', 'Inner', 'InnerEight', 'LastSwap', 'LastForm', 'PrivateRows']
zero_modules = ('OneBlock BlockFrame TightDonors SingletonMove BlockGuard NineCheck Cycles NineBridge NineRule RealData RealList RealTree Ordering RealBox RealSound RealCases').split()
zero_chain = eight_modules + zero_modules
two_chain = nine_modules[:nine_modules.index('Residual') + 1] + ['PrivateRows', 'DoubleStar', 'SplitActive', 'TwoPlan', 'TwoBudget', 'TwoTight', 'StarMove', 'TwoGuard', 'StarRows', 'ClosedBlocks']
guard_chain = nine_modules[:nine_modules.index("Residual") + 1] + ["Packets", "GuardCost", "GuardHome", "GuardBound"]
critical_chain = guard_chain + ["Physical","Small","Leaves","Pairing","FullLoss","ThreeColors","SeparateTail","Focus","ShapeTree","Interpret","TreeSound","Eight","GuardTest","GuardTable","GuardTree","GuardSound","GuardCases"]
core_chain = critical_chain + ["RingData","RingPure","RingLocal","RingHome","RingNear","RingPair","RingBound"]
single_chain = core_chain + ["RingShift","SevenTable","SevenBranch","SevenSound","SevenOK","SevenCases"]
duo_chain = single_chain + ["DuoBranch","DuoCert","DuoSound","DuoOK","DuoCases"]
flex_modules = "RingMirror FlexData FlexSource FlexPure FlexNear FlexPair FlexBound FlexTest FlexLift FlexApply".split()
mid_modules = "MidBranch MidReady0 MidReady1 MidReady2 MidReady3 MidPart0 MidPart1 MidCases MidSound MidRank MidForce MidReject MidTest MidLift MidApply MidOK MidShield MidShift MidSponsor MidReserve MidBundle MidJoint MidSplit MidProof0 MidProof6 MidProof9 MidProof48 MidProof65 MidProof69 MidProof89 MidProof152 MidProof3 MidProof25 MidWatch MidProof49 MidProof60 MidProof90 MidProof118 MidProof137 Twin TwinCost TwinBound TwinLift TwinCases Heavy HeavyPure HeavyMixed HeavyBound HeavyLift MidProof170 Shelter ShelterPure ShelterNear ShelterMixed ShelterBound LastLift MidProof80 MidNarrow".split()
amplify_modules = "BlocksLift Multiplicity DenseRows DenseFraction ProjectedCost".split()
free_modules = "FreeWords FreeCheck FreeSound FreeFill FreeEdge FreeDonor FreePass ReceptionWords ReceptionGap".split()
all_modules = list(dict.fromkeys(main_modules + four_modules + static_modules + zero_chain + two_chain + duo_chain + flex_modules + mid_modules + amplify_modules + free_modules))
if set(Path('Relative').glob('*.lean')) != {Path('Relative')/(x+'.lean') for x in all_modules}:
    sys.exit('Module list differs from source tree')
scopes = {
    '--main': (main_modules, ['Relative']),
    '--four': (four_modules, ['RankFour']),
    '--static': (static_modules, ['StaticRules']),
    '--nine': (nine_modules, ['Nine']),
    '--eight': (eight_modules, ['Nine', 'EightTargets', 'RankThreeTail', 'Layouts']),
    '--zero': (zero_chain, ['Nine', 'EightTargets', 'RankThreeTail', 'Layouts', 'NoIsolates']),
    '--two': (two_chain, ['TwoCenters']),
    '--guard': (guard_chain, ['Guarded']),
    '--critical': (critical_chain, ['Guarded','Critical']),
    '--core': (core_chain, ['Guarded','Critical','FullCore']),
    '--single': (single_chain, ['Guarded','Critical','FullCore','SevenCritical']),
    '--duo': (duo_chain, ['Guarded','Critical','FullCore','SevenCritical','TwoGaps']),
    '--flex': (duo_chain + flex_modules, ['Guarded','Critical','FullCore','SevenCritical','TwoGaps','SixCritical']),
    '--middle': (mid_modules, ['Middle']),
    '--bridge': ([], ['OneIsolate']),
    '--all': (all_modules, ['Relative', 'RankFour', 'StaticRules', 'Nine', 'EightTargets', 'RankThreeTail', 'Layouts', 'NoIsolates', 'TwoCenters', 'Guarded', 'Critical', 'FullCore', 'SevenCritical', 'TwoGaps', 'SixCritical', 'OneIsolate', 'Middle', 'Optimized', 'Separation', 'Amplification', 'Arbitrary', 'PaperII']),
}
if len(sys.argv)>2 or (len(sys.argv)==2 and sys.argv[1] not in scopes):
    sys.exit('usage: audit.py [--main|--four|--static|--nine|--eight|--zero|--two|--guard|--critical|--core|--single|--duo|--flex|--bridge|--middle|--all]')
modules, roots = scopes[sys.argv[1] if len(sys.argv)==2 else '--all']
files = [Path('Relative')/(x+'.lean') for x in modules] + [Path(x+'.lean') for x in roots]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
names = []
env = dict(os.environ)
env['LEAN_NUM_THREADS'] = '2'

def lean(*args):
    proc = subprocess.run(['lean', '-s96000', *args], env=env, text=True,
                          encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or re.search(r'\b(warning|error):',proc.stdout):
        sys.exit(proc.stdout or f'Lean status {proc.returncode}')
    return proc.stdout

with tempfile.TemporaryDirectory() as d:
    dest = Path(d)
    if modules:
        (dest/'Relative').mkdir()
    if modules == mid_modules:
        # A namespace directory shadows later entries on LEAN_PATH. Stage only
        # previously compiled imports, never the modules under test.
        import shutil
        cache = Path(os.environ['RELATIVE_AUDITED']).resolve()
        for file in (cache/'Relative').glob('*.olean'):
            if file.stem not in mid_modules:
                shutil.copy2(file, dest/'Relative'/file.name)
        env['LEAN_PATH'] = os.pathsep.join((str(cache),env.get('LEAN_PATH','')))
    env['LEAN_PATH'] = os.pathsep.join((str(dest), env.get('LEAN_PATH','')))
    print(lean('--version').strip(),flush=True)
    subprocess.run([sys.executable, "-B", "encode.py"], check=True)
    for path in files:
        src = path.read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b',src):
            sys.exit(f'Unexpected proof escape in {path}')
        ns = []
        for line in src.splitlines():
            if line.startswith('namespace '):
                ns.extend(line.split()[1].split('.'))
            if line.startswith('end ') and len(line.split()) > 1:
                parts = line.split()[1].split('.')
                if ns[-len(parts):] == parts:
                    del ns[-len(parts):]
            decl = re.match(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s(:{]+)', line)
            if decl:
                names.append('.'.join(ns+[decl.group(1)]))
        if path.stem == pieces[0]:
            # Each tree chunk imports Eight and is independent of the others.
            def chunk(stem):
                src_path = Path('Relative')/(stem+'.lean')
                lean('-o',str((dest/src_path).with_suffix('.olean')),str(src_path))
                return stem
            with ThreadPoolExecutor(max_workers=1) as pool:
                list(pool.map(chunk, pieces))
        elif path.stem not in pieces:
            lean('-o',str((dest/path).with_suffix('.olean')),str(path))
        print('PASS',path.as_posix(),flush=True)
    if len(names) != len(set(names)):
        sys.exit('Duplicate theorem name in audit')
    audit = dest/'Check.lean'
    audit.write_text(''.join(f'import {x}\n' for x in roots) + ''.join(f'#print axioms {n}\n' for n in names),
                     encoding='utf-8')
    result = lean(str(audit))
    for n in names:
        p = re.search(r"'" + re.escape(n) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",result)
        if not p:
            sys.exit('No axiom report for '+n+'\n'+result)
        if p[1] and not {x.strip() for x in p[1].split(',')} <= allowed:
            sys.exit('Nonstandard dependency for '+n+': '+p[1])
    print(result.rstrip())
    print(f'PASS {len(files)} modules, {len(names)} theorem axiom checks')
