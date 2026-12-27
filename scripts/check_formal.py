"""Clean Lean compilation, with checks on the imports and proof dependencies.
Run from any directory, with Lean 4.24.0 on PATH. No downloads or installs here.
Pass --mathlib /path/to/clean/mathlib4-v4.24.0 if not using formal/.lake.
"""
from pathlib import Path
import hashlib,json,sys,re,os,tempfile,subprocess,argparse,time
base=Path(__file__).resolve().parents[1]
src=base/'formal'
pin='f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def command(args,cwd):
    return subprocess.check_output(args,cwd=cwd,encoding='utf8').strip()
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib',type=Path,default=src/'.lake/packages/mathlib')
    parser.add_argument('--report',type=Path,default=base/'results/theory/lean')
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    m=args.mathlib.resolve()
    if not __debug__:raise RuntimeError('Python assertions must be enabled')
    version=command(['lean','--version'],src)
    assert '4.24.0' in version,version
    dep={}
    def verify(f,rev):
        assert f.is_dir(),f
        head=command(['git','rev-parse','HEAD'],f)
        assert head==rev,(f,head,rev)
        assert not command(['git','status','--porcelain','--untracked-files=no'],f),f
        return head
    dep['mathlib']=verify(m,pin)
    paths=[m/'.lake/build/lib/lean']
    for p in json.loads((m/'lake-manifest.json').read_bytes())['packages']:
        assert re.fullmatch('[a-zA-Z0-9_-]+',p['name'])
        d=m/'.lake/packages'/p['name']
        if not d.is_dir():d=m.parent/p['name']
        dep[p['name']]=verify(d,p['rev'])
        paths.append(d/'.lake/build/lib/lean')
    ordered={}
    def walk(name):
        if name in ordered:return
        f=src/(name.replace('.','/')+'.lean')
        code=f.read_text(encoding='utf8')
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|run_tac|run_cmd)\b',code),f
        for t in re.findall(r'^import ([A-Za-z0-9_.]+)',code,re.M):
            if t.startswith('Rotation.'):walk(t)
            else:assert t.startswith('Mathlib.'),t
        ordered[name]=f
    walk('Rotation')
    assert set(ordered.values())==set((src/'Rotation').glob('*.lean'))|{src/'Rotation.lean'}
    out=args.report
    out.mkdir(exist_ok=True,parents=True)
    expected=set(re.findall(r'^#print axioms (.+)$',(src/'Rotation.lean').read_text(encoding='utf8'),re.M))
    assert {'Rotation.Weight.sandwich','Rotation.Weight.pell_order','Rotation.Weight.variable_order','Rotation.Weight.rational_order','Rotation.Dual.all_half_pairs','Rotation.Dual.one_anchor','Rotation.Dual.exact_subset','Rotation.Local.rigidity','Rotation.Lattice.rounded_band','Rotation.Shell.three_anchors','Rotation.Shell.certificate','Rotation.Work.balanced','Rotation.Work.rot128','Rotation.Work.work_error','Rotation.minimax','Rotation.balanced_upper','Rotation.small_two_products','Rotation.Fixed.fixed_angle','Rotation.Local.binary16_to_binary32'} <= expected
    assert {"Rotation.Gemm.positive_equiv","Rotation.Gemm.positive_values","Rotation.Gemm.transfer","Rotation.Gemm.floor_mix","Rotation.Gemm.signed_fixed","Rotation.Gemm.signed_sharp","Rotation.CommonWeight.preserves","Rotation.CommonWeight.common_bound"} <= expected
    assert {"Rotation.Gemm.odd_risk","Rotation.Gemm.scaled_risk","Rotation.Gemm.calibrate"} <= expected
    assert {'Rotation.Gemm.reserve_two','Rotation.Gemm.tune_two','Rotation.Gemm.grid_fixed','Rotation.Gemm.binary_saturation'} <= expected
    assert {
        'Rotation.Gemm.tune_two_mass',
        'Rotation.Gemm.mass_account',
        'Rotation.Gemm.signedBound.mass_test',
        'Rotation.Gemm.signedBound.interval',
        'Rotation.Gemm.interval_algebra',
        'Rotation.Gemm.mass_fixed',
        'Rotation.Gemm.binary_mass',
        'Rotation.Gemm.mass_mono',
        'Rotation.Gemm.saturation33',
        'Rotation.Gemm.moderate',
        'Rotation.Gemm.ppm128',
        'Rotation.Gemm.one_round',
        'Rotation.Gemm.final_failure',
        'Rotation.Gemm.ten_ppm',
        'Rotation.Gemm.one_ppm',
        'Rotation.Shell.Nine.certificate',
        'Rotation.Shell.Nine.excluded',
        'Rotation.Shell.Nine.aligned',
        'Rotation.Shell.Nine.inputs',
        'Rotation.Shell.Nine.one_diagonal',
    } <= expected
    assert {
        'Rotation.Phase.minor',
        'Rotation.Phase.either_side',
        'Rotation.Phase.wide_budget',
        'Rotation.Phase.coarse_budget',
        'Rotation.Phase.balance',
        'Rotation.Phase.change',
        'Rotation.Phase.overflow',
        'Rotation.Phase.obstruction',
        'Rotation.Phase.relative_half',
        'Rotation.Phase.relative_third',
        'Rotation.Phase.binary_floor',
        'Rotation.Phase.bfloat_floor',
        'Rotation.Two.set_scale',
        'Rotation.Two.opposed',
        'Rotation.Two.choose_score',
        'Rotation.Two.score',
        'Rotation.Two.pair',
        'Rotation.Two.regions',
        'Rotation.Two.encode',
        'Rotation.Two.common_upper',
        'Rotation.Two.minimax',
        'Rotation.Gemm.tune_short',
        'Rotation.Gemm.reserve_short',
        'Rotation.Gemm.safe_masses',
        'Rotation.Gemm.short_account',
        'Rotation.Gemm.signedBound.short_test',
        'Rotation.Gemm.short_fixed',
        'Rotation.Gemm.binary_short',
        'Rotation.Gemm.short_mono',
        'Rotation.Gemm.saturation11',
        'Rotation.Gemm.short_moderate',
        'Rotation.Gemm.ppm16',
        'Rotation.Gemm.short_ten_ppm',
        'Rotation.Gemm.nine_ppm',
        'Rotation.Shell.Seven.certificate',
        'Rotation.Shell.Seven.excluded',
        'Rotation.Shell.Seven.aligned',
        'Rotation.Shell.Seven.seven_steps',
        'Rotation.Finite.nearby',
        'Rotation.Finite.project',
        'Rotation.Finite.ten_ppm',
        'Rotation.Finite.nine_ppm',
        'Rotation.Align.on_grid',
        'Rotation.Align.step_grid',
        'Rotation.Align.panel_bounds',
        'Rotation.Align.finite_panels',
        'Rotation.Align.preserve',
        'Rotation.Align.small_tail',
        'Rotation.Align.low_first',
        'Rotation.Align.group_error',
        'Rotation.Align.accumulate',
        'Rotation.Align.composed',
    } <= expected
    assert {
        'Rotation.Ticks.box',
        'Rotation.Ticks.pair',
        'Rotation.Ticks.axis',
        'Rotation.Ticks.force_axis',
        'Rotation.Ticks.unseen',
        'Rotation.Ticks.seven_tests',
        'Rotation.Align.Boundary.sixteen',
        'Rotation.Align.Boundary.seventeen',
        'Rotation.HalfSource.select',
        'Rotation.HalfSource.upper',
    } <= expected
    assert {
        'Rotation.Chase.chase',
        'Rotation.Chase.Band.steps',
        'Rotation.Chase.Band.volume',
        'Rotation.Chase.medium_ok',
        'Rotation.Chase.fine_ok',
        'Rotation.Chase.Track.jump',
        'Rotation.Chase.Track.volume',
        'Rotation.Chase.Track.scales',
        'Rotation.Chase.Track.test',
        'Rotation.Chase.Track.reject',
        'Rotation.Chase.strip',
        'Rotation.Chase.normalize',
        'Rotation.Chase.thin_impossible',
        'Rotation.Chase.obstruction',
        'Rotation.Chase.seven_eighths',
        'Rotation.Chase.two_thirds',
        'Rotation.Chase.binary_floor',
        'Rotation.Chase.bfloat_floor',
        'Rotation.Window.one_word',
        'Rotation.Window.edges',
        'Rotation.Gemm.ppm11',
    } <= expected
    assert {
        'Rotation.Two.phase_interval',
        'Rotation.Two.tighter',
        'Rotation.Two.finite_190',
        'Rotation.Two.at_23',
        'Rotation.Two.limsup_190',
        'Rotation.Two.interval_limsup',
        'Rotation.Two.Reference.profiles',
        'Rotation.Two.Reference.budget',
        'Rotation.Two.Reference.reference_word',
        'Rotation.Two.Reference.reference_upper',
        'Rotation.Chase.moving_ok',
        'Rotation.Two.moving_lower',
        'Rotation.Two.interval_lower',
        'Rotation.Two.continuum',
        'Rotation.Gemm.Eight.floor_count',
        'Rotation.Gemm.Eight.keep',
        'Rotation.Gemm.Eight.reserve',
        'Rotation.Gemm.Eight.charge',
        'Rotation.Gemm.Eight.Funds.net',
        'Rotation.Gemm.Eight.tune',
        'Rotation.Gemm.signedBound.eight_test',
        'Rotation.Gemm.signedBound.oriented_eight',
        'Rotation.Gemm.eight_fixed',
        'Rotation.Gemm.saturation8',
        'Rotation.Finite.seventeen_ppm',
        'Rotation.Align.chop_nonexpansive_at_zero',
        'Rotation.Align.fresh',
        'Rotation.Align.Envelope.good',
        'Rotation.Align.Envelope.limit',
        'Rotation.Align.panel_mass',
        'Rotation.Align.both_masses',
        'Rotation.Align.guarded_low_first',
        'Rotation.Align.product',
        'Rotation.Align.block32',
        'Rotation.Align.exact_multiple',
        'Rotation.Align.four_groups',
        'Rotation.Align.uniform_failure',
        'Rotation.Align.Feedback.member_mass',
        'Rotation.Align.Feedback.bound',
        'Rotation.Align.Feedback.same',
        'Rotation.Align.Feedback.mass_budget',
        'Rotation.Align.Feedback.half',
        'Rotation.Align.Feedback.four_mass',
        'Rotation.Align.Feedback.single',
        'Rotation.Align.Feedback.repeated',
        'Rotation.Align.Probe.midpoint',
        'Rotation.Align.Probe.separates',
        'Rotation.Align.weighted_loss',
        'Rotation.Align.separate',
        'Rotation.Align.Packing.parity',
        'Rotation.Align.Packing.even_main',
        'Rotation.Align.Packing.even_tail',
        'Rotation.Align.Packing.bound_main',
        'Rotation.Align.Packing.repr_even',
        'Rotation.Align.Packing.grid',
        'Rotation.Align.Packing.compact',
        'Rotation.Align.Packing.right_justified',
        'Rotation.Align.Packing.nine',
        'Rotation.Align.Packing.twenty',
    } <= expected
    rows=[]
    seen={}
    print(version,dep,flush=True)
    scratch=base/'tmp'
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch,prefix='olean_') as temp:
        obj=Path(temp)
        (obj/'Rotation').mkdir()
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj]+paths)))
        for module,file in ordered.items():
            name=file.relative_to(src).as_posix()
            target=obj/(name[:-5]+'.olean')
            t0=time.monotonic()
            p=subprocess.run(['lean','-j'+str(args.jobs),'--json','-o',str(target),name],
                    cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode:raise RuntimeError((name,p.stdout.decode('utf8',errors='replace')[:1700]))
            assert target.stat().st_size>0
            data=[json.loads(s) for s in p.stdout.splitlines() if s.strip()]
            assert not any(e['severity']!='information' for e in data),data
            for e in data:
                entry=e['data']
                match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",entry)
                none=re.fullmatch(r"'([^']+)' does not depend on any axioms",entry)
                assert match or none,entry
                key=(match or none)[1]
                axioms=match[2].split(', ') if match else []
                assert set(axioms)<={'propext','Classical.choice','Quot.sound'},entry
                seen[key]=axioms
            rows.append(dict(module=module,file=name,sha256=sha(file),lines=len(file.read_text(encoding='utf8').splitlines()),
                            status='passed',warnings=0,errors=0,messages=data))
            print(module,'OK',round(time.monotonic()-t0,2),flush=True)
        code=src/'EmitTable.lean'
        # This auxiliary executable is excluded from the theorem imports.
        content=subprocess.check_output(['lean','--run',code.name],cwd=src,env=env)
        content=content.replace(b'\r\n',b'\n')
        assert content==(base/'analysis/half_source.csv').read_bytes()
        assert len(content.splitlines())==1026
        table=dict(rows=1025,source_sha256=sha(code),csv_sha256=hashlib.sha256(content).hexdigest())
        print('Lean/Python BF16 table matches all 1025 rows',flush=True)
    assert set(seen)==expected
    result=dict(version=version,export=table,dependencies=dep,files=rows,axioms=seen,tool_sha256=sha(Path(__file__)),
                settings={k:sha(src/k) for k in ('lean-toolchain','lakefile.toml')})
    (out/'verification.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
    print(len(rows),'sources,',sum(r['lines'] for r in rows),'lines,',len(seen),'axiom audits')
if __name__=='__main__':main()
