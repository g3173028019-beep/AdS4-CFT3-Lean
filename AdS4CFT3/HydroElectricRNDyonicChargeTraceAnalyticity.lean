import AdS4CFT3.HydroElectricRNDyonicChargeMeasuredMoments
/-!
# Analyticity of the complete electromagnetic and metric trace components

The two potentially dangerous denominators have distinct origins.
The Darboux coefficient needs the product of the two EJL roots; the
axial electric admittance needs both wave values to remain nonzero
and frequency to be nonzero. Each condition follows from its actual
radial value at the reference charge. No polar energy source is inverted.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation Longitudinal Longitudinal.Collision

def metric (p:Parameters):Traces:=Fold.entries p (moments p)
def photon (p:Parameters):Traces:=
  ⟨p.2.1,(moments p).pe,(moments p).po,(moments p).ve,(moments p).vo⟩
def admittance (p:Parameters):ℂ:=Odd.conductivity (photon p) (Fold.c p) (freq p)
def UX (γ:ℝ) (p:Parameters):ℂ:=admittance p*(-(γ:ℂ)*freq p)
lemma etaA:AnalyticAt ℂ (fun p:Parameters=>p.2.1) 0:=analyticAt_fst.comp analyticAt_snd

lemma moment_folds:
    AnalyticAt ℂ (fun p=>Fold.le p (moments p)) 0 ∧AnalyticAt ℂ (fun p=>Fold.lo p (moments p)) 0 ∧
    AnalyticAt ℂ (fun p=>Fold.me p (moments p)) 0 ∧AnalyticAt ℂ (fun p=>Fold.mo p (moments p)) 0:=by
  obtain ⟨a,b,c,d,e,f⟩:=moments_hol
  exact ⟨(momA.fun_mul a).fun_add (analyticAt_const.fun_mul ((centerA.fun_mul e).fun_add (etaA.fun_mul f))),
    (momA.fun_mul b).fun_add (analyticAt_const.fun_mul ((centerA.fun_mul f).fun_add e)),
    (momA.fun_mul c).fun_sub ((centerA.fun_mul a).fun_add (etaA.fun_mul b)),
    (momA.fun_mul d).fun_sub ((centerA.fun_mul b).fun_add a)⟩

lemma metric_hol:AnalyticAt ℂ (fun p=>(metric p).A) 0 ∧AnalyticAt ℂ (fun p=>(metric p).B) 0 ∧
    AnalyticAt ℂ (fun p=>(metric p).D) 0 ∧AnalyticAt ℂ (fun p=>(metric p).F) 0:=by
  obtain ⟨l,o,m,n⟩:=moment_folds
  have co:Fold.c 0=12/5:=by norm_num [Fold.c,ChargeVariation.center,charge,a0]
  have x:AnalyticAt ℂ Fold.xo 0:=(momA.pow 2).fun_div
    (analyticAt_const.fun_mul ((centerA.pow 2).fun_sub etaA))
    (by change 2*(Fold.c 0^2-0)≠0;rw [co];norm_num)
  have y:AnalyticAt ℂ Fold.xe 0:=freqA.fun_sub (centerA.fun_mul x)
  have a:AnalyticAt ℂ (fun p=>Fold.A p (moments p)) 0:=(((analyticAt_const.fun_mul freqA).fun_mul
    (momA.fun_add centerA)).fun_add (y.fun_mul l)).fun_add ((etaA.fun_mul x).fun_mul o)
  have b:AnalyticAt ℂ (fun p=>Fold.B p (moments p)) 0:=
    ((analyticAt_const.fun_mul freqA).fun_add (y.fun_mul o)).fun_add (x.fun_mul l)
  exact ⟨a,b,((y.fun_mul m).fun_add ((etaA.fun_mul x).fun_mul n)).fun_sub (freqA.fun_mul a),
    ((y.fun_mul n).fun_add (x.fun_mul m)).fun_sub (freqA.fun_mul b)⟩

lemma axial_source_nonzero:src (photon 0)≠0:=by
  change (moments 0).ve^2-0*(moments 0).vo^2≠0
  rw [central_value,zero_mul,sub_zero]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

theorem admittance_hol (γ:ℝ):AnalyticAt ℂ (UX γ) 0:=by
  obtain ⟨v,w,q,r,_,_⟩:=moments_hol
  have srcA:AnalyticAt ℂ (fun p=>src (photon p)) 0:=(v.pow 2).fun_sub (etaA.fun_mul (w.pow 2))
  have avg:AnalyticAt ℂ (fun p=>av (photon p)) 0:=
    (q.fun_mul v).fun_sub ((etaA.fun_mul r).fun_mul w)
  have diff:AnalyticAt ℂ (fun p=>dif (photon p)) 0:=(r.fun_mul v).fun_sub (q.fun_mul w)
  have s0:-freq 0≠0:=by norm_num [freq,chi,charge,a0]
  have h:AnalyticAt ℂ admittance 0:=
    (((avg.fun_sub (centerA.fun_mul diff)).fun_div srcA axial_source_nonzero).fun_sub freqA).fun_div freqA.neg s0
  exact h.fun_mul (analyticAt_const.fun_mul freqA)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
