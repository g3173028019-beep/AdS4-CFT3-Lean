import AdS4CFT3.PlanarRNBackground
import AdS4CFT3.PlanarRetardedSolution
/-! # The Drude and incoherent thermodynamic ratios from independent geometric data
r is directed outward. The flat cutoff's intrinsic Einstein tensor vanishes;
both temporal and spatial components of its extrinsic curvature are retained.
Units are the common Einstein–Maxwell action prefactor 1/g₄². -/
noncomputable section
namespace AdS4CFT3.Planar.BG
open Real Filter Set DC
open scoped Topology
def Kt(a R:ℝ):=sqrt (U a R)*deriv (U a) R/(2*U a R)
def Kx(a R:ℝ):=sqrt (U a R)*deriv (fun r:ℝ=>r^2) R/(2*R^2)
def energyCut(a R:ℝ):= -2*R^3*(2*Kx a R-2)
def pressureCut(a R:ℝ):=2*R^3*(Kt a R+Kx a R-2)
def red(a u:ℝ):=sqrt (f a u)
def redE(a u:ℝ):=4*((1+a)-a*u)/(1+red a u)
def redP(a u:ℝ):=(redE a u-(1+a))/red a u
lemma Ks {a R:ℝ}(ht:a<3)(hr:1<R):Kx a R=sqrt (U a R)/R ∧ Kt a R=Up a R/(2*sqrt (U a R)):=by
  have r:=zero_lt_one.trans hr;have s:=exterior ht hr
  have d:=(hasDerivAt_id' R).fun_pow 2
  constructor
  · rw [Kx,d.deriv];field_simp [r.ne'] <;> ring
  · rw [Kt,(UD r.ne' a).deriv];field_simp [s.ne',(sqrt_pos.mpr s).ne'];linear_combination (norm:=ring) (Up a R)*(sq_sqrt s.le)
lemma reduced {a R:ℝ}(ht:a<3)(hr:1<R):
    energyCut a R=redE a (1/R) ∧ pressureCut a R=redP a (1/R):=by
  have r:=zero_lt_one.trans hr
  have fp:0<f a (1/R):=positive ht (by positivity) ((div_lt_one r).2 hr)
  have s:sqrt (U a R)=R*red a (1/R):=by rw [change_rad r.ne',sqrt_mul (sq_nonneg _),sqrt_sq r.le];rfl
  have sp:0<red a (1/R):=sqrt_pos.mpr fp
  have q:(red a (1/R))^2=f a (1/R):=sq_sqrt fp.le
  have k:1-red a (1/R)=((1+a)/R^3-a/R^4)/(1+red a (1/R)):=by
    apply (eq_div_iff (show 1+red a (1/R)≠0 by linarith)).mpr;unfold f at q;field_simp [r.ne'] at q ⊢;linear_combination (norm:=ring) -q
  have e:energyCut a R=redE a (1/R):=by
    unfold energyCut;rw [(Ks ht hr).1,s,show R*red a (1/R)/R=red a (1/R) by field_simp [r.ne']]
    calc _=4*R^3*(1-red a (1/R)):=by ring
         _=_:=by rw [k];unfold redE;field_simp [r.ne',(show 1+red a (1/R)≠0 by linarith)] <;> ring
  refine ⟨e,?_⟩
  unfold redP;rw [←e];unfold energyCut pressureCut
  rw [(Ks ht hr).1,(Ks ht hr).2,s];unfold Up;unfold f at q
  field_simp [r.ne',sp.ne'] at q ⊢;linear_combination (norm:=ring) 2*q
theorem boundary_stress(a:ℝ)(ht:a<3):Tendsto (energyCut a) atTop (𝓝 (DC.energy a)) ∧ Tendsto (pressureCut a) atTop (𝓝 (DC.pressure a)):=by
  have z:Tendsto (fun R:ℝ=>1/R) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have c:ContinuousAt (redE a) 0:=by unfold redE red f;fun_prop (disch:=norm_num)
  have d:ContinuousAt (redP a) 0:=by unfold redP redE red f;fun_prop (disch:=norm_num)
  have l:=c.tendsto.comp z;have p:=d.tendsto.comp z
  have ex:redE a 0=DC.energy a:=by norm_num [redE,red,DC.energy];ring
  have px:redP a 0=DC.pressure a:=by rw [redP,ex];norm_num [red,DC.energy,DC.pressure];ring
  rw [ex] at l;rw [px] at p
  exact ⟨l.congr' ((eventually_gt_atTop (1:ℝ)).mono (fun r hr=>(reduced ht hr).1.symm)),p.congr' ((eventually_gt_atTop (1:ℝ)).mono (fun r hr=>(reduced ht hr).2.symm))⟩
lemma temperature(a:ℝ):deriv (U a) 1/(4*π)=DC.temp a:=by rw [(horizon a).2];rfl
def raisedCharge(μ r:ℝ):= -r^2*electric μ r 0 1
lemma charge {r:ℝ}(hr:r≠0)(μ:ℝ): -raisedCharge μ r=μ:=by unfold raisedCharge electric;norm_num;field_simp [hr] <;> ring
end AdS4CFT3.Planar.BG
