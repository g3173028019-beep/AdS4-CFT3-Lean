import AdS4CFT3.PlanarVolterraKernel
import Mathlib.Topology.MetricSpace.Contracting
/-! # Existence, uniqueness and uniform frequency control of the genuine retarded radial mode
The map acts on *all* continuous functions on the closed exterior segment in the
supremum norm. Its kernel is the integrated regularity equation at the horizon.
No differentiability with respect to frequency is assumed. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Real Complex Filter Set MeasureTheory
open scoped Topology NNReal
lemma tail_sub {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(X Y:Space)(u:ℝ):tail a ω (X-Y) u=tail a ω X u-tail a ω Y u:=by
  unfold tail;rw [←intervalIntegral.integral_sub (int_int ha ht ω X ..) (int_int ha ht ω Y ..)]
  congr 1;funext t;unfold integrand lift;simp only [ContinuousMap.sub_apply];ring
lemma Vsub {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(X Y:Space)(u:ℝ):V a ω (X-Y) u=V a ω X u-V a ω Y u:=by
  unfold V;rw [←intervalIntegral.integral_sub (src_int ha ht ω X ..) (src_int ha ht ω Y ..)]
  congr 1;funext t;unfold Vsource;split_ifs
  · rw [tail_sub ha ht];ring
  · ring
def phi{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space):Space where
 toFun u:=1-2*I*ω*V a ω Y u
 continuous_toFun:=continuous_const.sub (continuous_const.mul ((VC ha ht ω Y).comp continuous_subtype_val))
lemma factorNorm(ω:ℝ):‖2*I*(ω:ℂ)‖=2*(abs ω):=by simp [norm_mul,Real.norm_eq_abs]
lemma diff_norm{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(X Y:Space):‖phi ha ht ω X-phi ha ht ω Y‖≤2*(abs ω)*gain a*‖X-Y‖:=by
  apply (ContinuousMap.norm_le _ (by have g:=gain_nonnegative ha ht;positivity)).mpr
  intro u
  change ‖(1-2*I*ω*V a ω X u)-(1-2*I*ω*V a ω Y u)‖≤_
  rw [show (1-2*I*ω*V a ω X u)-(1-2*I*ω*V a ω Y u)= -(2*I*ω)*V a ω (X-Y) u by rw [Vsub ha ht];ring,norm_mul,norm_neg,factorNorm]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (Vnorm ha ht ω (X-Y) u.property) (show 0≤2*(abs ω) by positivity)
def radius(a:ℝ):=1/(4*(1+gain a))
lemma radius_pos{a:ℝ}(ha:0≤a)(ht:a<3):0<radius a:=by unfold radius;have h:=gain_nonnegative ha ht;positivity
lemma small {a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:(abs ω)<radius a):2*(abs ω)*gain a≤1/2:=by
  have g:=gain_nonnegative ha ht;have p:0<4*(1+gain a):=by positivity
  have v:(abs ω)*(4*(1+gain a))<1:=(lt_div_iff₀ p).mp hw
  linarith [abs_nonneg ω]
lemma contraction{a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:(abs ω)<radius a):ContractingWith (1/2:ℝ≥0) (phi ha ht ω):=by
  refine ⟨by norm_num,?_⟩;apply LipschitzWith.of_dist_le_mul;intro X Y;rw [dist_eq_norm,dist_eq_norm]
  exact (diff_norm ha ht ω X Y).trans (mul_le_mul_of_nonneg_right (by simpa using small ha ht hw) (norm_nonneg _))
def mode{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):Space:=if p:(abs ω)<radius a then (contraction ha ht p).fixedPoint (phi ha ht ω) else 1
lemma fixed{a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:(abs ω)<radius a):phi ha ht ω (mode ha ht ω)=mode ha ht ω:=by
  rw [mode,dif_pos hw];exact (contraction ha ht hw).fixedPoint_isFixedPt
lemma fixed_unique{a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:(abs ω)<radius a)(Y:Space)(e:phi ha ht ω Y=Y):Y=mode ha ht ω:=by
  rw [mode,dif_pos hw];exact (contraction ha ht hw).fixedPoint_unique e
lemma deviation{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):‖mode ha ht ω-1‖≤4*gain a*(abs ω):=by
  have g:=gain_nonnegative ha ht
  by_cases hw:(abs ω)<radius a
  · have h:‖(1:Space)-phi ha ht ω 1‖≤2*(abs ω)*gain a:=by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr;intro u
      change ‖1-(1-2*I*ω*V a ω 1 u)‖≤_;rw [sub_sub_cancel,norm_mul,factorNorm]
      have n:=Vnorm ha ht ω 1 u.property;rw [norm_one,mul_one] at n
      exact mul_le_mul_of_nonneg_left n (by positivity)
    have v:=(contraction ha ht hw).dist_fixedPoint_le (1:Space)
    rw [mode,dif_pos hw,←dist_eq_norm,dist_comm]
    refine v.trans ?_;rw [dist_eq_norm];norm_num;linarith
  · simp [mode,hw];positivity
lemma uniform{a:ℝ}(ha:0≤a)(ht:a<3):Tendsto (fun ω:ℝ=>mode ha ht ω) (𝓝 0) (𝓝 1):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) (deviation ha ht)
  simpa using ((continuousAt_id.abs.tendsto.const_mul (4*gain a)):Tendsto (fun ω:ℝ=>4*gain a*(abs ω)) (𝓝 0) (𝓝 (4*gain a*(abs (0:ℝ)))))
lemma mode_formula{a ω u:ℝ}(ha:0≤a)(ht:a<3)(hw:(abs ω)<radius a)(hu:u∈Icc (0:ℝ) 1):
    lift (mode ha ht ω) u=1-2*I*ω*V a ω (mode ha ht ω) u:=by
  have v:=congrArg (fun X:Space=>X ⟨u,hu⟩) (fixed ha ht hw)
  simpa [phi,lift,clip,projIcc_of_mem zero_le_one hu] using v.symm
end AdS4CFT3.Planar.DC
