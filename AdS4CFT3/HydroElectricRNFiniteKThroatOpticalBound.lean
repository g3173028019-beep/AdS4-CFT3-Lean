import AdS4CFT3.HydroElectricRNFiniteKThroatScaledIncoming
import AdS4CFT3.HydroElectricRNFiniteKThroatHypergeomWave
/-!
# Absolute optical depth bounds in the near-extreme scaling

The actual RN optical factor uses depth integrated from the true
AdS₄ boundary, not a free choice of phase at an arbitrary IR
radius. The double-zero extremal lapse furnishes the uniform
integrable tail estimate ετ(1−εR)≤1/R. The canonical reference
phase therefore has a meaningful absolute comparison.
-/
noncomputable section
open Real Complex Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
open ThroatHypergeom

def scaledDepth (ε κ R:ℝ):ℝ:=ε*depth (nearCharge ε κ) (nearRadius ε R)
def refDepth (κ R:ℝ):ℝ:= -Real.log (tipCoord κ R)/κ

lemma extreme_dom {a u:ℝ} (ha:a≤3) (U:u∈Icc 0 1):
    (1-u)^2≤f a u:=by
  have h:0≤(3-a)*u^3*(1-u):=by positivity [U.1,U.2,sub_nonneg.mpr ha]
  have e:f a u=f 3 u+(3-a)*u^3*(1-u):=by unfold f;ring
  rw [e,exact_extreme_factor]
  have r:1≤1+2*u+3*u^2:=by nlinarith [U.1]
  nlinarith [mul_le_mul_of_nonneg_left r (sq_nonneg (1-u))]

lemma scaled_metric_dom {ε κ R:ℝ} (E:0<ε) (H:0<κ) (R0:0≤R) (X:ε*R≤1):
    R^2≤throatMetric ε κ R:=by
  have a:nearCharge ε κ≤3:=(a_hot E H).le
  have U:nearRadius ε R∈Icc 0 1:=by unfold nearRadius;constructor <;>nlinarith
  have h:=extreme_dom a U
  rw [(exact_scaled_lapse ε κ R).1] at h
  unfold nearRadius at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos E)
  nlinarith only [h]

lemma scaled_depthD {ε κ R:ℝ} (E:0<ε) (H:0<κ)
    (A:ε*κ≤3) (R0:0<R) (R1:ε*R≤1):
    HasDerivAt (scaledDepth ε κ) (-1/throatMetric ε κ R) R:=by
  have U:nearRadius ε R∈Ico 0 1:=by unfold nearRadius;constructor <;>nlinarith [mul_pos E R0]
  have C:HasDerivAt (nearRadius ε) (-ε) R:=by
    unfold nearRadius
    exact ((hasDerivAt_const R (1:ℝ)).fun_sub ((hasDerivAt_id' R).const_mul ε)).congr_deriv (by ring)
  have P:=depthD (a_nonneg A) (a_hot E H) U
  apply ((P.comp R C).const_mul ε).congr_deriv
  rw [(exact_scaled_lapse ε κ R).1]
  have nz:(throatMetric ε κ R)≠0:=((sq_pos_of_pos R0).trans_le (scaled_metric_dom E H R0.le R1)).ne'
  field_simp [E.ne',nz] <;>ring

lemma scaled_depth_nonneg {ε κ R:ℝ} (E:0<ε) (H:0<κ) (A:ε*κ≤3) (R0:0<R) (R1:ε*R≤1):
    0≤scaledDepth ε κ R:=by
  have U:nearRadius ε R∈Ico 0 1:=by unfold nearRadius;constructor <;>nlinarith [mul_pos E R0]
  unfold scaledDepth depth
  apply mul_nonneg E.le
  apply intervalIntegral.integral_nonneg U.1
  intro u X
  exact inv_nonneg.mpr (exterior_positive (a_nonneg A) (a_hot E H) ⟨X.1,X.2.trans_lt U.2⟩).le

theorem scaled_depth_tail {ε κ R:ℝ} (E:0<ε) (H:0<κ) (A:ε*κ≤3) (R0:0<R) (R1:ε*R≤1):
    scaledDepth ε κ R≤1/R:=by
  have L:0<1/ε:=by positivity
  have RL:R≤1/ε:=(le_div_iff₀ E).mpr (by simpa [mul_comm] using R1)
  let Q:=fun r:ℝ=>1/r-scaledDepth ε κ r
  have M:AntitoneOn Q (Icc R (1/ε)):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro r X
      have r0:=R0.trans_le X.1
      have r1:= (le_div_iff₀ E).mp X.2
      exact ((continuousAt_const.div continuousAt_id r0.ne').sub
        (scaled_depthD E H A r0 (by simpa [mul_comm] using r1)).continuousAt).continuousWithinAt
    · intro r X
      rw [interior_Icc] at X
      have r0:=R0.trans X.1
      have r1:= (le_div_iff₀ E).mp X.2.le
      exact (((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) r0.ne').fun_sub
        (scaled_depthD E H A r0 (by simpa [mul_comm] using r1))).differentiableAt.differentiableWithinAt
    · intro r X
      rw [interior_Icc] at X
      have r0:=R0.trans X.1
      have r1:ε*r≤1:=by simpa [mul_comm] using (le_div_iff₀ E).mp X.2.le
      have D:=((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) r0.ne').fun_sub
        (scaled_depthD E H A r0 r1)
      rw [show deriv Q r=_ from D.deriv]
      have h:=one_div_le_one_div_of_le (sq_pos_of_pos r0) (scaled_metric_dom E H r0.le r1)
      simp only [zero_mul,one_mul,zero_sub,neg_div]
      linarith
  have q:=M ⟨le_rfl,RL⟩ ⟨RL,le_rfl⟩ RL
  have v:scaledDepth ε κ (1/ε)=0:=by
    unfold scaledDepth nearRadius depth
    rw [show ε*(1/ε)=1 by field_simp [E.ne'],sub_self,intervalIntegral.integral_same,mul_zero]
  unfold Q at q
  rw [v,sub_zero] at q
  have l:0≤1/(1/ε):=by positivity
  linarith

lemma ref_depthD {κ R:ℝ} (H:0<κ) (R0:0<R):
    HasDerivAt (refDepth κ) (-1/F2 κ R) R:=by
  have X:=tipCoord_range H R0
  apply (((tipCoordD H R0).log X.1.ne').neg.div_const κ).congr_deriv
  unfold tipCoord F2
  field_simp [H.ne',R0.ne',show κ+6*R≠0 by positivity] <;>ring

lemma ref_depth_tail {κ R:ℝ} (H:0<κ) (R0:0<R):
    0≤refDepth κ R ∧ refDepth κ R≤1/R:=by
  have X:=tipCoord_range H R0
  have h:0≤ -Real.log (tipCoord κ R):=neg_nonneg.mpr (Real.log_nonpos X.1.le X.2.le)
  refine ⟨div_nonneg h H.le,?_⟩
  have e:-(Real.log (tipCoord κ R))=Real.log (1+κ/(6*R)):=by
    rw [←Real.log_inv]
    congr 1
    unfold tipCoord
    field_simp [R0.ne',show κ+6*R≠0 by positivity] <;>ring
  unfold refDepth;rw [e]
  have t:=Real.log_le_sub_one_of_pos (show 0<1+κ/(6*R) by positivity)
  apply (div_le_iff₀ H).mpr
  have q:κ/(6*R)≤1/R*κ:=by
    field_simp [R0.ne'] <;>nlinarith
  linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
