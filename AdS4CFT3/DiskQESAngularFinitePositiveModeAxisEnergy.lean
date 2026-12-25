import AdS4CFT3.DiskQESAngularPhysicalRadialHardyCore

/-!
# Actual finite-energy positive-mode squared-height derivative
For an actual positive-frequency classical radial mode
with finite physical radial and angular energies, the
identity p w=t⁻⁴ gives
  2q |v v′| ≤ p v′² + q² w v²
throughout the open physical radial chart.
In particular the derivative of squared height is genuinely
integrable up to the degenerate disk axis. This avoids a
spurious pointwise boundedness assumption at the endpoint,
and is the analytic input for the actual axis trace.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_radial_angular_sqrt_product {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    sqrt (radialWeight t)*sqrt (angularWeight t)=1/t^2 := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  rw [←sqrt_mul P.le]
  have E:radialWeight t*angularWeight t=(1/t^2)^2:=by
    unfold radialWeight angularWeight
    field_simp [T.1.ne',(ang_pos T).ne']
  rw [E,sqrt_sq (by positivity)]

theorem positive_mode_physical_product_bound {q : ℕ} (Q : 0<q) (x y : ℝ) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1):
    2*(q:ℝ)*|x*y|≤radialWeight t*x^2+(q:ℝ)^2*angularWeight t*y^2 := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  have A:0≤(q:ℝ):=Nat.cast_nonneg _
  have C:=physical_radial_angular_sqrt_product T
  have K:2*(sqrt (radialWeight t)*|x|)*((q:ℝ)*sqrt (angularWeight t)*|y|)≤
      (sqrt (radialWeight t)*|x|)^2+((q:ℝ)*sqrt (angularWeight t)*|y|)^2:=by
    nlinarith only [sq_nonneg (sqrt (radialWeight t)*|x|-(q:ℝ)*sqrt (angularWeight t)*|y|)]
  simp only [mul_pow,sq_abs,sq_sqrt P.le,sq_sqrt W.le] at K
  have E:2*(sqrt (radialWeight t)*|x|)*((q:ℝ)*sqrt (angularWeight t)*|y|)=
      (1/t^2)*(2*(q:ℝ)*|x*y|):=by
    rw [abs_mul,←C]
    ring
  rw [E] at K
  have H:1≤1/t^2:=(one_le_div (sq_pos_of_pos T.1)).mpr (pow_le_one₀ T.1.le T.2.le)
  have L:2*(q:ℝ)*|x*y|≤(1/t^2)*(2*(q:ℝ)*|x*y|):=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H (by positivity : 0≤2*(q:ℝ)*|x*y|)
  exact L.trans K

theorem positive_mode_squared_height_derivative_integrable {q : ℕ} (Q : 0<q) {u : ℝ→ℝ}
    (U : radialC2 u)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    IntegrableOn (fun t=>2*u t*deriv u t) (Ioo (0:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have UC:ContinuousOn u (Ioo (0:ℝ) 1):=fun t T=>(U t T).1.continuousAt.continuousWithinAt
  have DC:ContinuousOn (deriv u) (Ioo (0:ℝ) 1):=fun t T=>(U t T).2.continuousAt.continuousWithinAt
  have C:ContinuousOn (fun t=>2*u t*deriv u t) (Ioo (0:ℝ) 1):=
    (continuousOn_const.mul UC).mul DC
  have Q0:0<(q:ℝ):=Nat.cast_pos.mpr Q
  have I:Integrable (fun t=>(1/(q:ℝ))*(radialWeight t*(deriv u t)^2+(q:ℝ)^2*angularWeight t*(u t)^2)) μ:=
    (R.add A).const_mul _
  apply I.mono' (C.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  have B:=positive_mode_physical_product_bound Q (deriv u t) (u t) T
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have E:2*(q:ℝ)*|deriv u t*u t|=(q:ℝ)*(2*|u t| *|deriv u t|):=by rw [abs_mul];ring
  rw [E] at B
  have C0:2*|u t| *|deriv u t|≤(radialWeight t*(deriv u t)^2+(q:ℝ)^2*angularWeight t*(u t)^2)/(q:ℝ):=by
    apply (le_div_iff₀ Q0).mpr
    rw [mul_comm (2*|u t| *|deriv u t|) (q:ℝ)]
    exact B
  exact C0.trans_eq (by ring)

#print axioms positive_mode_squared_height_derivative_integrable
end AdS4CFT3.DiskQES.Angular
