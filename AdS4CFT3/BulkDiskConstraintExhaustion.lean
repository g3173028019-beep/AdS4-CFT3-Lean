import AdS4CFT3.BulkDiskEinsteinConstraint
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exhaustiveness of the linearized homogeneous Einstein-scalar constraint

In Fefferman--Graham radial gauge with flat boundary, the proper
scalar-curvature constraint reduces to a true second-order Euler ODE.
Subtracting the explicit sourced branch leaves a conserved w'/z².
This proves that the z³ normalizable graviton coefficient is the
*only* free mode after fixing the boundary metric in this sector.
-/
noncomputable section
open Real Set Filter
namespace AdS4CFT3.BulkDiskModular

def properRadialForce (X Y z : ℝ) := z^2*Y-2*z*X
def forcing (G d A z : ℝ) := -2*π*G*A^2*d*(2*d-3)*z^(2*d)

theorem proper_chain {w w₁ : ℝ→ℝ} {z u L C : ℝ} (Z : z=radialScale L u)
    (W : HasDerivAt w (w₁ z) z) (V : HasDerivAt w₁ C z) :
    HasDerivAt (fun s=>w (radialScale L s)) (-(z/L)*w₁ z) u ∧
    HasDerivAt (fun s=> -(radialScale L s/L)*w₁ (radialScale L s))
      ((z*w₁ z+z^2*C)/L^2) u := by
  subst z
  have D : HasDerivAt (radialScale L) (-radialScale L u/L) u := by
    apply (((hasDerivAt_id' u).neg.div_const L).exp).congr_deriv
    simp [radialScale,Pi.neg_apply]; ring
  constructor
  · apply (W.comp u D).congr_deriv; ring
  · apply (((D.div_const L).neg).fun_mul (V.comp u D)).congr_deriv
    simp [Function.comp_def]; ring

theorem proper_to_FG {z L : ℝ} (lp : 0<L) (w₁ w₂ : ℝ) :
    -4*((z*w₁+z^2*w₂)/L^2)-12/L*(-(z/L)*w₁)= -4/L^2*properRadialForce w₁ w₂ z := by
  unfold properRadialForce; ring

theorem particular_source {G d A z : ℝ} (Z : 0<z) :
    properRadialForce (modeSlope (2*d) (-π*G*A^2) z) (modeCurvature (2*d) (-π*G*A^2) z) z=forcing G d A z := by
  unfold properRadialForce modeSlope modeCurvature forcing
  rw [rpow_sub Z (2*d) 1,rpow_sub Z (2*d) 2,rpow_one,rpow_two]
  field_simp [Z.ne']; ring

structure ConstraintFamily (R G d A : ℝ) (w w₁ w₂ : ℝ→ℝ) : Prop where
  boundaryMetric : w 0=0
  closed : ContinuousOn w (Icc 0 R)
  firstJet : ∀z∈Ioo (0:ℝ) R,HasDerivAt w (w₁ z) z
  secondJet : ∀z∈Ioo (0:ℝ) R,HasDerivAt w₁ (w₂ z) z
  constraint : ∀z∈Ioo (0:ℝ) R,properRadialForce (w₁ z) (w₂ z) z=forcing G d A z

theorem no_hidden_mode {R G d A : ℝ} (rp : 0<R) (D : 3/2<d) {w w₁ w₂ : ℝ→ℝ}
    (H : ConstraintFamily R G d A w w₁ w₂) :
    ∃b:ℝ,∀z∈Icc (0:ℝ) R,2*w z=perturbMetric b G d A z := by
  let a:= -π*G*A^2
  let h:=fun z=>w z-mode (2*d) a z
  let k:=fun z=>w₁ z-modeSlope (2*d) a z
  let j:=fun z=>w₂ z-modeCurvature (2*d) a z
  have X (z:ℝ) (Z : z∈Ioo (0:ℝ) R) : HasDerivAt h (k z) z :=
    (H.firstJet z Z).fun_sub (mode_d Z.1 (2*d) a)
  have Y (z:ℝ) (Z : z∈Ioo (0:ℝ) R) : HasDerivAt k (j z) z :=
    (H.secondJet z Z).fun_sub (slope_d Z.1 (2*d) a)
  have eq (z:ℝ) (Z : z∈Ioo (0:ℝ) R) : z^2*j z-2*z*k z=0 := by
    have F:=H.constraint z Z; have P:=particular_source (G:=G) (d:=d) (A:=A) Z.1
    dsimp [j,k,a]; unfold properRadialForce at F P; linarith only [F,P]
  let Q:=fun z=>k z/z^2
  have cur (z:ℝ) (Z : z∈Ioo (0:ℝ) R) : HasDerivAt Q 0 z := by
    apply ((Y z Z).fun_div ((hasDerivAt_id' z).fun_pow 2) (pow_ne_zero _ Z.1.ne')).congr_deriv
    have B:=eq z Z
    apply div_eq_zero_iff.mpr; left
    norm_num; linarith only [B]
  obtain ⟨c,C⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z Z=>(cur z Z).differentiableAt.differentiableWithinAt) (fun z Z=>(cur z Z).deriv)
  let rem:=fun z=>h z-c/3*z^3
  have drem (z:ℝ) (Z : z∈Ioo (0:ℝ) R) : HasDerivAt rem 0 z := by
    have B:=C z Z; change k z/z^2=c at B; have kz:= (div_eq_iff (pow_ne_zero _ Z.1.ne')).mp B
    apply ((X z Z).fun_sub (((hasDerivAt_id' z).fun_pow 3).const_mul (c/3))).congr_deriv
    rw [kz]; ring
  obtain ⟨e,E⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z Z=>(drem z Z).differentiableAt.differentiableWithinAt) (fun z Z=>(drem z Z).deriv)
  have Ccont : ContinuousOn rem (Icc 0 R) := by
    have S : Continuous (mode (2*d) a) := continuous_const.mul (Real.continuous_rpow_const (by linarith : 0≤2*d))
    exact (H.closed.sub S.continuousOn).sub ((continuous_const.mul (continuous_id.pow 3)).continuousOn)
  have eqon : EqOn rem (fun _=>e) (Ioo 0 R) := fun z Z=>E z Z
  have ext := eqon.of_subset_closure Ccont continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo rp.ne])
  have E0:=ext (show (0:ℝ)∈Icc 0 R from ⟨le_rfl,rp.le⟩)
  change h 0-c/3*0^3=e at E0
  simp [h,mode,H.boundaryMetric,zero_rpow (by linarith : 2*d≠0)] at E0
  refine ⟨2*c/3,?_⟩; intro z Z
  have T:=ext Z; change w z-a*z^(2*d)-c/3*z^3=e at T
  unfold perturbMetric; dsimp [a] at T; linarith only [T,E0]

#print axioms no_hidden_mode
end AdS4CFT3.BulkDiskModular
