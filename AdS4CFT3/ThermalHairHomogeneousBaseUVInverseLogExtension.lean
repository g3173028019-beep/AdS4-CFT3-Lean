import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Smooth local UV reciprocal logarithm extension

The physical energy counterterm uses 1/(2L), which
need only be represented for sufficiently large r.
In compact u the base expression is 1/(a−log u).
Choose a small ε with a>log ε. It tends to zero
at u=0 and u times its derivative tends to zero.
Extend beyond ε by the matching tangent line, so the
continuous compact profile is differentiable at all
interior points and has the required weighted UV
radial rate. The extension never changes physical UV
data; no spurious global pole at L=0 is introduced.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology

def baseUVInverseLog (a ε u:ℝ):ℝ:=
  if u≤0 then 0 else if u≤ε then (a-Real.log u)⁻¹
  else (a-Real.log ε)⁻¹+(u-ε)/(ε*(a-Real.log ε)^2)

theorem baseUVInverseLog_eq {a ε u:ℝ} (up:0<u) (U:u≤ε):
    baseUVInverseLog a ε u=(a-Real.log u)⁻¹:=by simp [baseUVInverseLog,not_le.mpr up,U]

theorem baseUVInverseLog_base_jet {a u:ℝ} (up:0<u) (N:a-Real.log u≠0):
    HasDerivAt (fun x=>(a-Real.log x)⁻¹) (1/(u*(a-Real.log u)^2)) u:=by
  apply ((Real.hasDerivAt_log up.ne').const_sub a).inv N |>.congr_deriv
  have up':0<u:=up
  field_simp [up'.ne',N] <;> ring

theorem baseUVInverseLog_interior_jet {a ε u:ℝ} (ep:0<ε) (A:Real.log ε<a)
    (up:0<u) (ue:u<ε):
    HasDerivAt (baseUVInverseLog a ε) (1/(u*(a-Real.log u)^2)) u:=by
  have N:(a-Real.log u)≠0:=sub_pos.mpr ((Real.log_lt_log up ue).trans A) |>.ne'
  apply (baseUVInverseLog_base_jet up N).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds up ue] with x X
  exact baseUVInverseLog_eq X.1 X.2.le

theorem baseUVInverseLog_differentiable {a ε u:ℝ} (ep:0<ε) (A:Real.log ε<a)
    (up:0<u):DifferentiableAt ℝ (baseUVInverseLog a ε) u:=by
  rcases lt_trichotomy u ε with h|h|h
  · exact (baseUVInverseLog_interior_jet ep A up h).differentiableAt
  · subst u
    let p:=1/(ε*(a-Real.log ε)^2)
    have P:HasDerivAt (fun x=>(a-Real.log ε)⁻¹+(x-ε)/(ε*(a-Real.log ε)^2)) p ε:=by
      apply (((hasDerivAt_id' ε).sub_const ε).div_const (ε*(a-Real.log ε)^2)).const_add _
    have L:HasDerivWithinAt (baseUVInverseLog a ε) p (Iic ε) ε:=by
      apply (baseUVInverseLog_base_jet ep (sub_pos.mpr A).ne').hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (le_refl ε)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ep)] with x hx xp
      exact baseUVInverseLog_eq xp hx
    have R:HasDerivWithinAt (baseUVInverseLog a ε) p (Ici ε) ε:=by
      apply P.hasDerivWithinAt.congr_of_mem _ (le_refl ε)
      intro x X
      change ε≤x at X
      rcases X.eq_or_lt with e|e
      · subst x
        rw [baseUVInverseLog_eq ep le_rfl]
        simp
      · simp [baseUVInverseLog,not_le.mpr (ep.trans e),not_le.mpr e]
    have J:=L.union R
    rw [Iic_union_Ici] at J
    exact (J.hasDerivAt univ_mem).differentiableAt
  · have P:HasDerivAt (fun x=>(a-Real.log ε)⁻¹+(x-ε)/(ε*(a-Real.log ε)^2))
        (1/(ε*(a-Real.log ε)^2)) u:=by
      apply (((hasDerivAt_id' u).sub_const ε).div_const (ε*(a-Real.log ε)^2)).const_add _
    apply P.differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    have hx':ε<x:=hx
    simp [baseUVInverseLog,not_le.mpr (ep.trans hx'),not_le.mpr hx']

theorem baseUVInverseLog_limit {a ε:ℝ} (ep:0<ε):
    Tendsto (baseUVInverseLog a ε) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have L:Tendsto (fun x:ℝ=>a-Real.log x) (𝓝[>]0) atTop:=by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      tendsto_atTop_add_const_left _ a (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have T:=tendsto_inv_atTop_zero.comp L
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ep)] with x xp hx
  exact (baseUVInverseLog_eq xp hx.le).symm

theorem baseUVInverseLog_weighted_radial_limit {a ε:ℝ} (ep:0<ε) (A:Real.log ε<a):
    Tendsto (fun u=>u*deriv (baseUVInverseLog a ε) u) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have T: Tendsto (fun u=>(baseUVInverseLog a ε u)^2) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [zero_pow (by norm_num:2≠0)] using (baseUVInverseLog_limit (a:=a) ep).pow 2
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ep)] with u up ue
  rw [(baseUVInverseLog_interior_jet ep A up ue).deriv,baseUVInverseLog_eq up ue.le]
  have N:(a-Real.log u)≠0:=sub_pos.mpr ((Real.log_lt_log up ue).trans A) |>.ne'
  have up':0<u:=up
  field_simp [up'.ne',N]

#print axioms baseUVInverseLog_differentiable
#print axioms baseUVInverseLog_weighted_radial_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
