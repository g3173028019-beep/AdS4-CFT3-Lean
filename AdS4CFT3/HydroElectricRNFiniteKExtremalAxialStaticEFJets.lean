import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticPhysical
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFCovariant
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticUVJet
/-!
# Genuine static extremal transverse exterior EF derivatives

The static source-selected fields are generally not strong
ordinary horizon fields. On the entire open exterior,
however, their canonical momentum equations give true
ordinary derivatives through the order needed by the
covariant EF metric. No inverse-frequency step occurs.
The proof keeps the genuine sublinear IR branch intact.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.Extremal

def staticAxialYSecond (K m:ℝ) (Y P A:ℝ→ℂ) (u:ℝ):ℂ:=
  ((mixY 3 K u:ℂ)*Y u-(m*u:ℝ)*A u-(fp 3 u:ℂ)*staticAxialSlope P u)/(f 3 u:ℂ)
def staticAxialASecond (K m:ℝ) (Y A Q:ℝ→ℂ) (u:ℝ):ℂ:=
  ((mixA 3 K u:ℂ)*A u-(m*u:ℝ)*Y u-(fp 3 u:ℂ)*staticAxialSlope Q u)/(f 3 u:ℂ)

lemma static_axial_Y_second_actual {K m:ℝ} {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (staticAxialSlope P) (staticAxialYSecond K m Y P A u) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  apply ((B.equation.momY u U).fun_div (fp_is_deriv 3 u).ofReal_comp f0).congr_deriv
  unfold staticAxialYSecond staticAxialSlope
  norm_num
  field_simp [f0] <;>ring

lemma static_axial_A_second_actual {K m:ℝ} {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (staticAxialSlope Q) (staticAxialASecond K m Y A Q u) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  apply ((B.equation.momA u U).fun_div (fp_is_deriv 3 u).ofReal_comp f0).congr_deriv
  unfold staticAxialASecond staticAxialSlope
  norm_num
  field_simp [f0] <;>ring

lemma static_axial_Y_equation {K m:ℝ} (Y P A:ℝ→ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    (f 3 u:ℂ)*staticAxialYSecond K m Y P A u+(fp 3 u:ℂ)*staticAxialSlope P u-
      (mixY 3 K u:ℂ)*Y u+(m*u:ℝ)*A u=0:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  unfold staticAxialYSecond;field_simp [f0] <;>ring
lemma static_axial_A_equation {K m:ℝ} (Y A Q:ℝ→ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    (f 3 u:ℂ)*staticAxialASecond K m Y A Q u+(fp 3 u:ℂ)*staticAxialSlope Q u-
      (mixA 3 K u:ℂ)*A u+(m*u:ℝ)*Y u=0:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  unfold staticAxialASecond;field_simp [f0] <;>ring

def staticAxialYThird (K m:ℝ) (Y P A Q:ℝ→ℂ) (u:ℝ):ℂ:=
  (((-12:ℂ)+24*(u:ℂ))*Y u+
    ((mixY 3 K u:ℂ)-(Polar.fppRN 3 u:ℂ))*staticAxialSlope P u-
    (m:ℂ)*(A u+(u:ℂ)*staticAxialSlope Q u)-
    2*(fp 3 u:ℂ)*staticAxialYSecond K m Y P A u)/(f 3 u:ℂ)

lemma static_mixY_deriv (K u:ℝ):
    HasDerivAt (fun v:ℝ=>(mixY 3 K v:ℂ)) (-12+24*(u:ℂ)) u:=by
  have x:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have D:=(((x.const_mul 12).const_sub (K:ℂ)).fun_add ((x.fun_pow 2).const_mul 12))
  have T:HasDerivAt (fun v:ℝ=> (K:ℂ)-12*(v:ℂ)+12*(v:ℂ)^2) (-12+24*(u:ℂ)) u:=by
    apply D.congr_deriv
    norm_num <;>ring
  apply T.congr_of_eventuallyEq
  filter_upwards [] with v
  unfold mixY V c0
  push_cast
  ring

lemma static_axial_Y_third_actual {K m:ℝ} {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (staticAxialYSecond K m Y P A) (staticAxialYThird K m Y P A Q u) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have y:=B.equation.fieldY u U
  have a:=B.equation.fieldA u U
  have d:=static_axial_Y_second_actual B U
  have x:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have h:=(((static_mixY_deriv K u).fun_mul y).fun_sub ((x.const_mul (m:ℂ)).fun_mul a)).fun_sub
    ((Polar.fppRN_deriv 3 u).ofReal_comp.fun_mul d)
  have H:HasDerivAt (fun v=>(mixY 3 K v:ℂ)*Y v-(m*v:ℝ)*A v-(fp 3 v:ℂ)*staticAxialSlope P v)
      (((-12:ℂ)+24*(u:ℂ))*Y u+(mixY 3 K u:ℂ)*staticAxialSlope P u-
        (m:ℂ)*(A u+(u:ℂ)*staticAxialSlope Q u)-(Polar.fppRN 3 u:ℂ)*staticAxialSlope P u-
        (fp 3 u:ℂ)*staticAxialYSecond K m Y P A u) u:=by
    apply (h.congr_of_eventuallyEq ?_).congr_deriv
    · unfold staticAxialSlope;ring
    · filter_upwards [] with v
      push_cast;ring
  apply (H.fun_div (fp_is_deriv 3 u).ofReal_comp f0).congr_deriv
  unfold staticAxialYThird
  have E:=static_axial_Y_equation Y P A (K:=K) (m:=m) U
  field_simp [f0]
  linear_combination (norm:=ring) (fp 3 u:ℂ)*E

theorem static_axial_actual_UV_slopes {K m:ℝ} {Y P A Q:ℝ→ℂ} (B:StaticMixedPair K m Y P A Q):
    HasDerivWithinAt Y (P 0) (Ici 0) 0∧HasDerivWithinAt A (Q 0) (Ici 0) 0:=by
  have YD:=Polar.ComponentCompat.boundary_derivative B.yC (static_axial_slope_cont B.pC) B.equation.fieldY
  have AD:=Polar.ComponentCompat.boundary_derivative B.aC (static_axial_slope_cont B.qC) B.equation.fieldA
  exact ⟨YD.congr_deriv (by simp [staticAxialSlope,f]),AD.congr_deriv (by simp [staticAxialSlope,f])⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
