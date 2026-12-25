import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousTensorParity
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialHigherRegular
import AdS4CFT3.HydroElectricRNHomogeneousEFShearIndependent
import AdS4CFT3.HydroElectricRNHomogeneousStaticShear
/-!
# Actual extremal homogeneous tensor source, all covariant rows

The genuine K=0,c=12 master determines the dynamical shear
through the exact inverse Darboux reconstruction. The actual
higher derivatives give an honest C² homogeneous EF tensor
through the double horizon. Its static tensor branch is
independently the constant Dirichlet solution, with no
division by frequency and no normalizable static tensor mode.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.ComponentCompat.Homogeneous

open BigOperators in
def homogeneousTensorDensity (a f H:ℂ) (i j:Fin 4):ℂ:=
  let W:=barredEFInverse f
  let h:=homogeneousTensorMatrix H
  let V:=fun i j=> -efMatMul (efMatMul W h) W i j
  let F:=efFieldBackground a
  efMatMul (efMatMul V F) W i j+efMatMul (efMatMul W F) V i j+
  (∑l:Fin 4,efMatMul W h l l)/2*efMatMul (efMatMul W F) W i j

theorem homogeneous_tensor_density_zero (a f H:ℂ) (i j:Fin 4):
    homogeneousTensorDensity a f H i j=0:=by
  fin_cases i <;>fin_cases j <;>simp [homogeneousTensorDensity,efMatMul,
    barredEFInverse,homogeneousTensorMatrix,efFieldBackground,Fin.sum_univ_four]

lemma homogeneous_tensor_ext_root:rootEq 3 0 (c0 3):=by unfold rootEq;ring

def extremalTensorSecond (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  -(u:ℂ)*axialOriginalSecond 0 (c0 3) s Y D u

lemma extremal_tensor_second_eq {s:ℂ} {Y D:ℝ→ℂ} {u:ℝ} (U:u∈Ioo 0 1):
    extremalTensorSecond s Y D u=tensorHdd 3 s Y D u:=by
  unfold extremalTensorSecond tensorHdd shearMasterSecond axialOriginalSecond axialOriginalSecondRaw
  rw [if_neg U.2.ne]

lemma extremal_tensor_Hdd_deriv {s:ℂ} {Y D:ℝ→ℂ} (S:(0:ℝ)≤Complex.re s) (s0:s≠0)
    (A:RegularEF 3 0 (c0 3) s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (tensorHd Y D) (extremalTensorSecond s Y D u) u:=by
  obtain ⟨_,P,_,_⟩:=A.equation u U
  have x:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have Q:=(axial_extremal_third_regular S s0 A).secondD u U
  apply (P.fun_sub (x.fun_mul Q)).congr_deriv
  unfold extremalTensorSecond
  ring

theorem extremal_tensor_wave {s:ℂ} {Y D:ℝ→ℂ} (s0:s≠0)
    {u:ℝ} (U:u∈Ioo 0 1):
    (f 3 u:ℂ)*extremalTensorSecond s Y D u+
      ((fp 3 u:ℂ)-2*s-2*(f 3 u:ℂ)/(u:ℂ))*tensorHd Y D u+
      2*s/(u:ℂ)*tensorH 3 s Y D u=0:=by
  rw [extremal_tensor_second_eq U]
  unfold tensorHdd tensorHd tensorH shearMasterSecond
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  rw [shear_potential U.1.ne']
  push_cast
  field_simp [f0,u0,s0]
  ring

theorem extremal_tensor_c2 {s:ℂ} {Y D:ℝ→ℂ} (S:(0:ℝ)≤Complex.re s) (s0:s≠0)
    (A:RegularEF 3 0 (c0 3) s Y D):
    RadialC2 (tensorH 3 s Y D):=by
  have Q:=axial_extremal_third_regular S s0 A
  have X:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  have F:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  have H0:ContinuousOn (tensorH 3 s Y D) (Icc 0 1):=
    (((F.add (X.const_mul s)).mul A.fieldC).sub ((X.mul F).mul A.slopeC)).div_const s
  have H1:ContinuousOn (tensorHd Y D) (Icc 0 1):=A.fieldC.sub (X.mul A.slopeC)
  have H2:ContinuousOn (extremalTensorSecond s Y D) (Icc 0 1):=X.neg.mul Q.secondC
  exact ⟨tensorHd Y D,extremalTensorSecond s Y D,H0.mono Ioc_subset_Icc_self,H1.mono Ioc_subset_Icc_self,
    H2.mono Ioc_subset_Icc_self,fun u U=>tensorH_deriv s0 A U,fun u U=>extremal_tensor_Hdd_deriv S s0 A U⟩

lemma homogeneous_tensor_matrix_c2 {H:ℝ→ℂ} (C:RadialC2 H) (i j:Fin 4):
    RadialC2 (fun u=>homogeneousTensorMatrix (H u) i j):=by
  by_cases h:(i=2∧j=3)∨(i=3∧j=2)
  · simpa [homogeneousTensorMatrix,h] using C
  · simpa [homogeneousTensorMatrix,h] using RadialC2.const 0

theorem actual_extremal_homogeneous_tensor {s:ℂ} (S:(0:ℝ)≤Complex.re s) (s0:s≠0) (R:ℂ):
    ∃Y D:ℝ→ℂ,RegularEF 3 0 (c0 3) s Y D∧tensorH 3 s Y D 0=R∧
      (∀i j:Fin 4,RadialC2 (fun u=>homogeneousTensorMatrix (tensorH 3 s Y D u) i j))∧
      (∀u∈Ioo (0:ℝ) 1,HasDerivAt (tensorH 3 s Y D) (tensorHd Y D u) u∧
        HasDerivAt (tensorHd Y D) (extremalTensorSecond s Y D u) u∧
        ∀i j:Fin 4,homogeneousTensorEinstein (axialEFBackground 0 s u) s
          (tensorH 3 s Y D u) (tensorHd Y D u) (extremalTensorSecond s Y D u) i j=0)∧
      ∀u,∀i j:Fin 4,homogeneousTensorDensity 3 (f 3 u:ℂ) (tensorH 3 s Y D u) i j=0:=by
  obtain ⟨Y,D,A,Y0,_⟩:=axial_extremal_complete_dirichlet (by norm_num:0≤(0:ℝ))
    homogeneous_tensor_ext_root S s0 (s*R)
  refine ⟨Y,D,A,tensor_uv s0 R Y0,fun i j=>homogeneous_tensor_matrix_c2 (extremal_tensor_c2 S s0 A) i j,
    ?_,fun u i j=>homogeneous_tensor_density_zero _ _ _ i j⟩
  intro u U
  refine ⟨tensorH_deriv s0 A U,extremal_tensor_Hdd_deriv S s0 A U,?_⟩
  let b:=axialEFBackground 0 s u
  obtain ⟨_,hx,hf,hfp,BG⟩:=axial_EF_background_identity 0 s U.1.ne'
  have a0:b.a≠0:=by change (3:ℂ)≠0;norm_num
  have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  have Z:homogeneousTensorResidual b s (tensorH 3 s Y D u) (tensorHd Y D u) (extremalTensorSecond s Y D u)=0:=by
    rw [homogeneous_tensor_residual_wave b s _ _ _ BG]
    change _=0
    rw [show b.f=(f 3 u:ℂ) from hf,show b.fp=(fp 3 u:ℂ) from hfp,show b.x=(u:ℂ) from hx]
    rw [extremal_tensor_wave s0 U,neg_zero,zero_div]
  exact homogeneous_tensor_all_zero b s _ _ _ a0 x0 Z

theorem actual_extremal_static_homogeneous_tensor (R:ℂ):
    RadialC2 (fun _:ℝ=>R)∧
    (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,homogeneousTensorEinstein (axialEFBackground 0 0 u) 0 R 0 0 i j=0)∧
    (∀u,∀i j:Fin 4,homogeneousTensorDensity 3 (f 3 u:ℂ) R i j=0)∧
    (∀H D Z:ℝ→ℂ,ContinuousOn H (Icc 0 1)→(∃L:ℂ,Tendsto D (𝓝[<](1:ℝ)) (𝓝 L))→
      (∀u∈Ioo (0:ℝ) 1,HasDerivAt H (D u) u)→
      (∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u)→
      (∀u∈Ioo (0:ℝ) 1,(f 3 u:ℂ)*Z u+((fp 3 u:ℂ)-2*(f 3 u:ℂ)/(u:ℂ))*D u=0)→
      H 0=R→EqOn H (fun _=>R) (Icc 0 1)):=by
  refine ⟨RadialC2.const R,?_,fun u i j=>homogeneous_tensor_density_zero _ _ _ i j,?_⟩
  · intro u U
    let b:=axialEFBackground 0 0 u
    obtain ⟨_,_,_,_,BG⟩:=axial_EF_background_identity 0 0 U.1.ne'
    have a0:b.a≠0:=by change (3:ℂ)≠0;norm_num
    have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
    apply homogeneous_tensor_all_zero b 0 R 0 0 a0 x0
    rw [homogeneous_tensor_residual_wave b 0 R 0 0 BG]
    ring
  · intro H D Z HC DC P Q E H0
    have W:∀u∈Ioo (0:ℝ) 1,(HomogeneousStatic.lapse 3 u:ℂ)*Z u+
        ((HomogeneousStatic.lapseD 3 u:ℂ)-2*(HomogeneousStatic.lapse 3 u:ℂ)/(u:ℂ))*D u=0:=by
      intro u U
      simpa [HomogeneousStatic.lapse,HomogeneousStatic.lapseD,f,fp] using E u U
    have T:=HomogeneousStatic.actual_static_tensor_unique (by norm_num:0≤(3:ℝ)) le_rfl HC DC P Q W
    simpa [H0] using T

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
