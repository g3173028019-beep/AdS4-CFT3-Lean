import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialEFReflect
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFEinsteinPhysical
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialHigherRegular
import AdS4CFT3.HydroElectricRNHomogeneousEFUVReadout
/-!
# Actual extremal homogeneous optical EF vector

The k=0 electric vector is a separate coordinate problem,
not the singular k→0 inverse of the finite-momentum metric
gauge. The true c=0 master and its genuine higher horizon
limits produce the actual metric quadrature B and scaled
one-form L, satisfying every direct covariant row in the
regular homogeneous odd (y-polarized) EF gauge.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.ComponentCompat.Homogeneous

def homogeneousOddValue (L:ℝ→ℂ) (B0:ℂ) (u:ℝ):AxialEFComponents:=⟨vectorB L B0 u,0,L u⟩
def homogeneousOddSlope (L LD:ℝ→ℂ) (u:ℝ):AxialEFComponents:=⟨vectorBd L u,0,LD u⟩
def homogeneousOddSecond (s:ℂ) (L LD:ℝ→ℂ) (u:ℝ):AxialEFComponents:=
  ⟨vectorBdd L LD u,0,axialOriginalSecond 0 0 s L LD u⟩

lemma homogeneous_optical_root:rootEq 3 0 0:=by unfold rootEq;norm_num
lemma homogeneous_optical_ext_jet {s:ℂ} {L LD:ℝ→ℂ}
    (S:0≤s.re) (s0:s≠0) (A:RegularEF 3 0 0 s L LD):
    RadialC2 L:=by
  have C:=axial_extremal_third_regular S s0 A
  refine ⟨LD,axialOriginalSecond 0 0 s L LD,A.fieldC.mono Ioc_subset_Icc_self,
    A.slopeC.mono Ioc_subset_Icc_self,C.secondC.mono Ioc_subset_Icc_self,?_,C.secondD⟩
  intro u U
  obtain ⟨_,D,_,_⟩:=A.equation u U
  exact D

lemma homogeneous_vector_ext_c2 {s:ℂ} {L LD:ℝ→ℂ} (A:RegularEF 3 0 0 s L LD) (B0:ℂ):
    RadialC2 (vectorB L B0):=by
  have B:=vectorB_continuous B0 A.fieldC
  have X:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  have D:ContinuousOn (vectorBd L) (Icc 0 1):=
    ((X.pow 2).const_mul 4).mul A.fieldC
  have E:ContinuousOn (vectorBdd L LD) (Icc 0 1):=
    ((X.const_mul 8).mul A.fieldC).add (((X.pow 2).const_mul 4).mul A.slopeC)
  refine ⟨vectorBd L,vectorBdd L LD,B.mono Ioc_subset_Icc_self,D.mono Ioc_subset_Icc_self,
    E.mono Ioc_subset_Icc_self,?_,?_⟩
  · intro u U;obtain ⟨_,L1,_,_⟩:=A.equation u U;exact vectorB_deriv B0 A.fieldC U L1
  · intro u U;obtain ⟨_,L1,_,_⟩:=A.equation u U;exact vectorBd_deriv L1

theorem homogeneous_odd_all_Einstein (s B0:ℂ) (L LD:ℝ→ℂ) {u:ℝ}
    (U:u∈Ioo 0 1):
    ∀i j:Fin 4,axialOddEinstein (axialEFBackground 0 s u) s 0
      (homogeneousOddValue L B0 u) (homogeneousOddSlope L LD u) (homogeneousOddSecond s L LD u) i j=0:=by
  let b:=axialEFBackground 0 s u
  let e:=homogeneousOddValue L B0 u
  let d:=homogeneousOddSlope L LD u
  let dd:=homogeneousOddSecond s L LD u
  have a0:b.a≠0:=by change (3:ℂ)≠0;norm_num
  have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  obtain ⟨_,_,_,_,BG⟩:=axial_EF_background_identity 0 s U.1.ne'
  have Y:axialEinsteinUY b s 0 e d dd=0:=by
    rw [axial_einstein_uy_constraint b s 0 e d dd BG]
    dsimp [b,e,d,dd,axialEFBackground,homogeneousOddValue,homogeneousOddSlope,homogeneousOddSecond,
      vectorBd,vectorBdd]
    field_simp [ofReal_ne_zero.mpr U.1.ne']
    ring
  have Z:axialEinsteinVY b s 0 e d dd=0:=by
    have W:=axial_einstein_vy_constraint b s 0 e d dd BG
    rw [Y,mul_zero,sub_zero] at W
    rw [W]
    dsimp [b,e,d,axialEFBackground,homogeneousOddValue,homogeneousOddSlope,vectorBd]
    ring
  have V:axialEinsteinZY b s 0 e d=0:=by
    unfold axialEinsteinZY
    ring
  exact axial_odd_all_einstein_zero b s 0 e d dd a0 x0
    ((axial_einstein_vy_direct b s 0 e d dd a0 x0).trans Z)
    ((axial_einstein_uy_direct b s 0 e d dd a0 x0).trans Y)
    ((axial_einstein_zy_direct b s 0 e d dd a0 x0).trans V)

lemma homogeneous_odd_optical_second {s:ℂ} {L LD:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 0 0 s L LD) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt LD (opticalSecond 3 s L LD u) u:=by
  apply ((axial_extremal_third_regular S s0 A).secondD u U).congr_deriv
  unfold opticalSecond axialOriginalSecond axialOriginalSecondRaw
  rw [if_neg U.2.ne]
  unfold V
  push_cast
  ring

theorem homogeneous_odd_all_Maxwell {s:ℂ} {L LD:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 0 0 s L LD) (B0:ℂ) {u:ℝ} (U:u∈Ioo 0 1) (j:Fin 4):
    ∃Q:ℂ,HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) s 0
      (homogeneousOddValue L B0 v) (homogeneousOddSlope L LD v) 1 j) Q u ∧
      s*axialOddDensity 3 (f 3 u:ℂ) s 0 (homogeneousOddValue L B0 u) (homogeneousOddSlope L LD u) 0 j+Q=0:=by
  obtain ⟨_,P,_,_⟩:=A.equation u U
  have Q:=homogeneous_odd_optical_second S s0 A U
  have B:=vectorB_deriv B0 A.fieldC U P
  have W:=(((B.const_mul (-(3:ℂ))).fun_sub (P.const_mul s))).fun_add
    (((fp_is_deriv 3 u).ofReal_comp).fun_mul Q)
  have WD:HasDerivAt (fun v=> -(3:ℂ)*vectorB L B0 v-s*L v+(f 3 v:ℂ)*LD v)
      (s*LD u) u:=by
    apply W.congr_deriv
    unfold vectorBd opticalSecond
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
    field_simp [f0]
    norm_num <;>ring
  by_cases H:j=3
  · subst j
    refine ⟨s*LD u,WD.congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [] with v
      rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,homogeneousOddValue,homogeneousOddSlope] <;> ring
    · rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,homogeneousOddValue,homogeneousOddSlope] <;> ring
  · refine ⟨0,(hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [] with v
      rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,H]
    · rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,H]

theorem actual_extremal_homogeneous_vector {s:ℂ} (S:0≤s.re) (s0:s≠0) (B0 L0:ℂ):
    ∃L LD:ℝ→ℂ,RegularEF 3 0 0 s L LD∧L 0=L0∧vectorB L B0 0=B0∧
      RadialC2 L∧RadialC2 (vectorB L B0)∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,axialOddEinstein (axialEFBackground 0 s u) s 0
        (homogeneousOddValue L B0 u) (homogeneousOddSlope L LD u) (homogeneousOddSecond s L LD u) i j=0)∧
      (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Q:ℂ,
        HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) s 0
          (homogeneousOddValue L B0 v) (homogeneousOddSlope L LD v) 1 j) Q u∧
        s*axialOddDensity 3 (f 3 u:ℂ) s 0 (homogeneousOddValue L B0 u) (homogeneousOddSlope L LD u) 0 j+Q=0)∧
      Tendsto (fun u=>axialOddDensity 3 (f 3 u:ℂ) s 0 (homogeneousOddValue L B0 u) (homogeneousOddSlope L LD u) 1 3)
        (𝓝[>](0:ℝ)) (𝓝 (LD 0-s*L0-3*B0))∧
      Tendsto (fun u=>(vectorB L B0 u-B0)/(u:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 (4/3*L0)):=by
  obtain ⟨L,LD,A,hL,_⟩:=axial_extremal_complete_dirichlet (by norm_num:0≤(0:ℝ)) homogeneous_optical_root S s0 L0
  refine ⟨L,LD,A,hL,vectorB_uv L B0,homogeneous_optical_ext_jet S s0 A,
    homogeneous_vector_ext_c2 A B0,fun u U=>homogeneous_odd_all_Einstein s B0 L LD U,
    fun u U=>homogeneous_odd_all_Maxwell S s0 A B0 U,?_,?_⟩
  · rw [←hL]
    apply (vector_current_uv A B0).congr'
    filter_upwards [] with u
    rw [vector_density_eq,axial_odd_density_components]
    simp [efDensityMatrix,axialOddDensityMatrix,homogeneousOddValue,homogeneousOddSlope]
    ring
  · rw [←hL]
    exact vector_metric_normal B0 A.fieldC

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
