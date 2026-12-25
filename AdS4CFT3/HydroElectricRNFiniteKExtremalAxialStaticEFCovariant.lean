import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticEFJets
/-!
# Actual exterior static extremal transverse Einstein–Maxwell fields

The static decaying branch selected at nonzero spatial
momentum admits the exact exterior EF reconstruction. The
same direct covariant kernel used at nonzero frequency
applies to these genuine derivatives. The horizon may be a
noninteger-power singular point, so this theorem deliberately
asserts C² radial jets only on the open exterior.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

def staticAxialEFFirst (k n:ℝ) (Y P A Q:ℝ→ℂ) (u:ℝ):AxialEFComponents:=
  axialPhysicalEFSlope k n 0 (Y u) (staticAxialSlope P u) (A u)
    (staticAxialYSecond (k^2) (k*n) Y P A u) (staticAxialSlope Q u) u

def staticAxialEFSecond (k n:ℝ) (Y P A Q:ℝ→ℂ) (u:ℝ):AxialEFComponents:=
  ⟨-(k:ℂ)*(Y u+(u:ℂ)*staticAxialSlope P u)+(n:ℂ)*(2*(u:ℂ)*A u+(u:ℂ)^2*staticAxialSlope Q u),
    -(staticAxialYSecond (k^2) (k*n) Y P A u+
      (u:ℂ)*staticAxialYThird (k^2) (k*n) Y P A Q u)/(k:ℂ),
    (n:ℂ)/4*staticAxialASecond (k^2) (k*n) Y A Q u⟩

lemma static_axial_EF_shear {k n:ℝ} (hk:k≠0) (Y P A Q:ℝ→ℂ)
    {u:ℝ} (U:u∈Ioo 0 1):
    (staticAxialEFFirst k n Y P A Q u).vy= -(k:ℂ)*(u:ℂ)*Y u+(n:ℂ)*(u:ℂ)^2*A u:=by
  have E:=static_axial_Y_equation Y P A (K:=k^2) (m:=k*n) U
  have E':(f 3 u:ℂ)*staticAxialYSecond (k^2) (k*n) Y P A u+
      ((fp 3 u:ℂ)-2*(0:ℂ))*staticAxialSlope P u-(mixY 3 (k^2) u:ℂ)*Y u+
        ((k*n)*u:ℝ)*A u=0:=by simpa using E
  have H:=axial_ef_shear_identity (n:=n) hk E'
  simpa [staticAxialEFFirst,axialPhysicalEFSlope] using H

theorem static_axial_EF_jets {k n:ℝ} (hk:k≠0) {Y P A Q:ℝ→ℂ}
    (B:StaticMixedPair (k^2) (k*n) Y P A Q):
    ActualAxialEFJets k n 0 Y (staticAxialSlope P) A
      (staticAxialEFFirst k n Y P A Q) (staticAxialEFSecond k n Y P A Q):=by
  constructor
  · intro u U i j
    have YD:=B.equation.fieldY u U
    have ZD:=static_axial_Y_second_actual B U
    have V:=axial_ef_Vy_slope (k:=k) (s:=0) YD ZD
    have W:=axial_ef_Uy_slope (k:=k) YD ZD
    by_cases a:(i=0∧j=3)∨(i=3∧j=0)
    · simpa [axialOddMetric,a,axialPhysicalEF,staticAxialEFFirst,axialPhysicalEFSlope] using V
    by_cases b:(i=1∧j=3)∨(i=3∧j=1)
    · simpa [axialOddMetric,a,b,axialPhysicalEF,staticAxialEFFirst,axialPhysicalEFSlope] using W
    · simp [axialOddMetric,a,b]
      exact hasDerivAt_const _ _
  · intro u U i j
    have YD:=B.equation.fieldY u U
    have AD:=B.equation.fieldA u U
    have ZD:=static_axial_Y_second_actual B U
    have TD:=static_axial_Y_third_actual B U
    have xD:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
    have CV:=(((xD.fun_mul YD).const_mul (-(k:ℂ))).fun_add
      (((xD.fun_pow 2).fun_mul AD).const_mul (n:ℂ)))
    have V:HasDerivAt (fun v=>(staticAxialEFFirst k n Y P A Q v).vy)
        (staticAxialEFSecond k n Y P A Q u).vy u:=by
      apply (CV.congr_of_eventuallyEq ?_).congr_deriv
      · dsimp [staticAxialEFSecond,staticAxialSlope];ring
      · filter_upwards [Ioo_mem_nhds U.1 U.2] with v W
        simpa [mul_assoc] using static_axial_EF_shear (n:=n) hk Y P A Q W
    have W:HasDerivAt (fun v=>(staticAxialEFFirst k n Y P A Q v).uy)
        (staticAxialEFSecond k n Y P A Q u).uy u:=by
      change HasDerivAt (fun v:ℝ=>-(v:ℂ)*staticAxialYSecond (k^2) (k*n) Y P A v/(k:ℂ)) _ u
      apply (((xD.neg.fun_mul TD)).div_const (k:ℂ)).congr_deriv
      simp [staticAxialEFSecond] <;>ring
    by_cases a:(i=0∧j=3)∨(i=3∧j=0)
    · simpa [axialOddMetric,a] using V
    by_cases b:(i=1∧j=3)∨(i=3∧j=1)
    · simpa [axialOddMetric,a,b] using W
    · simp [axialOddMetric,a,b]
      exact hasDerivAt_const _ _
  · intro u U i
    have P0:HasDerivAt (fun v=>(n:ℂ)/4*A v) ((n:ℂ)/4*staticAxialSlope Q u) u:=
      (B.equation.fieldA u U).const_mul _
    fin_cases i <;>simp [axialOddGauge,axialPhysicalEF,staticAxialEFFirst,axialPhysicalEFSlope] <;>
      first | exact P0 | exact hasDerivAt_const _ _
  · intro u U i
    have P0:HasDerivAt (fun v=>(n:ℂ)/4*staticAxialSlope Q v)
        ((n:ℂ)/4*staticAxialASecond (k^2) (k*n) Y A Q u) u:=
      (static_axial_A_second_actual B U).const_mul _
    fin_cases i <;>simp [axialOddGauge,staticAxialEFFirst,axialPhysicalEFSlope,staticAxialEFSecond] <;>
      first | exact P0 | exact hasDerivAt_const _ _

theorem static_axial_EF_all_Einstein {k n:ℝ} (hk:k≠0) (Y P A Q:ℝ→ℂ)
    {u:ℝ} (U:u∈Ioo 0 1):
    ∀i j:Fin 4,axialOddEinstein (axialEFBackground k 0 u) 0 (I*(k:ℂ))
      (axialPhysicalEF k n 0 Y (staticAxialSlope P) A u)
      (staticAxialEFFirst k n Y P A Q u) (staticAxialEFSecond k n Y P A Q u) i j=0:=by
  have E:=static_axial_Y_equation Y P A (K:=k^2) (m:=k*n) U
  have E':(f 3 u:ℂ)*staticAxialYSecond (k^2) (k*n) Y P A u+
      ((fp 3 u:ℂ)-2*(0:ℂ))*staticAxialSlope P u-(mixY 3 (k^2) u:ℂ)*Y u+
        ((k*n)*u:ℝ)*A u=0:=by simpa using E
  have C:(staticAxialEFSecond k n Y P A Q u).vy-0*(staticAxialEFFirst k n Y P A Q u).uy=
      -(k:ℂ)*(Y u+(u:ℂ)*staticAxialSlope P u)+(n:ℂ)*(2*(u:ℂ)*A u+(u:ℂ)^2*staticAxialSlope Q u):=by
    simp [staticAxialEFSecond]
  obtain ⟨v,w,z⟩:=axial_EF_einstein_three_algebra (DA:=staticAxialSlope Q u)
    hk U.1.ne' E' (staticAxialEFSecond k n Y P A Q u) C
  have a0:(axialEFBackground k 0 u).a≠0:=by change (3:ℂ)≠0;norm_num
  have x0:(axialEFBackground k 0 u).x≠0:=ofReal_ne_zero.mpr U.1.ne'
  exact axial_odd_all_einstein_zero (axialEFBackground k 0 u) 0 (I*(k:ℂ))
    (axialPhysicalEF k n 0 Y (staticAxialSlope P) A u)
    (staticAxialEFFirst k n Y P A Q u) (staticAxialEFSecond k n Y P A Q u) a0 x0 v w z

theorem static_axial_EF_all_Maxwell {k n:ℝ} (hk:k≠0) (ch:n^2=12)
    {Y P A Q:ℝ→ℂ} (B:StaticMixedPair (k^2) (k*n) Y P A Q)
    {u:ℝ} (U:u∈Ioo 0 1) (j:Fin 4):
    let e:=axialPhysicalEF k n 0 Y (staticAxialSlope P) A
    let d:=staticAxialEFFirst k n Y P A Q
    ∃D:ℂ,HasDerivAt (fun v=> axialOddDensity 3 (f 3 v:ℂ) 0 (I*(k:ℂ)) (e v) (d v) 1 j) D u ∧
      D+I*(k:ℂ)*axialOddDensity 3 (f 3 u:ℂ) 0 (I*(k:ℂ)) (e u) (d u) 2 j=0:=by
  dsimp
  by_cases J:j=3
  · subst j
    have E:HasDerivAt Q ((mixA 3 (k^2) u:ℂ)*A u-((k*n)*u:ℝ)*Y u) u:=by
      simpa using B.equation.momA u U
    have SD:=static_axial_EF_jets hk B
    have T:HasDerivAt (axialEFVy k 0 Y (staticAxialSlope P))
        (staticAxialEFFirst k n Y P A Q u).vy u:=by
      simpa [axialOddMetric,axialPhysicalEF] using SD.metricD u U 0 3
    refine ⟨(n:ℂ)/4*((mixA 3 (k^2) u:ℂ)*A u-((k*n)*u:ℝ)*Y u)-
        3*(staticAxialEFFirst k n Y P A Q u).vy,?_,?_⟩
    · apply (((E.const_mul ((n:ℂ)/4)).fun_sub (T.const_mul 3))).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
      rw [axial_odd_density_components]
      have f0:(f 3 v:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨V.1.le,V.2⟩).ne'
      simp [axialOddDensityMatrix,axialPhysicalEF,staticAxialEFFirst,axialPhysicalEFSlope,staticAxialSlope]
      field_simp [f0] <;>ring
    · rw [axial_odd_density_components]
      have H:=static_axial_EF_shear (n:=n) hk Y P A Q U
      have N:((n:ℂ)^2)=12:=by exact_mod_cast ch
      rw [H]
      simp [axialOddDensityMatrix,axialPhysicalEF,mixA,V]
      push_cast
      linear_combination (norm:=ring) -((k:ℂ)*(u:ℂ)*Y u/4)*N+
        ((k:ℂ)^2*((n:ℂ)/4*A u))*I_sq
  · refine ⟨0,?_,?_⟩
    · apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [] with v
      rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,J]
    · rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,J]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
