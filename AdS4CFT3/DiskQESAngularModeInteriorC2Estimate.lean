import AdS4CFT3.DiskQESAngularModeInteriorDerivative
import AdS4CFT3.DiskQESAngularInfiniteLeadingTrace

/-!
# Frequency-independent second spatial jet bounds for physical modes

The exact interior Jacobi ODE gives
p u''=n² w u+j−p' u'. The mode amplitude decays as n⁻²
and the actual first derivative as n⁻¹; with the explicit
compact-subchart coefficient bounds, the second derivative
is controlled by the same source amplitude independent of
frequency. This gives uniform estimates for the complete
radial and angular second jets of smooth Fourier families,
including their mixed derivative n u'.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

def modeRadialConst (b c d a : ℝ) :=
  ((1/b^2)*(2/(a*(d-c)))+(1/(a*b^2*(1-d^2))+1)*(d-c))/(1-d^2)

def modeSecondConst (b c d a : ℝ) :=
  (1/(a*b^2*(1-d^2))+1+(2/b^3)*modeRadialConst b c d a)/(1-d^2)

theorem mode_radial_const_nonneg {b c d a : ℝ} (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1) (A : 0<a):
    0≤modeRadialConst b c d a := by
  have DD:0≤d:=B.le.trans (BC.trans CD.le)
  have P:=gap DD D
  have W:=sub_pos.mpr CD
  unfold modeRadialConst;positivity

theorem mode_second_const_nonneg {b c d a : ℝ} (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1) (A : 0<a):
    0≤modeSecondConst b c d a := by
  have DD:0≤d:=B.le.trans (BC.trans CD.le)
  have P:=gap DD D
  have R:=mode_radial_const_nonneg B BC CD D A
  unfold modeSecondConst;positivity

theorem actual_mode_uniform_height_bound {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a C : ℝ} (A : 0<a) (C0 : 0≤C) (B : ∀t∈Icc (0:ℝ) 1,|j t|≤C)
    (Z : ∀t∈Ioo (0:ℝ) a,j t=0):
    ∀t∈Icc (0:ℝ) 1,|positiveLeadingResponse n j t|≤(C/a)/(n:ℝ)^2 := by
  intro t T
  have E:=actual_positive_mode_uniform_cubic_decay N J A C0 B Z t T
  have V:0≤C/(a*(n:ℝ)^2):=div_nonneg C0 (mul_nonneg A.le (sq_nonneg _))
  exact (E.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ T.1 T.2 : t^3≤1) V).trans_eq (mul_one _))).trans_eq (by ring)

theorem actual_mode_radial_deriv_uniform_decay {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a C b c d : ℝ} (A : 0<a) (C0 : 0≤C) (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1)
    (U : ∀t∈Icc (0:ℝ) 1,|j t|≤C) (Z : ∀t∈Ioo (0:ℝ) a,j t=0)
    {t : ℝ} (X : t∈Icc b c):
    |deriv (positiveLeadingResponse n j) t|≤C*modeRadialConst b c d a/(n:ℝ) := by
  have S:=(actual_positive_leading_mode N J).physical
  have H:=actual_mode_interior_derivative_decay N S.equation S.heightCont B BC CD D
    (div_nonneg C0 A.le) C0 (actual_mode_uniform_height_bound N J A C0 U Z) U X
  apply H.trans_eq
  have P:=gap (B.le.trans (BC.trans CD.le)) D
  unfold modeRadialConst
  field_simp [A.ne',B.ne',P.ne',(sub_pos.mpr CD).ne',(show (n:ℝ)≠0 by exact_mod_cast N.ne')] <;>ring

theorem actual_mode_second_radial_uniform_bound {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a C b c d : ℝ} (A : 0<a) (C0 : 0≤C) (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1)
    (U : ∀t∈Icc (0:ℝ) 1,|j t|≤C) (Z : ∀t∈Ioo (0:ℝ) a,j t=0)
    {t : ℝ} (X : t∈Icc b c):
    |deriv (deriv (positiveLeadingResponse n j)) t|≤C*modeSecondConst b c d a := by
  let u:=positiveLeadingResponse n j
  have S:=(actual_positive_leading_mode N J).physical.equation
  have X0:t∈Icc b d:=⟨X.1,X.2.trans CD.le⟩
  have T:t∈Ioo (0:ℝ) 1:=⟨B.trans_le X.1,X.2.trans_lt (CD.trans D)⟩
  obtain ⟨P0,P1,P2,W⟩:=interior_weight_bounds B D X0
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have N1:1≤(n:ℝ):=by exact_mod_cast N
  have RC:=mode_radial_const_nonneg B BC CD D A
  have W0:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
  have P':|(-2/t^3:ℝ)|≤2/b^3:=by
    have H:=interior_radial_weight_deriv_bound B D X0
    have E:=jacobi_radial_weight_d T
    change HasDerivAt radialWeight (-2/t^3) t at E
    rw [E.deriv] at H
    exact H
  have A1:=actual_mode_uniform_height_bound N J A C0 U Z t (Ioo_subset_Icc_self T)
  have B1:=actual_mode_radial_deriv_uniform_decay N J A C0 B BC CD D U Z X
  have B2:|deriv u t|≤C*modeRadialConst b c d a:=B1.trans (div_le_self (mul_nonneg C0 RC) N1)
  have H:=((jacobi_radial_weight_d T).fun_mul (S.jets t T).2.hasDerivAt).unique (S.equation t T)
  change -2/t^3*deriv u t+radialWeight t*deriv (deriv u) t=(n:ℝ)^2*angularWeight t*u t+j t at H
  have E:radialWeight t*deriv (deriv u) t=(n:ℝ)^2*angularWeight t*u t+j t-(-2/t^3)*deriv u t:=by linarith only [H]
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have A2:(n:ℝ)^2*angularWeight t*|u t|≤C/(a*b^2*(1-d^2)):=by
    have M:=mul_le_mul_of_nonneg_left A1 (mul_nonneg (sq_nonneg (n:ℝ)) W0)
    have N:(n:ℝ)^2*angularWeight t*(C/a/(n:ℝ)^2)=angularWeight t*(C/a):=by field_simp [N0.ne']
    rw [N] at M
    exact M.trans ((mul_le_mul_of_nonneg_right W (div_nonneg C0 A.le)).trans_eq (by field_simp [A.ne',B.ne',P0.ne'] <;>ring))
  have B3:|(-2/t^3:ℝ)| * |deriv u t|≤(2/b^3)*(C*modeRadialConst b c d a):=
    mul_le_mul P' B2 (abs_nonneg _) (div_nonneg (by norm_num) (pow_nonneg B.le _))
  have D1:radialWeight t*|deriv (deriv u) t|≤C/(a*b^2*(1-d^2))+C+(2/b^3)*(C*modeRadialConst b c d a):=by
    rw [←abs_of_nonneg P,←abs_mul,E]
    apply (abs_sub _ _).trans
    gcongr
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ)),abs_of_nonneg W0]
      exact add_le_add A2 (U t (Ioo_subset_Icc_self T))
    · rw [abs_mul];exact B3
  have D2: (1-d^2)*|deriv (deriv u) t|≤radialWeight t*|deriv (deriv u) t|:=
    mul_le_mul_of_nonneg_right P1 (abs_nonneg _)
  have Z0:|deriv (deriv u) t|≤(C/(a*b^2*(1-d^2))+C+(2/b^3)*(C*modeRadialConst b c d a))/(1-d^2):=
    (le_div_iff₀ P0).mpr (by simpa only [mul_comm] using D2.trans D1)
  exact Z0.trans_eq (by unfold modeSecondConst;field_simp [A.ne',B.ne',P0.ne'] <;>ring)

#print axioms actual_mode_radial_deriv_uniform_decay
#print axioms actual_mode_second_radial_uniform_bound
end AdS4CFT3.DiskQES.Angular
