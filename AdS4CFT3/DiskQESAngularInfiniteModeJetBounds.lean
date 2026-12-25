import AdS4CFT3.DiskQESAngularModeInteriorC2Estimate

/-!
# Summable smooth-source Fourier data and all six true mode jets

A continuous radial coefficient family with common rim gap,
summable individual source amplitudes, and summable inverse-
square frequency weights allows both physical UV control and
termwise spatial differentiation. On each compact interior
subchart, the actual radial first/second derivatives and
angular first/second and mixed derivatives are bounded by
a common constant times the individual source amplitude.
This uses the verified O(n⁻²) height and O(n⁻¹) radial
derivative estimates, not formal differentiation of Fourier
series without convergence.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
variable {ι : Type*}

structure SummableInteriorFourierData (n : ι→ℕ) (j : ι→ℝ→ℝ) (a C : ℝ) (M : ι→ℝ) : Prop where
  uniform : UniformInteriorFourierData n j a C
  amplitude_nonneg : ∀i,0≤M i
  amplitude_summable : Summable M
  amplitude_bound : ∀i,∀t∈Icc (0:ℝ) 1,|j i t|≤M i

def realModeR (n : ℕ) (α : ℝ) (u : ℝ→ℝ) (t φ : ℝ) :=
  deriv u t*cos ((n:ℝ)*φ+α)
def realModeA (n : ℕ) (α : ℝ) (u : ℝ→ℝ) (t φ : ℝ) :=
  -(n:ℝ)*u t*sin ((n:ℝ)*φ+α)
def realModeRR (n : ℕ) (α : ℝ) (u : ℝ→ℝ) (t φ : ℝ) :=
  deriv (deriv u) t*cos ((n:ℝ)*φ+α)
def realModeRA (n : ℕ) (α : ℝ) (u : ℝ→ℝ) (t φ : ℝ) :=
  -(n:ℝ)*deriv u t*sin ((n:ℝ)*φ+α)
def realModeAA (n : ℕ) (α : ℝ) (u : ℝ→ℝ) (t φ : ℝ) :=
  -(n:ℝ)^2*u t*cos ((n:ℝ)*φ+α)

def interiorJetEnvelope (b c d a : ℝ) :=
  1/a+modeRadialConst b c d a+modeSecondConst b c d a

theorem interior_jet_envelope_nonneg {b c d a : ℝ} (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1) (A : 0<a):
    0≤ interiorJetEnvelope b c d a := by
  have R:=mode_radial_const_nonneg B BC CD D A
  have S:=mode_second_const_nonneg B BC CD D A
  unfold interiorJetEnvelope;positivity

theorem positive_mode_all_interior_jets_bound {n : ℕ} (N : 0<n) (α : ℝ) {j : ℝ→ℝ} (J : InteriorSource j)
    {a M b c d : ℝ} (A : 0<a) (M0 : 0≤M) (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1)
    (U : ∀t∈Icc (0:ℝ) 1,|j t|≤M) (Z : ∀t∈Ioo (0:ℝ) a,j t=0)
    {t : ℝ} (X : t∈Icc b c) (φ : ℝ):
    let u:=positiveLeadingResponse n j
    let E:=M*interiorJetEnvelope b c d a
    ‖u t*cos ((n:ℝ)*φ+α)‖≤E ∧ ‖realModeR n α u t φ‖≤E ∧
      ‖realModeA n α u t φ‖≤E ∧ ‖realModeRR n α u t φ‖≤E ∧
      ‖realModeRA n α u t φ‖≤E ∧ ‖realModeAA n α u t φ‖≤E := by
  dsimp only
  let u:=positiveLeadingResponse n j
  let E:=M*interiorJetEnvelope b c d a
  have T:t∈Icc (0:ℝ) 1:=⟨B.le.trans X.1,X.2.trans (CD.trans D).le⟩
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have N1:1≤(n:ℝ):=by exact_mod_cast N
  have N2:1≤(n:ℝ)^2:=by nlinarith only [N1,sq_nonneg ((n:ℝ)-1)]
  have A0:0≤M/a:=div_nonneg M0 A.le
  have R0:=mode_radial_const_nonneg B BC CD D A
  have S0:=mode_second_const_nonneg B BC CD D A
  have U1:|u t|≤(M/a)/(n:ℝ)^2:=actual_mode_uniform_height_bound N J A M0 U Z t T
  have U2:|deriv u t|≤M*modeRadialConst b c d a/(n:ℝ):=actual_mode_radial_deriv_uniform_decay N J A M0 B BC CD D U Z X
  have U3:|deriv (deriv u) t|≤M*modeSecondConst b c d a:=actual_mode_second_radial_uniform_bound N J A M0 B BC CD D U Z X
  have A1:0≤1/a:=one_div_nonneg.mpr A.le
  have V1:M/a≤E:=by
    unfold E interiorJetEnvelope
    rw [←mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith only [R0,S0]) M0
  have V2:M*modeRadialConst b c d a≤E:=by
    unfold E interiorJetEnvelope
    exact mul_le_mul_of_nonneg_left (by linarith only [A1,S0]) M0
  have V3:M*modeSecondConst b c d a≤E:=by
    unfold E interiorJetEnvelope
    exact mul_le_mul_of_nonneg_left (by linarith only [A1,R0]) M0
  have C1:|cos ((n:ℝ)*φ+α)|≤1:=abs_cos_le_one _
  have S1:|sin ((n:ℝ)*φ+α)|≤1:=abs_sin_le_one _
  have H1:|u t|≤M/a:=U1.trans (div_le_self A0 N2)
  have H2:|deriv u t|≤M*modeRadialConst b c d a:=U2.trans (div_le_self (mul_nonneg M0 R0) N1)
  have H3:(n:ℝ)^2*|u t|≤M/a:=by
    have L:=(le_div_iff₀ (sq_pos_of_pos N0)).mp U1
    simpa only [mul_comm] using L
  have H4:(n:ℝ)*|u t|≤M/a:=by
    have L:(n:ℝ)≤(n:ℝ)^2:=by nlinarith only [N1,sq_nonneg ((n:ℝ)-1)]
    exact (mul_le_mul_of_nonneg_right L (abs_nonneg _)).trans H3
  have H5:(n:ℝ)*|deriv u t|≤M*modeRadialConst b c d a:=by
    have L:=(le_div_iff₀ N0).mp U2
    simpa only [mul_comm] using L
  change ‖u t*cos ((n:ℝ)*φ+α)‖≤E ∧ ‖realModeR n α u t φ‖≤E ∧
    ‖realModeA n α u t φ‖≤E ∧ ‖realModeRR n α u t φ‖≤E ∧
    ‖realModeRA n α u t φ‖≤E ∧ ‖realModeAA n α u t φ‖≤E
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Real.norm_eq_abs,abs_mul]
    exact ((mul_le_mul_of_nonneg_left C1 (abs_nonneg _)).trans_eq (mul_one _)).trans (H1.trans V1)
  · unfold realModeR;rw [Real.norm_eq_abs,abs_mul]
    exact ((mul_le_mul_of_nonneg_left C1 (abs_nonneg _)).trans_eq (mul_one _)).trans (H2.trans V2)
  · unfold realModeA;rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg N0.le]
    exact ((mul_le_mul_of_nonneg_left S1 (mul_nonneg N0.le (abs_nonneg _))).trans_eq (mul_one _)).trans (H4.trans V1)
  · unfold realModeRR;rw [Real.norm_eq_abs,abs_mul]
    exact ((mul_le_mul_of_nonneg_left C1 (abs_nonneg _)).trans_eq (mul_one _)).trans (U3.trans V3)
  · unfold realModeRA;rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg N0.le]
    exact ((mul_le_mul_of_nonneg_left S1 (mul_nonneg N0.le (abs_nonneg _))).trans_eq (mul_one _)).trans (H5.trans V2)
  · unfold realModeAA;rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (n:ℝ))]
    exact ((mul_le_mul_of_nonneg_left C1 (mul_nonneg (sq_nonneg (n:ℝ)) (abs_nonneg _))).trans_eq (mul_one _)).trans (H3.trans V1)

#print axioms positive_mode_all_interior_jets_bound
end AdS4CFT3.DiskQES.Angular
