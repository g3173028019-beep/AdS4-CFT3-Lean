import AdS4CFT3.DistantDiskFLMStressTensorTail
import AdS4CFT3.BulkDiskMaxwellFourierLowMomentum

/-!
# Every integer-spin primary's three-dimensional boost character

For the spin-j symmetric-traceless representation, the standard
SO(1,2) complexified weight decomposition has weights −j,…,j.
The product of two unit time reflections has rapidity 2η.
Taking its actual weight-space trace yields
χ_j(η)=1+2∑_{m=1}^j cosh(2mη). We prove its orientation bound and
exact small-relative-boost coefficient for arbitrary j, compare
independently with the explicit vector and rank-two contractions.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DistantDiskFLM.Vector
open BulkDiskModular.Maxwell.Fourier (sinhc square_factor)

def character (j : ℕ) (η : ℝ) := 1+2*∑m∈Finset.range j,cosh (2*((m:ℝ)+1)*η)
def weightMoment (j : ℕ) := ∑m∈Finset.range j,((m:ℝ)+1)^2
def nonzeroCorrection (j : ℕ) (η : ℝ) :=
  4*∑m∈Finset.range j,((m:ℝ)+1)^2*(BulkDiskModular.Maxwell.Fourier.sinhc (((m:ℝ)+1)*η))^2

theorem weight_sum (j : ℕ) : weightMoment j=(j:ℝ)*(j+1)*(2*j+1)/6 := by
  induction j with
  | zero => simp [weightMoment]
  | succ j ih =>
    unfold weightMoment at ⊢; rw [Finset.sum_range_succ]; change weightMoment j+((j:ℝ)+1)^2=_
    rw [ih]; push_cast; ring

theorem count (j : ℕ) : character j 0=2*(j:ℝ)+1 := by simp [character]; ring

theorem orientation_min (j : ℕ) (η : ℝ) : 2*(j:ℝ)+1≤character j η := by
  have H : (∑m∈Finset.range j,(1:ℝ))≤∑m∈Finset.range j,cosh (2*((m:ℝ)+1)*η) :=
    Finset.sum_le_sum (fun m _=>one_le_cosh _)
  simp at H; unfold character; linarith only [H]

theorem character_one (η : ℝ) : character 1 η=4*cosh η^2-1 := by
  simp [character,Finset.sum_range_succ,cosh_two_mul]
  nlinarith only [cosh_sq_sub_sinh_sq η]

theorem character_two (η : ℝ) : character 2 η=16*cosh η^4-12*cosh η^2+1 := by
  simp only [character,Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Nat.cast_one,zero_add,one_mul]
  rw [show 2*(1:ℝ)*η=2*η by ring,show 2*((1:ℝ)+1)*η=2*(2*η) by ring,cosh_two_mul (2*η)]
  rw [cosh_two_mul,sinh_two_mul]
  have H:=cosh_sq_sub_sinh_sq η
  linear_combination (norm:=ring_nf) ((-14)*cosh η^2-2*sinh η^2)*H

theorem boost_factor {j : ℕ} {η : ℝ} (H : η≠0) :
    (character j η-(2*(j:ℝ)+1))/η^2=nonzeroCorrection j η := by
  have E (m : ℕ) : cosh (2*((m:ℝ)+1)*η)-1=
      2*(((m:ℝ)+1)*η)^2*(sinhc (((m:ℝ)+1)*η))^2 := by
    let x:=((m:ℝ)+1)*η
    rw [show 2*((m:ℝ)+1)*η=2*x by unfold x; ring,cosh_two_mul]
    have A:=cosh_sq_sub_sinh_sq x
    have B:=square_factor ((m:ℝ)+1) η
    change x*sinhc x=sinh x at B
    rw [←B] at A ⊢; nlinarith only [A]
  unfold character nonzeroCorrection
  have S : (∑m∈Finset.range j,cosh (2*((m:ℝ)+1)*η))-j=
      ∑m∈Finset.range j,(cosh (2*((m:ℝ)+1)*η)-1) := by simp [Finset.sum_sub_distrib]
  have T : (∑m∈Finset.range j,(cosh (2*((m:ℝ)+1)*η)-1))=
      2*η^2*(∑m∈Finset.range j,((m:ℝ)+1)^2*(BulkDiskModular.Maxwell.Fourier.sinhc (((m:ℝ)+1)*η))^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; rw [E]; ring
  rw [show (1+2*∑m∈Finset.range j,cosh (2*((m:ℝ)+1)*η))-(2*(j:ℝ)+1)=
    2*((∑m∈Finset.range j,cosh (2*((m:ℝ)+1)*η))-j) by ring,S,T]
  field_simp [H]; ring

theorem correction_cont (j : ℕ) : Continuous (nonzeroCorrection j) := by
  unfold nonzeroCorrection
  have C:=BulkDiskModular.Maxwell.Fourier.sinhc_cont
  apply Continuous.const_mul
  apply continuous_finsetSum; intro m _
  have P : Continuous (fun η:ℝ=>((m:ℝ)+1)*η):=continuous_const.mul continuous_id
  exact ((C.comp P).pow 2).const_mul (((m:ℝ)+1)^2)

theorem small_relative_boost (j : ℕ) :
    Tendsto (fun η:ℝ=>(character j η-(2*(j:ℝ)+1))/η^2) (𝓝[≠] (0:ℝ))
      (𝓝 ((2:ℝ)/3*j*(j+1)*(2*j+1))) := by
  have C:=correction_cont j
  have V : nonzeroCorrection j 0=(2:ℝ)/3*j*(j+1)*(2*j+1) := by
    unfold nonzeroCorrection; simp [BulkDiskModular.Maxwell.Fourier.sinhc]
    change 4*weightMoment j=_; rw [weight_sum]; ring
  rw [←V]; apply C.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with η Hη
  exact (boost_factor (j:=j) (show η≠0 from Hη)).symm

#print axioms weight_sum
#print axioms orientation_min
#print axioms small_relative_boost
end AdS4CFT3.DistantDiskFLM.Vector
