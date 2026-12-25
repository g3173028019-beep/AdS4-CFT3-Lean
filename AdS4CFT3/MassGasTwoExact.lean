import AdS4CFT3.MassGasTwoSlice
import AdS4CFT3.MassGasTwoChart

/-! # Exact interacting rank-two partition, levels one and two
Evaluates the mass-dependent matrix integral itself, not a fit or an
assumed Airy/determinant formula. Both source-zero values are included. -/
noncomputable section
namespace AdS4CFT3.MassGas.Two
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

lemma half_cosh (t:ℝ) : 1+cosh t=2*cosh (t/2)^2 := by
  calc _ = 1+cosh (2*(t/2)) := by congr 2;ring
       _ = _ := by rw [cosh_two_mul];linarith [cosh_sq_sub_sinh_sq (t/2)]
lemma half_tanh (t:ℝ) : sinh t/(1+cosh t)=tanh (t/2) := by
  rw [half_cosh,tanh_eq_sinh_div_cosh,show sinh t=2*sinh (t/2)*cosh (t/2) by
      convert sinh_two_mul (t/2) using 2;ring]
  field_simp [(cosh_pos _).ne'] <;> ring
lemma shape1 (s t:ℝ) : shape 1 s t=slice 0 s t := by simp [shape,slice,tanh_eq_sinh_div_cosh]
lemma shape2 (s t:ℝ) : shape 2 s t=slice 1 s t := by simp [shape,slice,half_tanh]
lemma H1log (t:ℝ) : H 1 t=2*logistic t := by
  rw [H,half_cosh,logistic_sq,boltz];ring

lemma H0_transform (p:ℝ) : (∫t:ℝ,(H 0 t:ℂ)*char p t)=((π/cosh (π*p/2):ℝ):ℂ) := by
  let g (x:ℝ):ℂ := (boltz x:ℂ)*char (p/2) x
  have he (t:ℝ) : (H 0 t:ℂ)*char p t=2*g (2*t) := by
    have hc : char (p/2) (2*t)=char p t := by unfold char;congr 3;ring
    dsimp only [g];rw [hc,Hzero];push_cast;ring
  simp_rw [he,integral_const_mul,Measure.integral_comp_mul_left]
  unfold g;rw [sech_transform,Complex.real_smul];norm_num;ring_nf

def ltf (p:ℝ) : ℂ := ∫s:ℝ,(logistic s:ℂ)*char p s
theorem partition_k1 (m:ℝ) : partition 1 2 m =
    (1/(16*π*cosh (π*m/2)):ℝ)*ltf (-m) := by
  rw [partition_shape (k:=1) (by decide)];simp_rw [shape1]
  rw [slice_fourier (a:=0) (by norm_num),H0_transform]
  change (scale 1:ℂ)*(2*_*ltf (-m))=_
  rw [show π*(-m)/2= -(π*m/2) by ring,cosh_neg]
  unfold scale;push_cast;field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne'] <;> ring

theorem partition_k2 (m:ℝ) : partition 2 2 m =
    (1/(32*π^2):ℝ)*(ltf (-m))^2 := by
  rw [partition_shape (k:=2) (by decide)];simp_rw [shape2]
  rw [slice_fourier (a:=1) (by norm_num)]
  have he (s:ℝ) : (H 1 s:ℂ)*char (-m) s=2*((logistic s:ℂ)*char (-m) s) := by rw [H1log];push_cast;ring
  simp_rw [he,integral_const_mul]
  unfold scale ltf;push_cast;ring

theorem partition_k1_zero : partition 1 2 0=(1/(16*π):ℝ) := by
  rw [partition_k1];simp [ltf,logistic_transform_zero]
theorem partition_k2_zero : partition 2 2 0=(1/(32*π^2):ℝ) := by
  rw [partition_k2];simp [ltf,logistic_transform_zero]

theorem partition_k1_nonzero {m:ℝ} (hm:m≠0) :
    partition 1 2 m=(m/(16*sinh (π*m)*cosh (π*m/2)):ℝ) := by
  rw [partition_k1,ltf,logistic_transform (neg_ne_zero.mpr hm),mul_neg,sinh_neg]
  push_cast;field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne'] <;> ring
theorem partition_k2_nonzero {m:ℝ} (hm:m≠0) :
    partition 2 2 m=(1/(32*π^2)*(π*m/sinh (π*m))^2:ℝ) := by
  rw [partition_k2,ltf,logistic_transform (neg_ne_zero.mpr hm),mul_neg,sinh_neg]
  push_cast;ring

end AdS4CFT3.MassGas.Two
