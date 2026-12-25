import AdS4CFT3.HopfCalibration
/-! Toric Fubini--Study volume determinant in complex dimension n.
Moment simplex coordinates are t_i=|z_i|², t_0=1-Σt_i; angles have
primitive period 2π. The radial and angular Gram blocks are inverse
up to 1/4, hence the full real volume density is 2^{-n}. -/
noncomputable section
namespace AdS4CFT3.ToricGram
open Matrix
open scoped BigOperators
abbrev Vec (n:ℕ):=Fin n→ℝ
def head {n:ℕ} (t:Vec n):ℝ:=1-∑i,t i
def Rad {n:ℕ} (t:Vec n):Matrix (Fin n) (Fin n) ℝ:=fun i j=>(if i=j then (t i)⁻¹ else 0)+(head t)⁻¹
def Ang {n:ℕ} (t:Vec n):Matrix (Fin n) (Fin n) ℝ:=fun i j=>(if i=j then t i else 0)-t i*t j
theorem cols {n:ℕ} (t:Vec n) (j:Fin n):(∑i,Ang t i j)=head t*t j:=by
  simp [Ang,Finset.sum_sub_distrib,←Finset.sum_mul,head];ring
theorem inverse {n:ℕ} (t:Vec n) (ht:∀i,t i≠0) (h0:head t≠0):Rad t*Ang t=1:=by
  ext i j;rw [Matrix.mul_apply]
  change (∑l,((if i=l then (t i)⁻¹ else 0)+(head t)⁻¹)*Ang t l j)=_
  simp_rw [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,cols]
  rw [Ang,Matrix.one_apply];split_ifs with h <;> field_simp [ht i,h0] <;> ring
def metric {n:ℕ} (t:Vec n):Matrix (Fin n⊕Fin n) (Fin n⊕Fin n) ℝ:=Matrix.fromBlocks ((1/4:ℝ) • Rad t) 0 0 (Ang t)
theorem determinant {n:ℕ} (t:Vec n) (ht:∀i,t i≠0) (h0:head t≠0):(metric t).det=(1/4:ℝ)^n:=by
  rw [metric,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,mul_assoc,←Matrix.det_mul,inverse t ht h0,Matrix.det_one,mul_one,Fintype.card_fin]
theorem density {n:ℕ} (t:Vec n) (ht:∀i,0<t i) (h0:0<head t):Real.sqrt (metric t).det=(1/2:ℝ)^n:=by
  rw [determinant t (fun i=>(ht i).ne') h0.ne',show (1/4:ℝ)^n=((1/2:ℝ)^n)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num,Real.sqrt_sq (by positivity)]

theorem radial_form {n:ℕ} (t a:Vec n):dotProduct a ((Rad t).mulVec a)=
    (∑i,a i)^2/head t+∑i,(a i)^2/t i:=by
  have h (i:Fin n):(Rad t).mulVec a i=(t i)⁻¹*a i+(head t)⁻¹*∑j,a j:=by
    change (∑j,((if i=j then (t i)⁻¹ else 0)+(head t)⁻¹)*a j)=_
    simp [add_mul,ite_mul,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [dotProduct,h,mul_add,Finset.sum_add_distrib]
  rw [←Finset.sum_mul (s:=Finset.univ) (f:=a)];simp only [div_eq_mul_inv]
  have e:(∑i,a i*((t i)⁻¹*a i))=∑i,a i^2*(t i)⁻¹:=by apply Finset.sum_congr rfl;intro i _;ring
  rw [e];ring
theorem angular_form {n:ℕ} (t b:Vec n):dotProduct b ((Ang t).mulVec b)=∑i,t i*(b i)^2-(∑i,t i*b i)^2:=by
  have h (i:Fin n):(Ang t).mulVec b i=t i*b i-t i*∑j,t j*b j:=by
    change (∑j,((if i=j then t i else 0)-t i*t j)*b j)=_
    simp [sub_mul,ite_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  simp only [dotProduct,h,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl;intro i _;ring
  · simp_rw [←mul_assoc];rw [←Finset.sum_mul];simp only [mul_comm (b _) (t _),pow_two]
end AdS4CFT3.ToricGram
#print axioms AdS4CFT3.ToricGram.density
#print axioms AdS4CFT3.ToricGram.radial_form
#print axioms AdS4CFT3.ToricGram.angular_form
