import AdS4CFT3.MirrorTransform
import AdS4CFT3.MassGasProbability

/-! # Positive mirror form of the one-mass partition
All paired shifted Cauchy links have denominator 1+sinh²(πm/2) sech²(u).
This is a pointwise identity, including coincident eigenvalues and rank zero. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mirror
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter
open scoped Topology

def h (s:ℝ) := (cosh (s/2)^2)⁻¹
lemma h_bounds (s:ℝ) : 0<h s ∧ h s≤1 := by
  unfold h;constructor
  · positivity
  · apply inv_le_one_of_one_le₀;exact one_le_pow₀ (one_le_cosh _)
lemma h_even (s:ℝ) : h (-s)=h s := by simp [h,neg_div]
def factor (d s:ℝ) := boltz (s+d)/boltz s
lemma factor_diag (d:ℝ) : factor d 0=(cosh (d/2))⁻¹ := by simp [factor,boltz]
lemma factor_pair (d s:ℝ) : factor d s*factor d (-s)=(1+sinh (d/2)^2*h s)⁻¹ := by
  let u:=s/2;let v:=d/2
  have H : cosh (u+v)*cosh (u-v)=cosh u^2+sinh v^2 := by
    rw [cosh_add,cosh_sub]
    linear_combination (cosh u)^2*(cosh_sq_sub_sinh_sq v) + (sinh v)^2*(cosh_sq_sub_sinh_sq u)
  have Hp : 0<cosh u^2+sinh v^2 := by positivity
  simp only [factor,boltz,h,show (s+d)/2=u+v by dsimp [u,v];ring,
    show (-s+d)/2= -(u-v) by dsimp [u,v];ring,neg_div,cosh_neg]
  change _=(1+sinh v^2*(cosh u ^ 2)⁻¹)⁻¹
  have H' : 0<1+sinh v^2*(cosh u^2)⁻¹ := by positivity
  change ((2*cosh (u+v))⁻¹/(2*cosh u)⁻¹)*((2*cosh (u-v))⁻¹/(2*cosh u)⁻¹)=_
  field_simp [H'.ne',(cosh_pos _).ne']
  linear_combination -H

lemma pairs_step {n:ℕ} (f:Fin (n+1)→Fin (n+1)→ℝ) :
    pairProd f=(∏j:Fin n,f 0 j.succ)*pairProd (fun i j:Fin n=>f i.succ j.succ) := by
  unfold pairProd;rw [Fin.prod_univ_succ]
  simp only [Finset.prod_filter,Fin.prod_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,
    Fin.succ_pos,Fin.succ_lt_succ_iff,one_mul]
lemma ordered_pairs {n:ℕ} (f:Fin n→Fin n→ℝ) :
    (∏i,∏j,f i j)=(∏i,f i i)*pairProd (fun i j=>f i j*f j i) := by
  induction n with
  | zero=>simp [pairProd]
  | succ n ih=>
    rw [pairs_step];simp only [Fin.prod_univ_succ,Finset.prod_mul_distrib]
    rw [ih (fun i j:Fin n=>f i.succ j.succ)];ring

def pairWeight {n:ℕ} (u:Vec n) (t:ℝ) := pairProd (fun i j=>(1+t*h (u i-u j))⁻¹)
def mask {n:ℕ} (u:Vec n) (d:ℝ) := ((cosh (d/2))⁻¹)^n*pairWeight u (sinh (d/2)^2)
lemma ratio_mask {n:ℕ} (u:Vec n) (d:ℝ) :
    hyperRatio (fun i=>u i+d) u = hyperRatio u u*mask u d := by
  have hb (s:ℝ) : boltz (s+d)=boltz s*factor d s := by unfold factor;field_simp [show boltz s≠0 by unfold boltz;positivity]
  have H : (∏i,∏j,factor d (u i-u j))=mask u d := by
    rw [ordered_pairs];simp only [sub_self,factor_diag,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    unfold mask pairWeight;congr 1
    unfold pairProd;apply Finset.prod_congr rfl;intro i _;apply Finset.prod_congr rfl;intro j _
    dsimp only;rw [show u j-u i= -(u i-u j) by ring,factor_pair]
  unfold hyperRatio
  simp only [add_sub_add_right_eq_sub,show ∀i j,u i+d-u j=u i-u j+d by intros;ring,hb,Finset.prod_mul_distrib,H]
  ring

def scaled {n:ℕ} (k:ℕ) (x:Vec n) : Vec n := fun i=>x i/(k:ℝ)
lemma unshifted {n k:ℕ} (hk:0<k) (x:Vec n) :
    (∏i,(boltz (x i):ℂ))*(hyperRatio (scaled k x) (scaled k x):ℂ)=(2*(π:ℂ)*k)^n*(minor k x:ℂ) := by
  have h (ρ:Perm n): (∏i,(boltz (x i):ℂ))*links ρ (scaled k x,scaled k x)=gasTerm k ρ x := by
    unfold links gasTerm;apply congrArg ((∏i,(boltz (x i):ℂ))*·);apply Finset.prod_congr rfl;intro i _
    have hh (v:ℝ) : boltz (-v)=boltz v := by simp [boltz,neg_div]
    change (boltz (x i/k-x (ρ i)/k):ℂ)=_
    rw [show x i/k-x (ρ i)/k= -((x (ρ i)-x i)/k) by ring,hh]
  rw [←gasTerm_sum hk,hyperRatio_sum (scaled k x,scaled k x),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro ρ _;rw [mul_left_comm,h]

lemma shift_scaled {k n:ℕ} (hk:0<k) (d:ℝ) (q:Vec n) :
    dualSingle q*(hyperRatio (move d (nodes (csLevel k) q)).1 (nodes (csLevel k) q).2:ℂ) =
    (2*(π:ℂ)*k)^n*((minor k ((2*π) • q)*mask (scaled k ((2*π) • q)) d:ℝ):ℂ) := by
  let x:Vec n := (2*π) • q
  have hn:(nodes (csLevel k) q).1=scaled k x := by
    funext i;unfold nodes csLevel scaled;dsimp [x];field_simp [Real.pi_pos.ne'];ring
  have hd:dualSingle q=∏i,(boltz (x i):ℂ) := rfl
  change dualSingle q*(hyperRatio (fun i=>(nodes (csLevel k) q).1 i+d) (nodes (csLevel k) q).1:ℂ)=_
  rw [hn,ratio_mask,Complex.ofReal_mul,hd,←mul_assoc,unshifted hk,mul_assoc];push_cast;ring

lemma mirror_to_minor {k n:ℕ} (hk:0<k) (d:ℝ) :
    (∑ρ:Perm n,sgn ρ*reducedTerm d (csLevel k) ρ)=
      ((2*(π:ℂ))⁻¹)^n*(2*(π:ℂ)*k)^n*((∫x:Vec n,minor k x*mask (scaled k x) d:ℝ):ℂ) := by
  rw [mirror_sum];simp_rw [shift_scaled hk,integral_const_mul,integral_complex_ofReal]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x:Vec n=>minor k x*mask (scaled k x) d) _ (hR:=by positivity),
    Module.finrank_pi,Fintype.card_fin,smul_eq_mul];push_cast;rw [inv_pow];ring

/-- The physical *real*-mass partition now has no phase. -/
theorem positive_representation {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) :
    partition k n m = ((∫x:Vec n,minor k x*mask (scaled k x) (-π*m))/(n.factorial:ℝ):ℝ) := by
  have H:=terms_minor (n:=n) hk (-π*m)
  rw [mirror_to_minor hk,show -π*m/(2*π)= -m/2 by field_simp] at H
  have hπ:(π:ℂ)≠0 := by exact_mod_cast Real.pi_pos.ne'
  have hk':(k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have hq:((2*(π:ℂ))⁻¹)^n*(2*(π:ℂ)*k)^n≠0 := by positivity
  have hI:=mul_left_cancel₀ hq H;rw [partition,←hI];push_cast;ring

end AdS4CFT3.MassGas.Mirror
