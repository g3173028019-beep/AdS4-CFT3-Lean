import AdS4CFT3.DoubleRankFourier
import AdS4CFT3.DoubleRankFubini
import AdS4CFT3.TwoSourceDictionary
/-! # Interference zeros in a genuine interacting real-mass ABJM partition
At k=1, N=2 the actual two-node Abel integral can vanish for two nonzero
real masses, although the classical supergravity filling remains regular.
This proves a finite-rank obstruction, not a thermodynamic phase boundary. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma phase_neg (p x:ℝ):char p (-x)=char (-p) x:=by unfold char;ring_nf
lemma shape_fact (a s t:ℝ):shape 1 a s t=G a t*Two.V s t:=by rw [Two.Vident];simp [shape,G];ring
lemma shape_slice {a p:ℝ} (ha:a≠0) (hp:p≠0):
    (∫s:ℝ,char p s*((∫t:ℝ,shape 1 a s t:ℝ):ℂ))=
       ((2*sin (p*a)/(p*sinh a)*(π/cosh (π*p/2))*(π*p/sinh (π*p)):ℝ):ℂ):=by
  let D:ℂ:=(p:ℂ)*Complex.I
  have hd:D≠0:=mul_ne_zero (by exact_mod_cast hp) Complex.I_ne_zero
  have hg:=G_int ha
  have hplus:=charint hg p;have hminus:=charint hg (-p)
  have inner(t:ℝ):(∫s:ℝ,char p s*(shape 1 a s t:ℂ))=
     (FT logistic p/D)*(char p t*(G a t:ℂ)-char (-p) t*(G a t:ℂ)):=by
    have he(s:ℝ):char p s*(shape 1 a s t:ℂ)=(G a t:ℂ)*(char p s*(Two.V s t:ℂ)):=by rw [shape_fact];push_cast;ring
    simp_rw [he,integral_const_mul]
    change (G a t:ℂ)*FT (fun s=>Two.V s t) p=_
    have H:=V_transform t p;rw [phase_neg] at H
    change D*_= _ at H
    field_simp [hd];linear_combination (G a t:ℂ)*H
  have h0:(∫s:ℝ,char p s*((∫t:ℝ,shape 1 a s t:ℝ):ℂ))=
      (FT logistic p/D)*(FT (G a) p-FT (G a) (-p)):=by
    simp_rw [←integral_complex_ofReal,←integral_const_mul]
    rw [integral_integral_swap (shape_int a p)];simp_rw [inner,integral_const_mul,integral_sub hplus hminus];rfl
  have hlog:FT logistic p=((π*p/sinh (π*p):ℝ):ℂ):=by
    unfold FT;simp_rw [mul_comm (char p _)];exact logistic_transform hp
  rw [h0,hlog,G_transform ha,G_transform ha,char_sine,char_sine]
  have hpC:(p:ℂ)≠0:=by exact_mod_cast hp
  have haC:(sinh a:ℂ)≠0:=by exact_mod_cast sinh_ne_zero.mpr ha
  have hS:(sinh (π*p):ℂ)≠0:=by exact_mod_cast sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hp)
  have hC:(cosh (π*p/2):ℂ)≠0:=by exact_mod_cast (cosh_pos _).ne'
  simp only [neg_mul,mul_neg,neg_div,sin_neg,cosh_neg]
  unfold D;push_cast;field_simp [Complex.I_ne_zero,hpC,haC,hS,hC] <;> ring
theorem full_partition {m t:ℝ} (hm:m≠0) (ht:t≠0):
    Mixed.sourceZ 1 2 m (t:ℂ)=((sin (π*m*t/2)/
      (8*cosh (π*m/2)*cosh (π*t/2)*sinh (π*m)*sinh (π*t)):ℝ):ℂ):=by
  rw [Mixed.source_eq (by decide) 2 m (t:=(t:ℂ)) (by simp),partition_shape (k:=1) (by decide)]
  have ha:(-π*m)/2≠0:=div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pi_pos.ne') hm) (by norm_num)
  rw [shape_slice ha (neg_ne_zero.mpr ht)]
  have hsin:(-t)*((-π*m)/2)=π*m*t/2:=by ring
  simp only [hsin,mul_neg,neg_mul,neg_div,sinh_neg,cosh_neg]
  have hs:sinh (π*m)=2*sinh (π*m/2)*cosh (π*m/2):=by convert sinh_two_mul (π*m/2) using 1 <;> ring
  unfold Two.scale;push_cast
  rw [show Complex.sinh ((π:ℂ)*m)=2*Complex.sinh ((π:ℂ)*m/2)*Complex.cosh ((π:ℂ)*m/2) by exact_mod_cast hs]
  field_simp [show (m:ℂ)≠0 by exact_mod_cast hm,show (t:ℂ)≠0 by exact_mod_cast ht,
    show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne'] <;> ring
theorem zero_locus {m t:ℝ} (hm:m≠0) (ht:t≠0):
    Mixed.sourceZ 1 2 m (t:ℂ)=0 ↔ ∃j:ℤ, m*t=2*(j:ℝ) := by
  have hden:8*cosh (π*m/2)*cosh (π*t/2)*sinh (π*m)*sinh (π*t)≠0:=by
    exact mul_ne_zero (mul_ne_zero (by positivity) (sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hm))) (sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' ht))
  rw [full_partition hm ht,Complex.ofReal_eq_zero,div_eq_zero_iff];simp only [hden,or_false]
  rw [sin_eq_zero_iff]
  constructor
  · rintro ⟨j,hj⟩;refine ⟨j,?_⟩;apply mul_left_cancel₀ pi_pos.ne';linear_combination -2*hj
  · rintro ⟨j,hj⟩;refine ⟨j,?_⟩;linear_combination -(π/2)*hj
end AdS4CFT3.MassGas.Double
