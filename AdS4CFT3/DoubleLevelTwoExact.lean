import AdS4CFT3.DoubleLevelTwoShape
/-! # Rank two, level two: exact squared interference instead of a sign-changing sine
The momentum-eigenvalue interaction factor is a translated second
difference; its second Fourier phase is retained before integration. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma G2_transform (a:ℝ) {p:ℝ} (hp:p≠0):FT (G2 a) p=
    (char p a-char p (-a))^2*FT logistic p/(2*(sinh a:ℂ)^2*((p:ℂ)*Complex.I)):=by
  let f:ℝ→ℝ:=fun t=>Two.V t a
  have hm:=charint (shift_int f (V_int a) (-a)) p;have hP:=charint (shift_int f (V_int a) a) p
  have he(t:ℝ):char p t*(G2 a t:ℂ)=(char p t*(f (t+ -a):ℂ)-char p t*(f (t+a):ℂ))/(2*(sinh a:ℂ)^2):=by
    unfold G2 f;rw [sub_eq_add_neg t a];push_cast;ring
  have hV:=V_transform a p
  have hd:(p:ℂ)*Complex.I≠0:=mul_ne_zero (by exact_mod_cast hp) Complex.I_ne_zero
  have hh:FT f p=(char p a-char p (-a))*FT logistic p/((p:ℂ)*Complex.I):=
    (eq_div_iff hd).mpr (by rw [mul_comm];exact hV)
  conv_lhs => unfold FT
  simp_rw [he,integral_div,integral_sub hm hP,shiftFT,neg_neg,hh];ring
lemma second_slice {a p:ℝ} (ha:a≠0) (hp:p≠0):
    (∫s:ℝ,char p s*((∫t:ℝ,shape 2 a s t:ℝ):ℂ))=
     ((4*sin (p*a)^2/(p^2*sinh a^2)*(π*p/sinh (π*p))^2:ℝ):ℂ):=by
  let D:ℂ:=(p:ℂ)*Complex.I
  have hd:D≠0:=mul_ne_zero (by exact_mod_cast hp) Complex.I_ne_zero
  have hg:=G2_int a
  have hplus:=charint hg p;have hminus:=charint hg (-p)
  have inner(t:ℝ):(∫s:ℝ,char p s*(shape 2 a s t:ℂ))=
     (FT logistic p/D)*(char p t*(G2 a t:ℂ)-char (-p) t*(G2 a t:ℂ)):=by
    have he(s:ℝ):char p s*(shape 2 a s t:ℂ)=(G2 a t:ℂ)*(char p s*(Two.V s t:ℂ)):=by rw [shape2_fact ha];push_cast;ring
    simp_rw [he,integral_const_mul]
    change (G2 a t:ℂ)*FT (fun s=>Two.V s t) p=_
    have H:=V_transform t p;rw [phase_neg] at H
    change D*_= _ at H
    field_simp [hd];linear_combination (G2 a t:ℂ)*H
  have h0:(∫s:ℝ,char p s*((∫t:ℝ,shape 2 a s t:ℝ):ℂ))=
      (FT logistic p/D)*(FT (G2 a) p-FT (G2 a) (-p)):=by
    simp_rw [←integral_complex_ofReal,←integral_const_mul]
    rw [integral_integral_swap (shape2_int a p)];simp_rw [inner,integral_const_mul,integral_sub hplus hminus];rfl

  have hlog(q:ℝ)(h:q≠0):FT logistic q=((π*q/sinh (π*q):ℝ):ℂ):=by
    unfold FT;simp_rw [mul_comm (char q _)];exact logistic_transform h
  rw [h0,G2_transform a hp,G2_transform a (neg_ne_zero.mpr hp),char_sine,char_sine,hlog p hp,hlog (-p) (neg_ne_zero.mpr hp)]
  simp only [neg_mul,mul_neg,neg_div,sin_neg,sinh_neg,neg_div_neg_eq]
  have hpC:(p:ℂ)≠0:=by exact_mod_cast hp
  have haC:(sinh a:ℂ)≠0:=by exact_mod_cast sinh_ne_zero.mpr ha
  have hS:(sinh (π*p):ℂ)≠0:=by exact_mod_cast sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hp)
  unfold D;push_cast;field_simp [Complex.I_ne_zero,hpC,haC,hS] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
theorem level_two {m t:ℝ} (hm:m≠0) (ht:t≠0):Mixed.sourceZ 2 2 m (t:ℂ)=
    ((sin (π*m*t/2)^2/(8*sinh (π*m)^2*sinh (π*t)^2):ℝ):ℂ):=by
  rw [Mixed.source_eq (by decide) 2 m (t:=(t:ℂ)) (by simp),partition_shape (k:=2) (by decide)]
  have ha:(-π*m)/2≠0:=div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pi_pos.ne') hm) (by norm_num)
  rw [second_slice ha (neg_ne_zero.mpr ht)]
  have hsin:(-t)*((-π*m)/2)=π*m*t/2:=by ring
  simp only [hsin,mul_neg,neg_mul,neg_div,sinh_neg,cosh_neg,neg_sq]
  have hs:sinh (π*m)=2*sinh (π*m/2)*cosh (π*m/2):=by convert sinh_two_mul (π*m/2) using 1 <;> ring
  unfold Two.scale;push_cast
  rw [show Complex.sinh ((π:ℂ)*m)=2*Complex.sinh ((π:ℂ)*m/2)*Complex.cosh ((π:ℂ)*m/2) by exact_mod_cast hs]
  field_simp [show (t:ℂ)≠0 by exact_mod_cast ht,show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne'] <;> ring
theorem cosine_interference {m t:ℝ} (hm:m≠0) (ht:t≠0):Mixed.sourceZ 2 2 m (t:ℂ)=
    (((1-cos (π*m*t))/(16*sinh (π*m)^2*sinh (π*t)^2):ℝ):ℂ):=by
  rw [level_two hm ht];apply congrArg Complex.ofReal
  have hc:cos (π*m*t)=1-2*sin (π*m*t/2)^2:=by rw [←cos_two_mul_eq_one_sub];congr 1;ring
  rw [hc];ring
theorem level_two_nneg {m t:ℝ} (hm:m≠0) (ht:t≠0):0≤(Mixed.sourceZ 2 2 m (t:ℂ)).re:=by rw [level_two hm ht,Complex.ofReal_re];positivity
theorem level_two_zeros {m t:ℝ} (hm:m≠0) (ht:t≠0):
    Mixed.sourceZ 2 2 m (t:ℂ)=0 ↔ ∃j:ℤ, m*t=2*(j:ℝ) := by
  rw [←zero_locus hm ht,level_two hm ht,full_partition hm ht,Complex.ofReal_eq_zero,Complex.ofReal_eq_zero]
  have h1:=sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' hm);have h2:=sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' ht)
  simp [div_eq_zero_iff,h1,h2,(cosh_pos _).ne']
end AdS4CFT3.MassGas.Double
