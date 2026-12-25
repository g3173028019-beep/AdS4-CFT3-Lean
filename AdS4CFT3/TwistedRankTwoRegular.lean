import AdS4CFT3.TwistedRankTwoSolution
/-! # The interacting rank-two solution is a nonsingular positive handle
Positive real parts of all four bifundamental ratios force strict negative
imaginary part of every scattering derivative. The proven dissipation
criterion prevents a zero Bethe determinant; the complete matrix-model
weight is finite, nonzero and positive. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset Set
theorem scatter_dissipative {z:ℂ}(h:0<z.re):0< -(scatter z).im:=by
  have hz:z≠0:=by intro e;simpa [e] using h
  have H:z+z⁻¹=(1+z^2)/z:=by field_simp [hz];ring
  have E:scatter z= -4*I/(z+z⁻¹):=by rw [H,div_div_eq_mul_div,scatter_form]
  have Hr:0<(z+z⁻¹).re:=by rw [Complex.add_re,Complex.inv_re];exact add_pos h (div_pos h (Complex.normSq_pos.mpr hz))
  have Hnz:z+z⁻¹≠0:=by intro e;simpa [e] using Hr
  have hn:=Complex.normSq_pos.mpr Hnz
  rw [E,Complex.div_im];norm_num [Complex.mul_re,Complex.mul_im]
  rw [Complex.add_re,Complex.inv_re] at Hr
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (show (0:ℝ)<4 by norm_num) Hr)) hn
theorem right_regular {z:ℂ}(h:0<z.re):1-I*z≠0 ∧ 1+I*z≠0:=by
  constructor <;>intro e <;>have g:=congrArg Complex.im e <;>simp [Complex.mul_im] at g <;>linarith
namespace RankTwo
theorem p_sq_pos {r:ℝ}(h:3≤r):0<((p r)^2).re:=by
  have ⟨hb,h1⟩:=positive_ab h
  have ha:0<A r:=by linarith
  have hn:(A r:ℂ)+I*B r≠0:=by intro e;have g:=congrArg Complex.re e;simp [Complex.mul_re] at g;exact ha.ne' g
  have d:=Complex.normSq_pos.mpr hn
  rw [p_sq,Complex.div_re];simp [Complex.mul_re,Complex.mul_im];rw [←add_div];apply div_pos _ d
  nlinarith [mul_pos h1 (show 0<A r+B r by linarith)]
private theorem four_pos (g:Fin 2→Fin 2→ℂ)(a:0<(g 0 0).re)(b:0<(g 0 1).re)(c:0<(g 1 0).re)(d:0<(g 1 1).re)(i j:Fin 2):0<(g i j).re:=by
  have LR(v:Fin 2):v=0 ∨ v=1:=by omega
  rcases LR i with rfl|rfl <;>rcases LR j with rfl|rfl <;>assumption
private theorem four_cayley (g:Fin 2→Fin 2→ℂ)(p q:ℂ)(e₀:g 0 0=p)(e₁:g 0 1=q)(e₂:g 1 0=(g 0 1)⁻¹)(e₃:g 1 1=(g 0 0)⁻¹)(hp:0<p.re)(hq:0<q.re)(i j:Fin 2):0<(g i j).re:=by
  have ip (z:ℂ)(hh:0<z.re):0<(z⁻¹).re:=by rw [Complex.inv_re];apply div_pos hh (Complex.normSq_pos.mpr (by intro e;simpa [e] using hh))
  apply four_pos g _ _ _ _ i j
  · rwa [e₀]
  · rwa [e₁]
  · rw [e₂,e₁];exact ip q hq
  · rw [e₃,e₀];exact ip p hp
private theorem invsq_pos {r:ℝ}(hr:0<r):0<(1/(r:ℂ)^2).re:=by
  have e:(1/(r:ℂ)^2)=((1/r^2:ℝ):ℂ):=by push_cast <;>rfl
  rw [e,Complex.ofReal_re];positivity
attribute [local irreducible] zratio p in
theorem zratio_pos {r:ℝ}(h:3≤r)(i j:Fin 2):0<(zratio r i j).re:=by
  have hr:0<r:=by linarith
  exact four_cayley (zratio r) ((p r)^2) (1/(r:ℂ)^2) (ratio00 hr) (ratio01 hr) (ratio10 r) (ratio11 r) (p_sq_pos h) (invsq_pos hr) i j
theorem z2_nonzero {r:ℝ}(hr:0<r)(u:Cartan 2):z2 r u≠0:=by cases u <;>simp [z2,paired,two_nz hr]
theorem z2_scattering {r:ℝ}(h:3≤r):noScatteringZero (z2 r):=fun i j=>right_regular (zratio_pos h i j)
theorem z2_det {r:ℝ}(h:3≤r)(he:eqn r=0):(ordinaryAt 1 (z2 r)).det≠0:=by
  have F:=finite_solution h he
  have S:(multiplicative 1 (z2 r))=fun _=>1:=funext (fun u=>F u)
  unfold ordinaryAt;rw [Matrix.det_mul,Matrix.det_diagonal,S];simp only [prod_const_one,one_mul,Nat.cast_one]
  exact det_ne_zero_dissipative (k:=1) one_ne_zero (fun i j=>scatter_dissipative (zratio_pos h i j))
theorem z2_matter {r:ℝ}(h:3≤r)(i j:Fin 2):matterAt (z2 r) i j≠0:=by
  let x:=z2 r (low i);let y:=z2 r (high j)
  have nx:x≠0:=z2_nonzero (by linarith) _
  have F:=z2_scattering h i j
  change 1-I*(y/x)≠0 ∧ 1+I*(y/x)≠0 at F
  have hy:y-I*x=(-I)*x*(1+I*(y/x)):=by field_simp [nx];linear_combination y*Complex.I_sq
  have hx:x-I*y=x*(1-I*(y/x)):=by field_simp [nx]
  change (y-I*x)*(x-I*y)≠0;rw [hy,hx]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) nx) F.2) (mul_ne_zero nx F.1)
theorem z2_vector {r:ℝ}(h:3≤r)(i j:Fin 2):vectorAt (z2 r) i j≠0:=by
  have hr:0<r:=by linarith
  by_cases e:i=j
  · simp [vectorAt,e]
  · have f(i j:Fin 2)(hij:i≠j):1-two r j/two r i≠0:=by
      intro E;exact hij ((two_injective h ((div_eq_one_iff_eq (two_nz hr i)).mp (sub_eq_zero.mp E).symm)).symm)
    have hv:=f i j e
    change (if i=j then 1 else (1-two r j/two r i)*(1-starRingEnd ℂ (two r j)/starRingEnd ℂ (two r i)))≠0
    rw [if_neg e];apply mul_ne_zero hv
    have H:starRingEnd ℂ (1-two r j/two r i)≠0:=(map_ne_zero (starRingEnd ℂ)).mpr hv
    simpa only [map_sub,map_div₀,map_one] using H
theorem z2_positive {r:ℝ}(h:3≤r)(he:eqn r=0):0<(handleAt 1 (z2 r)).re:=by
  have hr:0<r:=by linarith
  have nz:handleAt 1 (z2 r)≠0:=by
    unfold handleAt;apply mul_ne_zero (pow_ne_zero _ (by norm_num));apply pow_ne_zero;apply mul_ne_zero (z2_det h he)
    apply div_ne_zero (prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>z2_matter h i j)
    apply mul_ne_zero _ (prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>z2_vector h i j)
    apply prod_ne_zero_iff.mpr;intro i _;apply pow_ne_zero;exact mul_ne_zero (z2_nonzero hr _) (z2_nonzero hr _)
  have E:=paired_nonnegative 1 (two r) (two_nz hr)
  change handleAt 1 (z2 r)=_ at E
  let a:ℝ:=‖amplitude 1 (two r)‖^2;have hp:0≤a:=sq_nonneg _
  change handleAt 1 (z2 r)=(a:ℂ) at E
  rw [E] at nz ⊢;simp only [Complex.ofReal_ne_zero] at nz;exact lt_of_le_of_ne hp nz.symm
attribute [local irreducible] z2 handleAt ordinaryAt in
theorem exists_genuine_positive:∃r∈Icc (3:ℝ) 4,z2 r∈solutionSet 2 1 ∧ (ordinaryAt 1 (z2 r)).det≠0 ∧ 0<(handleAt 1 (z2 r)).re:=by
  obtain ⟨r,hr,h⟩:=root_interval;refine ⟨r,hr,?_,?_,?_⟩
  · exact finite_solution (r:=r) hr.1 h
  · exact z2_det (r:=r) hr.1 h
  · exact z2_positive (r:=r) hr.1 h
#print axioms exists_genuine_positive
end RankTwo
end AdS4CFT3.Twisted.AlgebraicBethe
