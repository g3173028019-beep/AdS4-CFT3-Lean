import AdS4CFT3.TwistedFlavorDoubleCoverTwoColor
import AdS4CFT3.TwistedFlavorDoubleCoverPhysicalPoles
/-! # Physical rank-two odd Jacobian in tangent-half-angle variables
The trigonometric chart excludes Δ=π and Δ=0 only. We derive both
logarithmic scores from the original scattering factors. The identity
e₁(t)=e₃(t) is a consequence of the balanced original fugacity,
not a relation imposed on unrelated variables. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
def cay (u:ℝ):ℂ:=(1+I*(u:ℂ))/(1-I*(u:ℂ))
def cayY (t:Fin 4→ℝ):Four:=fun j=>cay (t j)

private theorem cay_den (u:ℝ):1-I*(u:ℂ)≠0:=by intro h;have r:=congrArg Complex.re h;norm_num [Complex.mul_re] at r
private theorem cay_num (u:ℝ):1+I*(u:ℂ)≠0:=by intro h;have r:=congrArg Complex.re h;norm_num [Complex.mul_re] at r
theorem cay_nonzero (u:ℝ):cay u≠0:=div_ne_zero (cay_num _) (cay_den _)
theorem cay_not_minus_one (u:ℝ):cay u≠ -1:=by
  intro h;have e:1+I*(u:ℂ)=(-1)*(1-I*(u:ℂ)):=(div_eq_iff (cay_den _)).mp h
  have q:(2:ℂ)=0:=by linear_combination e
  norm_num at q
theorem cay_not_one {u:ℝ}(nz:u≠0):cay u≠1:=by
  intro h;have e:1+I*(u:ℂ)=1*(1-I*(u:ℂ)):=(div_eq_iff (cay_den _)).mp h
  have q:(2:ℂ)*I*(u:ℂ)=0:=by linear_combination e
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr nz)) q

theorem angle_to_cayley {D:ℝ}(c:Real.cos (D/2)≠0):Complex.exp ((D:ℂ)*I)=cay (Real.tan (D/2)):=by
  let t:=D/2
  have phase(x:ℝ):Complex.exp ((x:ℂ)*I)=(Real.cos x:ℂ)+(Real.sin x:ℂ)*I:=by
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  have cn:(Real.cos t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr c
  have E:(D:ℂ)*I=(t:ℂ)*I-((-t:ℝ):ℂ)*I:=by dsimp [t];push_cast;ring
  rw [E,Complex.exp_sub,phase,phase,Real.cos_neg,Real.sin_neg]
  unfold cay;rw [Real.tan_eq_sin_div_cos];simp only [Complex.ofReal_div,Complex.ofReal_neg]
  change ((Real.cos t:ℂ)+(Real.sin t:ℂ)*I)/((Real.cos t:ℂ)+(-(Real.sin t:ℂ))*I)=_
  have n:1+I*(((Real.sin t:ℝ):ℂ)/(Real.cos t:ℂ))=((Real.cos t:ℂ)+(Real.sin t:ℂ)*I)/(Real.cos t:ℂ):=by field_simp <;>ring
  have d:1-I*(((Real.sin t:ℝ):ℂ)/(Real.cos t:ℂ))=((Real.cos t:ℂ)+(-(Real.sin t:ℂ))*I)/(Real.cos t:ℂ):=by field_simp <;>ring
  rw [n,d,div_div_div_cancel_right₀ cn]

private theorem single_plus {u:ℝ}(nz:u≠0):
    -cay u/(1-cay u)=1/2-I/(2*(u:ℂ)) ∧ 1/(cay u-1)= -1/2-I/(2*(u:ℂ)):=by
  have d:=cay_den u
  have m:1-cay u≠0:=sub_ne_zero.mpr (Ne.symm (cay_not_one nz))
  have p:cay u-1≠0:=sub_ne_zero.mpr (cay_not_one nz)
  have un:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr nz
  constructor <;>apply (div_eq_iff (by assumption)).mpr <;>unfold cay <;>field_simp [d,un] <;>
    (ring_nf <;>simp [Complex.I_sq] <;>ring)

private theorem single_minus (u:ℝ):
    cay u/(1+cay u)=1/2+I*(u:ℂ)/2 ∧ -1/(cay u+1)= -1/2+I*(u:ℂ)/2:=by
  have a:cay u+1≠0:=fun e=>cay_not_minus_one u (eq_neg_of_add_eq_zero_left e)
  have b:1+cay u≠0:=by rw [add_comm];exact a
  constructor <;>apply (div_eq_iff (by assumption)).mpr <;>unfold cay <;>field_simp [cay_den] <;>ring

theorem rank_one_sheet_scores (t:Fin 4→ℝ)(nz:∀i,t i≠0):
    score (cayY t) 1= -I/2*((∑i,1/t i:ℝ):ℂ) ∧
    score (cayY t) (-1)=I/2*((∑i,t i:ℝ):ℂ):=by
  obtain ⟨a₀,b₀⟩:=single_plus (nz 0);obtain ⟨a₁,b₁⟩:=single_plus (nz 1)
  obtain ⟨a₂,b₂⟩:=single_plus (nz 2);obtain ⟨a₃,b₃⟩:=single_plus (nz 3)
  obtain ⟨c₀,d₀⟩:=single_minus (t 0);obtain ⟨c₁,d₁⟩:=single_minus (t 1)
  obtain ⟨c₂,d₂⟩:=single_minus (t 2);obtain ⟨c₃,d₃⟩:=single_minus (t 3)
  simp only [score,logPrime,cayY,mul_one,mul_neg,sub_neg_eq_add,Fin.sum_univ_four]
  push_cast
  constructor
  · linear_combination a₂+a₃+b₀+b₁
  · linear_combination c₂+c₃+d₀+d₁

theorem balanced_cayley_identity (t:Fin 4→ℝ)(h:PhysicalPhase (cayY t))(nz:∀i,t i≠0):
    (∏i,t i)*(∑i,1/t i)=(∑i,t i):=by
  have e:=h.balanced
  unfold cayY cay at e
  field_simp [cay_den] at e
  have im:=congrArg Complex.im e
  simp [Complex.mul_im,Complex.mul_re] at im
  rw [Fin.prod_univ_four,Fin.sum_univ_four,Fin.sum_univ_four]
  calc _=t 1*t 2*t 3+t 0*t 2*t 3+t 0*t 1*t 3+t 0*t 1*t 2:=by field_simp [nz] <;>ring
       _=_:=by linarith only [im]

#print axioms rank_one_sheet_scores
#print axioms balanced_cayley_identity
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

