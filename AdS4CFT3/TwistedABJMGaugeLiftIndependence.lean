import AdS4CFT3.TwistedABJMPhysicalRamondLifts
/-! # Magnetic twist balance removes the arbitrary Cartan square-root signs
Changing either square-root lift of a nonzero gauge holonomy
multiplies all four Ramond weights of that pair by a common
sign ε with ε²=1. Over the complete spectrum one common factor
multiplies each flavor product. The physical integer twist condition
Σn_a=2(1−g) makes its net exponent exactly even. Thus the actual
all-genus lifted localization term is independent of the
arbitrary Cartan square-root choices, without removing the
physical chemical half-lift convention. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def pairGaugeLiftSign(p p' q q':ℂ):ℂ:=(p'/p)/(q'/q)

theorem pairGaugeLiftSign_square {p p' q q':ℂ}(P:p'^2=p^2)(Q:q'^2=q^2)
    (np:p≠0)(nq:q≠0):
    (pairGaugeLiftSign p p' q q')^2=1:=by
  unfold pairGaugeLiftSign
  rw [div_pow,div_pow,div_pow,P,Q,div_self (pow_ne_zero _ np),div_self (pow_ne_zero _ nq),div_one]

theorem gaugeLiftSign_inverse {p p' q q':ℂ}(P:p'^2=p^2)(Q:q'^2=q^2)
    (np:p≠0)(nq:q≠0):
    (pairGaugeLiftSign p p' q q')⁻¹=pairGaugeLiftSign p p' q q':=by
  have S:=pairGaugeLiftSign_square P Q np nq
  let e:=pairGaugeLiftSign p p' q q'
  have nz:e≠0:=by intro z;change e^2=1 at S;rw [z,zero_pow (by decide)] at S;exact zero_ne_one S
  change e⁻¹=e
  apply mul_left_cancel₀ nz
  rw [mul_inv_cancel₀ nz,←pow_two,S]

theorem physicalHalfRatio_gaugeLiftSign(H:Flavors){p p' q q':ℂ}(P:p'^2=p^2)(Q:q'^2=q^2)
    (np:p≠0)(nq:q≠0)(a:Fin 4):
    physicalHalfRatio H p' q' a=pairGaugeLiftSign p p' q q'*physicalHalfRatio H p q a:=by
  have np':p'≠0:=by intro z;rw [z,zero_pow (by decide)] at P;exact (pow_ne_zero 2 np) P.symm
  have nq':q'≠0:=by intro z;rw [z,zero_pow (by decide)] at Q;exact (pow_ne_zero 2 nq) Q.symm
  unfold physicalHalfRatio
  split_ifs with h
  · unfold pairGaugeLiftSign
    field_simp [np,nq,np',nq'] <;> ring
  · rw [←gaugeLiftSign_inverse P Q np nq]
    unfold pairGaugeLiftSign
    field_simp [np,nq,np',nq'] <;> ring

theorem liftedRamond_gaugeLiftSign(H:Flavors){p p' q q':ℂ}(P:p'^2=p^2)(Q:q'^2=q^2)
    (np:p≠0)(nq:q≠0)(a:Fin 4):
    liftedRamond H p' q' a=pairGaugeLiftSign p p' q q'*liftedRamond H p q a:=by
  unfold liftedRamond
  dsimp only
  rw [physicalHalfRatio_gaugeLiftSign H P Q np nq a,mul_pow,pairGaugeLiftSign_square P Q np nq,one_mul,mul_div_assoc]

def spectrumGaugeLiftSign(p p' q q':Fin N→ℂ):ℂ:=
  ∏i:Fin N,∏j:Fin N,pairGaugeLiftSign (p i) (p' i) (q j) (q' j)

theorem spectrumGaugeLiftSign_square {p p' q q':Fin N→ℂ}
    (P:∀i,p' i^2=p i^2)(Q:∀j,q' j^2=q j^2)(np:∀i,p i≠0)(nq:∀j,q j≠0):
    (spectrumGaugeLiftSign p p' q q')^2=1:=by
  unfold spectrumGaugeLiftSign
  rw [←Finset.prod_pow]
  simp_rw [←Finset.prod_pow,pairGaugeLiftSign_square (P _) (Q _) (np _) (nq _)]
  simp

theorem matterProducts_gaugeLiftSign(H:Flavors){p p' q q':Fin N→ℂ}
    (P:∀i,p' i^2=p i^2)(Q:∀j,q' j^2=q j^2)(np:∀i,p i≠0)(nq:∀j,q j≠0)(a:Fin 4):
    liftedMatterProducts H p' q' a=spectrumGaugeLiftSign p p' q q'*liftedMatterProducts H p q a:=by
  unfold liftedMatterProducts spectrumGaugeLiftSign
  simp_rw [liftedRamond_gaugeLiftSign H (P _) (Q _) (np _) (nq _) a,prod_mul_distrib]

theorem balanced_magnetic_total_exponent(g:ℕ)(n:Fin 4→ℤ)
    (B:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ∑a:Fin 4,(1-(g:ℤ)-n a)=2*(1-(g:ℤ)):=by
  rw [sum_sub_distrib,B,sum_const,card_univ,Fintype.card_fin]
  norm_num
  ring

theorem square_one_even_integer_power {s:ℂ}(H:s^2=1)(d:ℤ):s^((2:ℤ)*d)=1:=by
  rw [zpow_mul,show s^(2:ℤ)=1 by simpa using H,one_zpow]

theorem actual_all_genus_independent_gauge_lifts (g:ℕ)(n:Fin 4→ℤ)
    (B:∑a:Fin 4,n a=2*(1-(g:ℤ)))(k:ℕ)(τ:ℂ)(Y H:Flavors)(z:CoeffPoint N)
    (p p' q q':Fin N→ℂ)(P:∀i,p' i^2=p i^2)(Q:∀j,q' j^2=q j^2)(np:∀i,p i≠0)(nq:∀j,q j≠0):
    actualAllGenusLiftedTerm g n k τ Y H z p' q'=actualAllGenusLiftedTerm g n k τ Y H z p q:=by
  unfold actualAllGenusLiftedTerm
  simp_rw [matterProducts_gaugeLiftSign H P Q np nq,mul_zpow]
  let e:=spectrumGaugeLiftSign p p' q q'
  have sq:e^2=1:=spectrumGaugeLiftSign_square P Q np nq
  have nz:e≠0:=by intro E;rw [E,zero_pow (by decide)] at sq;exact zero_ne_one sq
  have F(s:Finset (Fin 4)):(∏a∈s,e^(1-(g:ℤ)-n a))=e^(∑a∈s,(1-(g:ℤ)-n a)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s h ih=>rw [prod_insert h,ih,sum_insert h,zpow_add₀ nz]
  rw [prod_mul_distrib,show (∏a:Fin 4,e^(1-(g:ℤ)-n a))=e^(∑a:Fin 4,(1-(g:ℤ)-n a)) from F univ,
    balanced_magnetic_total_exponent g n B,square_one_even_integer_power sq,one_mul]

#print axioms actual_all_genus_independent_gauge_lifts
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
