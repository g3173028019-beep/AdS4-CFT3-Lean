import AdS4CFT3.M2DunklFiniteFlatness
import AdS4CFT3.M2DunklFiniteRadialProduct
/-! # Decoupled translating pair and the protected linear Ward identities
The center momentum equals the ordinary simultaneous derivative even
on non-invariant polynomials: the reflected color pairs cancel before
taking the spherical projector. No assumption on c is needed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def totalX (N:ℕ):Endo N:=LinearMap.mulLeft ℂ (powerSum N 1)
def totalD (N:ℕ)(c:ℂ):Endo N:=∑i:Fin N,D c i
def totalQ (N:ℕ):Endo N:=LinearMap.mulLeft ℂ (powerSum N 2)
def totalL (N:ℕ)(c:ℂ):Endo N:=∑i:Fin N,(D c i)^2

theorem total_translation (c:ℂ)(P:Wave N) :
    totalD N c P=∑i:Fin N,pderiv i P:=by
  let S:=∑i:Fin N,∑j:Fin N,delta i j P
  have reverse:S= -S:=by
    calc
      S=∑j:Fin N,∑i:Fin N,delta i j P:=Finset.sum_comm
      _= -S:=by
        unfold S;rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl;intro j _;rw [←Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _=>delta_neg_on_reverse j i P
  have twice:(2:Wave N)*S=0:=by linear_combination reverse
  have zero:S=0:=(mul_eq_zero.mp twice).resolve_left (by norm_num)
  simp only [totalD,LinearMap.sum_apply,action_at,Finset.sum_sub_distrib,←Finset.mul_sum]
  change _-C c*S=_;rw [zero,mul_zero,sub_zero]

theorem bracket_sum_left {A ι:Type*}[Ring A](s:Finset ι)(f:ι→A)(x:A):
    bracket (∑i∈s,f i) x=∑i∈s,bracket (f i) x:=by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem commuting_x (i j:Fin N):bracket (coordinate i) (coordinate j)=0:=by
  apply LinearMap.ext;intro P;change X i*(X j*P)-X j*(X i*P)=0;ring

theorem linear_position_contact (c:ℂ)(i:Fin N):bracket (D c i) (totalX N)=1:=by
  apply LinearMap.ext;intro P;change D c i (powerSum N 1*P)-powerSum N 1*D c i P=P
  rw [invariant_multiplier _ _ _ _ (powers_are_invariant _)]
  have g:pderiv i (powerSum N 1)=1:=by simpa using power_gradient 0 i
  rw [g,one_mul,add_sub_cancel_right]

theorem linear_momentum_contact (c:ℂ)(i:Fin N):bracket (totalD N c) (coordinate i)=1:=by
  apply LinearMap.ext;intro P;change totalD N c (X i*P)-X i*totalD N c P=P
  rw [total_translation,total_translation]
  have grad(j:Fin N):pderiv j (X i)=(if j=i then 1 else (0:Wave N)):=by
    by_cases e:j=i
    · subst j;simp
    · rw [pderiv_X_of_ne (Ne.symm e),if_neg e]
  simp only [pderiv_mul,grad,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,one_mul,add_sub_cancel_right]

theorem total_momenta_commute (c:ℂ)(i:Fin N):bracket (totalD N c) (D c i)=0:=by
  simp only [totalD,bracket_sum_left,all_dunkl_commute,Finset.sum_const_zero]

theorem total_positions_commute (i:Fin N):bracket (totalX N) (coordinate i)=0:=by
  apply LinearMap.ext;intro P;change powerSum N 1*(X i*P)-X i*(powerSum N 1*P)=0;ring

theorem com_planck_weight (c:ℂ):bracket (totalD N c) (totalX N)=(N:Endo N):=by
  simp only [totalD,bracket_sum_left,linear_position_contact,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem quadratic_position_contact (c:ℂ)(i:Fin N):bracket (D c i) (totalQ N)=2*coordinate i:=by
  apply LinearMap.ext;intro P;change D c i (powerSum N 2*P)-powerSum N 2*D c i P=(2*coordinate i) P
  rw [invariant_multiplier _ _ _ _ (powers_are_invariant _)]
  have grad:pderiv i (powerSum N 2)=2*X i:=by rw [power_gradient 1 i,C_eq_natCast,pow_one];norm_num
  rw [grad,add_sub_cancel_right,show (2:Endo N)=1+1 by norm_num,add_mul,LinearMap.add_apply]
  change 2*X i*P=X i*P+X i*P;ring

theorem radial_on_all (c:ℂ)(P:Wave N):totalL N c P=radialLaplacian c P:=by
  simp only [totalL,LinearMap.sum_apply,pow_two,Module.End.mul_apply,radialLaplacian]

#print axioms total_translation
#print axioms com_planck_weight
#print axioms quadratic_position_contact
end AdS4CFT3.M2DunklFinite
