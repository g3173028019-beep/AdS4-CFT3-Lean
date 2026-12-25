import AdS4CFT3.M2HiggsRankTwoQuadrics
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
/-! # Every relation of the two-brane relative cone
Use a scalar polynomial in the mixed quadratic over a base polynomial
ring in the two pure quadratics. Division by the actual monic relation
leaves two coefficients. A sign change of one *cover* coordinate (not
the physical simultaneous exchange) tests the two terms independently. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsRankTwo
open AdS4CFT3.M2HiggsMixedTrace
abbrev Source:=Polynomial Cover

def mid:Cover:=MvPolynomial.X false*MvPolynomial.X true
def reflectX:Cover→ₐ[ℂ]Cover:=MvPolynomial.aeval (fun s:Bool=>if s then MvPolynomial.X true else -(MvPolynomial.X false))
theorem fixed_pure (P:Cover):reflectX (MvPolynomial.expand 2 P)=MvPolynomial.expand 2 P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [MvPolynomial.expand_C,show reflectX (MvPolynomial.C c)=MvPolynomial.C c from reflectX.commutes _]
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P s p=>
    rw [map_mul,map_mul,p,MvPolynomial.expand_X,map_pow]
    cases s <;>simp [reflectX]
theorem odd_mixed:reflectX mid= -mid:=by simp [mid,reflectX]
theorem mid_nonzero:mid≠0:=mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

theorem separating_parity (a b:Cover):
    MvPolynomial.expand 2 a+MvPolynomial.expand 2 b*mid=0 ↔ a=0 ∧ b=0:=by
  constructor
  · intro eq
    have flip:=congrArg reflectX eq
    rw [map_add,map_mul,map_zero,fixed_pure,fixed_pure,odd_mixed] at flip
    have doubled:(2:Cover)*(MvPolynomial.expand 2 b*mid)=0:=by linear_combination eq-flip
    have b0:MvPolynomial.expand 2 b=0:=
      (mul_eq_zero.mp ((mul_eq_zero.mp doubled).resolve_left (by norm_num))).resolve_right mid_nonzero
    rw [b0,zero_mul,add_zero] at eq
    have inj:=MvPolynomial.expand_injective (σ:=Bool) (R:=ℂ) (n:=2) (by decide)
    exact ⟨inj (eq.trans (map_zero _).symm),inj (b0.trans (map_zero _).symm)⟩
  · rintro ⟨rfl,rfl⟩;simp

def coverValue:Source→+*Cover:=Polynomial.eval₂RingHom (MvPolynomial.expand 2).toRingHom mid
theorem test_C (v:Cover):coverValue (Polynomial.C v)=MvPolynomial.expand 2 v:=by simp [coverValue]
theorem test_X:coverValue Polynomial.X=mid:=by simp [coverValue]

def equation:Source:=Polynomial.X^2-Polynomial.C (MvPolynomial.X false*MvPolynomial.X true)
theorem defining_relation_zero:coverValue equation=0:=by
  rw [equation,map_sub,map_pow,test_X,test_C,map_mul,MvPolynomial.expand_X,MvPolynomial.expand_X]
  unfold mid;ring
theorem genuine_degree:equation.natDegree=2:=Polynomial.natDegree_X_pow_sub_C _
theorem equation_monic:equation.Monic:=Polynomial.monic_X_pow_sub_C _ (by decide)

theorem nonconstant_relation:equation≠1:=by
  intro e;have t:=genuine_degree;rw [e,Polynomial.natDegree_one] at t;omega

theorem same_remainder (P:Source):
    coverValue (P %ₘ equation)=coverValue P:=by
  have eq:=congrArg coverValue (Polynomial.modByMonic_add_div P equation)
  simpa only [map_add,map_mul,defining_relation_zero,zero_mul,add_zero] using eq

theorem sole_cover_relation (P:Source):coverValue P=0 ↔ equation∣P:=by
  constructor
  · intro zero
    let r:=P %ₘ equation
    have small:=Polynomial.natDegree_modByMonic_lt P equation_monic nonconstant_relation
    rw [genuine_degree] at small
    have lin:r=Polynomial.C (r.coeff 1)*Polynomial.X+Polynomial.C (r.coeff 0):=
      Polynomial.eq_X_add_C_of_natDegree_le_one (by change (P %ₘ equation).natDegree≤1;omega)
    have z:coverValue r=0:=(same_remainder P).trans zero
    rw [lin,map_add,map_mul,test_X,test_C,test_C,add_comm] at z
    obtain ⟨z0,z1⟩:=(separating_parity _ _).mp z
    apply (Polynomial.modByMonic_eq_zero_iff_dvd equation_monic).mp
    change r=0
    calc r=Polynomial.C (r.coeff 1)*Polynomial.X+Polynomial.C (r.coeff 0):=lin
         _=0:=by rw [z0,z1,map_zero,zero_mul,add_zero]
  · rintro ⟨q,rfl⟩;rw [map_mul,defining_relation_zero,zero_mul]

def coneValue:Source→ₐ[ℂ]Functions 2 where
  toRingHom:=pullback.toRingHom.comp coverValue
  commutes' c:=by
    change pullback (coverValue (Polynomial.C (MvPolynomial.C c)))=MvPolynomial.C c
    rw [test_C,MvPolynomial.expand_C];exact pullback.commutes _

theorem genuine_physical_relation (P:Source):coneValue P=0 ↔ equation∣P:=by
  change pullback (coverValue P)=0 ↔ _
  rw [←map_zero pullback,pullback_injective.eq_iff,sole_cover_relation]

theorem physical_relation_ideal:
    RingHom.ker coneValue.toRingHom=Ideal.span ({equation}:Set Source):=by
  ext p;exact (genuine_physical_relation p).trans Ideal.mem_span_singleton.symm 

#print axioms separating_parity
#print axioms sole_cover_relation
#print axioms genuine_physical_relation
end AdS4CFT3.M2HiggsRankTwo

