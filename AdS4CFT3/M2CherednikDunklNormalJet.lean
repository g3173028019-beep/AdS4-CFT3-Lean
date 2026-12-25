import AdS4CFT3.M2DunklFiniteRadialProduct
import AdS4CFT3.M2CherednikOrbitSeparation
/-! # Normal jets of genuine Dunkl words on a symmetric divisor
At S=0 a word of length d acting on S^d F measures precisely the
product of d first derivatives of S. No division by S or by an
eigenvalue gap occurs, and F need not be Weyl invariant. The extra
factor of S in the error is an actual polynomial divisibility result.
This separates labeled words, before spherical projection. -/
noncomputable section
namespace AdS4CFT3.M2CherednikPBW
open MvPolynomial
open M2DunklFinite (D invariant_multiplier)
variable {N:ℕ}
abbrev Op (N:ℕ):=Module.End ℂ (State N)

def momenta (c:ℂ):List (Fin N)→Op N
  | []=>1
  | i::l=>D c i*momenta c l

def gradientProduct (S:State N):List (Fin N)→State N
  | []=>1
  | i::l=>pderiv i S*gradientProduct S l

def jetWeight (k:ℕ):ℕ→ℕ
  | 0=>1
  | n+1=>(k+1)*jetWeight (k+1) n

theorem jetWeight_factorial (k m:ℕ):jetWeight k m*k.factorial=(k+m).factorial:=by
  induction m generalizing k with
  | zero=>simp [jetWeight]
  | succ m ih=>
    calc
      _=jetWeight (k+1) m*(k+1).factorial:=by rw [jetWeight,Nat.factorial_succ];ring
      _=(k+1+m).factorial:=ih (k+1)
      _=_:=by rw [show k+1+m=k+(m+1) by omega]

theorem jetWeight_zero (m:ℕ):jetWeight 0 m=m.factorial:=by simpa using jetWeight_factorial 0 m

theorem invariant_power_derivative (c:ℂ)(i:Fin N)(S F:State N)(s:S.IsSymmetric)(k:ℕ):
    D c i (S^(k+1)*F)=S^k*(C ((k+1:ℕ):ℂ)*pderiv i S*F+S*D c i F):=by
  have fixed:(S^(k+1)).IsSymmetric:=fun g=>by rw [map_pow,s g]
  rw [invariant_multiplier c i _ F fixed,pderiv_pow,Nat.add_sub_cancel,C_eq_natCast,pow_succ];ring

theorem normal_jet_divisibility (c:ℂ)(S F:State N)(s:S.IsSymmetric)(l:List (Fin N))(k:ℕ):
    ∃E:State N,momenta c l (S^(l.length+k)*F)=
      S^k*(C (jetWeight k l.length:ℂ)*gradientProduct S l*F+S*E):=by
  induction l generalizing k with
  | nil=>exact ⟨0,by simp [momenta,gradientProduct,jetWeight]⟩
  | cons i l ih=>
    obtain ⟨R,r⟩:=ih (k+1)
    let B:State N:=C (jetWeight (k+1) l.length:ℂ)*gradientProduct S l*F+S*R
    refine ⟨C ((k+1:ℕ):ℂ)*pderiv i S*R+D c i B,?_⟩
    rw [momenta,Module.End.mul_apply,List.length_cons,show l.length+1+k=l.length+(k+1) by omega,r,
      invariant_power_derivative c i S _ s k]
    change S^k*(C ((k+1:ℕ):ℂ)*pderiv i S*B+S*D c i B)=_
    simp only [B,gradientProduct,jetWeight,Nat.cast_mul,map_mul];ring

theorem lower_jet_vanishes (c:ℂ)(S F:State N)(s:S.IsSymmetric)(l:List (Fin N))(d:ℕ)
    (small:l.length<d)(x:Position N)(zeroS:MvPolynomial.eval x S=0):
    MvPolynomial.eval x (momenta c l (S^d*F))=0:=by
  obtain ⟨E,e⟩:=normal_jet_divisibility c S F s l (d-l.length)
  rw [show l.length+(d-l.length)=d by omega] at e
  rw [e,map_mul,map_pow,zeroS,zero_pow (by omega : d-l.length≠0),zero_mul]

theorem top_jet_evaluation (c:ℂ)(S F:State N)(s:S.IsSymmetric)(l:List (Fin N))
    (x:Position N)(zeroS:MvPolynomial.eval x S=0):
    MvPolynomial.eval x (momenta c l (S^l.length*F))=
      (l.length.factorial:ℂ)*MvPolynomial.eval x (gradientProduct S l)*MvPolynomial.eval x F:=by
  obtain ⟨R,r⟩:=normal_jet_divisibility c S F s l 0
  simp only [Nat.add_zero,pow_zero,one_mul,jetWeight_zero] at r
  rw [r,map_add,map_mul,map_mul,map_mul,MvPolynomial.eval_C,zeroS,zero_mul,add_zero]

theorem gradient_product_at (S:State N)(l:List (Fin N))(x y:Position N)
    (g:∀i,MvPolynomial.eval x (pderiv i S)=y i):
    MvPolynomial.eval x (gradientProduct S l)=(l.map y).prod:=by
  induction l with
  | nil=>simp [gradientProduct]
  | cons i l ih=>rw [gradientProduct,map_mul,g,ih];rfl

#print axioms normal_jet_divisibility
#print axioms top_jet_evaluation
end AdS4CFT3.M2CherednikPBW
