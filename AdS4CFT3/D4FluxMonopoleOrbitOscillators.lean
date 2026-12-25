import AdS4CFT3.D4FluxNonuniformProjectiveOrbit
import AdS4CFT3.D4FluxCoincidentFlavorWeights
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Sym.Card

/-! # Quantizing the unequal-flux flavor zero modes in holomorphic polarization

Adopt the conventional holomorphic oscillator quantization of the
normalized b∈ℂ² collective coordinate: its quantized U(1) moment
map is N = z₀∂₀+z₁∂₁, fixed to the positively oriented integer
symplectic scale. We prove what its kernel actually is, and derive
the Cartan weights and dimension. This is a collective-coordinate
calculation; no equality of the full quantum Hilbert spaces is used. -/
noncomputable section
namespace AdS4CFT3.D4FluxMonopoleOrbitOscillators
open MvPolynomial Complex
open D4FluxCoincidentFlavorWeights (w eigenweights)
open D4FluxRankTwoGroundCharacter (chi ground denominator numerator)
abbrev P:=MvPolynomial (Fin 2) ℂ
abbrev Ex:=Fin 2→₀ℕ
def numberAt (i:Fin 2) (ψ:P):P:=X i*pderiv i ψ
def number (ψ:P):P:=numberAt 0 ψ+numberAt 1 ψ
def cartan (ψ:P):P:=numberAt 0 ψ-numberAt 1 ψ
def occupation (a b:ℕ):Ex:=Finsupp.equivFunOnFinite.symm ![a,b]
def ket (a b:ℕ):P:=monomial (occupation a b) 1
theorem counts (i:Fin 2) (e:Ex) (c:ℂ):numberAt i (monomial e c)=e i • monomial e c:=
  X_mul_pderiv_monomial
theorem coefficient (i:Fin 2) (ψ:P) (e:Ex):(numberAt i ψ).coeff e=(e i:ℂ)*ψ.coeff e := by
  classical
  induction ψ using MvPolynomial.induction_on' with
  | add P Q h g => simp [numberAt,map_add,mul_add] at *;rw [h,g]
  | monomial t c =>
    rw [counts,MvPolynomial.coeff_smul,nsmul_eq_mul];by_cases h:t=e
    · subst t;simp [nsmul_eq_mul]
    · simp [coeff_monomial,h,Ne.symm h]
theorem gauss (p:ℕ) (ψ:P):number ψ=p • ψ ↔ ψ.IsHomogeneous p := by
  constructor
  · intro h e nonzero
    have eq:=congrArg (fun Q:P=>Q.coeff e) h
    change (number ψ).coeff e=(p • ψ).coeff e at eq
    rw [number,MvPolynomial.coeff_add,coefficient,coefficient,MvPolynomial.coeff_smul,nsmul_eq_mul,←add_mul] at eq
    have m:e 0+e 1=p:=by exact_mod_cast (mul_right_cancel₀ nonzero eq)
    change Finsupp.weight (fun _:Fin 2=>1) e=p;rw [←Finsupp.degree_eq_weight_one,Finsupp.degree_eq_sum,Fin.sum_univ_two,m]
  · intro h;simpa [number,numberAt,Fin.sum_univ_two] using h.sum_X_mul_pderiv
theorem energy (a b:ℕ):number (ket a b)=(a+b) • ket a b := by
  unfold number ket;rw [counts,counts,add_smul];rfl
theorem weight (a b:ℕ):cartan (ket a b)=((a:ℂ)-(b:ℂ)) • ket a b := by
  unfold cartan ket;rw [counts,counts,sub_smul];simp only [Nat.cast_smul_eq_nsmul];rfl
def stateSpace (p:ℕ):Submodule ℂ P:=homogeneousSubmodule (Fin 2) ℂ p
theorem physical (p:ℕ) (ψ:P):ψ∈stateSpace p ↔ number ψ=p • ψ:=(gauss p ψ).symm
theorem dimension (p:ℕ):Module.finrank ℂ (stateSpace p)=p+1:=by
  rw [stateSpace,homogeneousSubmodule_eq_finsupp_supported]
  let S:Set Ex:={e|e.degree=p}
  let e:Sym (Fin 2) p≃S:=Sym.equivNatSum (Fin 2) p
  letI:Fintype S:=Fintype.ofEquiv _ e
  change Module.finrank ℂ (AddMonoidAlgebra.supported ℂ ℂ S)=_
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R:=ℂ) (S:=ℂ) S).finrank_eq]
  rw [Module.finrank_finsupp_self,←Fintype.card_congr e,Sym.card_sym_eq_choose,Fintype.card_fin,
    show 2+p-1=p+1 by omega,Nat.choose_succ_self_right]
theorem eval_ket (u v:ℕ) (z:Fin 2→ℂ):eval z (ket u v)=z 0^u*z 1^v := by
  simp [ket,eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two,occupation]
def rotate (r:ℂ) (z:Fin 2→ℂ):Fin 2→ℂ:=![r*z 0,r⁻¹*z 1]
theorem eigen (p:ℕ) (i:Fin (p+1)) {r:ℂ} (nz:r≠0) (z:Fin 2→ℂ):
    eval (rotate r z) (ket i.val (p-i.val))=w p i.val r*eval z (ket i.val (p-i.val)) := by
  have e:r^i.val*r⁻¹^(p-i.val)=w p i.val r := by
    rw [w,inv_pow,←zpow_natCast,←zpow_natCast,←_root_.zpow_neg,←zpow_add₀ nz];congr 1;omega
  simp [eval_ket,rotate,mul_pow,←e];ring
theorem unique_monomial {p:ℕ} (e:Ex) (d:e.degree=p):
    ∃!i:Fin (p+1),e=occupation i.val (p-i.val) := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at d
  refine ⟨⟨e 0,by omega⟩,?_,?_⟩
  · ext j;fin_cases j <;>simp [occupation] <;>omega
  · intro i E;apply Fin.ext;have q:=DFunLike.congr_fun E 0;simpa [occupation] using q.symm
/-- The classical profile scale selects exactly the SU(2) representation
    that survives independent localization when the low left flux vanishes. -/
theorem index_match {k d h:ℕ} (K:0<k) (D:0<d) {r:ℂ} (nz:r≠0):
    (∑i∈Finset.range (k*h+1),w (k*h) i r)=denominator k 0 d h r-numerator k 0 d h r := by
  rw [←eigenweights _ nz,ground K D nz];simp [D4FluxRankTwoGroundCharacter.zero]
end AdS4CFT3.D4FluxMonopoleOrbitOscillators
#print axioms AdS4CFT3.D4FluxMonopoleOrbitOscillators.gauss
#print axioms AdS4CFT3.D4FluxMonopoleOrbitOscillators.index_match
