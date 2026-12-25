import AdS4CFT3.ScalarFischerAdjoint
import AdS4CFT3.BiformEuler
/-! The normalized derivative lift gives the orthogonal representative
of each free commuting-scalar class in the actual oscillator Hilbert
core. This identifies its intrinsic quotient norm, not one defined by
pullback of an angular norm. -/
noncomputable section
namespace AdS4CFT3.SingletonScalarResolution
open SingletonKets SingletonScalarSymbol SingletonTensorStates KetTensor HarmonicFischer
open ABJM MvPolynomial ScalarFischerAdjoint
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def mult (w:List Bool):ℕ:=(w.count false).factorial*(w.count true).factorial

theorem mult_word (a b:ℕ):mult (word a b)=a.factorial*b.factorial:=by simp [mult,word,List.count_replicate]
theorem mult_cons (t:Bool) (w:List Bool):
    mult (t::w)=(if t then (t::w).count true else (t::w).count false)*mult w:=by
  cases t <;> simp [mult,List.count_cons,Nat.factorial_succ] <;> ring

theorem raw_add (w:List Bool) (p q:MixedPolynomial):raw w (p+q)=raw w p+raw w q:=by
  induction w generalizing p q with
  | nil=>simp [raw,add_smul]
  | cons t w ih=>simp only [raw,map_add,ih,pure_add_r,Finset.sum_add_distrib]

theorem raw_smul (w:List Bool) (c:ℂ) (p:MixedPolynomial):raw w (c • p)=c • raw w p:=by
  induction w generalizing p with
  | nil=>simp [raw,smul_smul]
  | cons t w ih=>simp only [raw,Derivation.map_smul,ih,pure_smul_r,Finset.smul_sum]

def rawMap (w:List Bool):MixedPolynomial→ₗ[ℂ]Ket (Labels w) where
  toFun:=raw w
  map_add':=raw_add w
  map_smul':=raw_smul w

theorem raw_symbol (w:List Bool) (p:MixedPolynomial) (h:p∈biSpace (w.count false) (w.count true)):
    symbol w (raw w p)=(mult w:ℂ) • p:=by
  induction w generalizing p with
  | nil=>
    have deg:p.IsHomogeneous 0:=biform_homogeneous h
    have e:p=C (p.coeff 0):=totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous MixedIndex).mpr deg)
    rw [raw,map_smul,symbol,fromKet_apply];change p.coeff 0 • (1:MixedPolynomial)=_
    rw [←C_eq_smul_one];simp [mult,e.symm]
  | cons t w ih=>
    have ht (j:Fin 4):pderiv (slot t j) p∈biSpace (w.count false) (w.count true):=by
      apply IsWeightedHomogeneous.pderiv h
      cases t <;> simp [slot,biWeight,List.count_cons,Prod.mk_add_mk]
    change symbol (t::w) (∑ j:Fin 4,pure (scalarKet t 0 0 j) (raw w (pderiv (slot t j) p)))=_
    rw [map_sum]
    have piece (j:Fin 4) : symbol (t::w) (pure (scalarKet t 0 0 j) (raw w (pderiv (slot t j) p)))=
      (mult w:ℂ) • (X (slot t j)*pderiv (slot t j) p):=by
      rw [on_pure,letter_on,if_pos ⟨rfl,rfl,rfl⟩,ih _ (ht j),mul_smul_comm]
    simp_rw [piece];rw [←Finset.smul_sum,BiformEuler.block h,smul_smul,mult_cons,Nat.cast_mul,mul_comm]

def lift (a b:ℕ):MixedPolynomial→ₗ[ℂ]Ket (Labels (word a b)):=((a.factorial:ℂ)*b.factorial)⁻¹ • rawMap (word a b)

theorem section_symbol (a b:ℕ) {p:MixedPolynomial} (h:p∈biSpace a b):
    symbol (word a b) (lift a b p)=p:=by
  have h':p∈biSpace ((word a b).count false) ((word a b).count true):=by simpa [word,List.count_replicate] using h
  change symbol (word a b) (((a.factorial:ℂ)*b.factorial)⁻¹ • raw _ p)=p
  rw [map_smul,raw_symbol _ _ h',mult_word,Nat.cast_mul,smul_smul,inv_mul_cancel₀,one_smul]
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero a) (by exact_mod_cast Nat.factorial_ne_zero b)

theorem orthogonal (a b:ℕ) (q:MixedPolynomial) (v:Ket (Labels (word a b))) (hz:symbol _ v=0):
    pair (lift a b q) v=0:=by
  change pair (((a.factorial:ℂ)*b.factorial)⁻¹ • raw _ q) v=0
  rw [pair_smul_left,adjoint,hz,map_zero,mul_zero]

theorem free_gram (a b:ℕ) {p q:MixedPolynomial} (hp:p∈biSpace a b):
    ((a.factorial:ℂ)*b.factorial)*pair (lift a b q) (lift a b p)=form q p:=by
  change _ * pair (((a.factorial:ℂ)*b.factorial)⁻¹ • raw _ q) (lift a b p)=_
  rw [pair_smul_left,adjoint,section_symbol _ _ hp,map_inv₀,map_mul,map_natCast,map_natCast,←mul_assoc,mul_inv_cancel₀,one_mul]
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero a) (by exact_mod_cast Nat.factorial_ne_zero b)

end AdS4CFT3.SingletonScalarResolution
#print axioms AdS4CFT3.SingletonScalarResolution.free_gram

