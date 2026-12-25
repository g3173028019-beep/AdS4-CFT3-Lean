import AdS4CFT3.D4FluxAxialCosineJets
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Universal normalized axial alternant as an exact polynomial quotient

Keep the rational-polynomial identities independent of the large physical
field table. The four shifted exponents are substituted by the labeled
interface. This layer establishes uniqueness only; the vanishing-jet
argument establishes existence for the actual dominant weights. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpinEightAxialWeyl
open Polynomial (C X)
def minor (v:Fin 4→ℤ):Fin 4→ℚ:=![
  vandermonde (v 1) (v 2) (v 3),-vandermonde (v 0) (v 2) (v 3),
  vandermonde (v 0) (v 1) (v 3),-vandermonde (v 0) (v 1) (v 2)]
def numeratorK (e:Fin 4→ℤ):P:=
  ∑i:Fin 4,C (minor e i/768)*(X^(e 0+e i).toNat+X^(e 0-e i).toNat)
def denominator:P:=(1-X^2)^6
theorem nonzero:denominator≠0:=by
  apply pow_ne_zero
  intro e
  have g:=congrArg (Polynomial.eval (0:ℚ)) e
  simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_zero,zero_pow (by decide : 2≠0),sub_zero] at g
  exact one_ne_zero g
def IsCharacterK (v:Fin 4→ℤ) (W:P):Prop:=W*denominator=numeratorK v
def characterK (v:Fin 4→ℤ):P:=numeratorK v/denominator
theorem uniqueK {v:Fin 4→ℤ} {W:P} (H:IsCharacterK v W):W=characterK v:=by
  exact (calc characterK v=numeratorK v/denominator:=rfl
              _=(W*denominator)/denominator:=congrArg (· / denominator) H.symm
              _=W:=mul_div_cancel_right₀ _ nonzero).symm
theorem completeK {v:Fin 4→ℤ} {W:P} (H:IsCharacterK v W):
    IsCharacterK v (characterK v) ∧∀Q:P,IsCharacterK v Q ↔Q=characterK v:=by
  have E:IsCharacterK v (characterK v):=(uniqueK H) ▸ H
  exact ⟨E,fun _=>⟨uniqueK,fun h=>h.symm ▸ E⟩⟩
end AdS4CFT3.D4FluxSpinEightAxialWeyl
#print axioms AdS4CFT3.D4FluxSpinEightAxialWeyl.completeK
