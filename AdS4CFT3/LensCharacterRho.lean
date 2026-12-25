import AdS4CFT3.LensCharacters
import AdS4CFT3.LensSpinSections
import AdS4CFT3.LensParityPhase
/-! Relative eta (rho) invariant of a complex Dirac fermion for *all*
unitary flat holonomies on the ABJM lens, in the canonical spin lift.
The full eta distinguishes exactly the unordered holonomy pair
{χ,χ⁻¹}. This separation is asserted for eta itself, not for the
counterterm-dependent phase or its value modulo 2. -/
noncomputable section
namespace AdS4CFT3.LensCharacterRho
open Gravity LensWinding LensCharacters LensFlatLine LensEtaImages LensEtaClosed LensParityPhase
def twist {k:ℕ} [NeZero k] (s:ZMod k):ℤ:=(-s).val
theorem correct_holonomy {k:ℕ} [NeZero k] (s:ZMod k) (p:PiOne k) (f:line k (twist s) (point k)):
    carry (twist s) p.asHom f=(character k s p:ℂ) • f:=by
  rw [geometric];simp [twist]
def q {k:ℕ} (s:ZMod k):ℤ:=(s.val:ℤ)*((k:ℤ)-s.val)
def rho {k:ℕ} (s:ZMod k):ℚ:=(q s:ℚ)*((q s:ℚ)+2)/(12*(k:ℚ))
theorem q_pos {k:ℕ} [NeZero k] (s:ZMod k):0≤q s:=by
  apply mul_nonneg (by positivity);have:=s.val_lt;omega
theorem q_inv {k:ℕ} [NeZero k] (s:ZMod k):q (-s)=q s:=by
  by_cases h:s=0
  · simp [h]
  · simp only [q,ZMod.neg_val,if_neg h,Nat.cast_sub s.val_lt.le];ring
theorem q_fiber {k:ℕ} [NeZero k] (s r:ZMod k):q s=q r ↔ s=r ∨ s= -r:=by
  constructor
  · intro H
    have h:((s.val:ℤ)-r.val)*((k:ℤ)-s.val-r.val)=0:=by unfold q at H;linear_combination H
    rcases mul_eq_zero.mp h with A|B
    · left;apply ZMod.val_injective k;omega
    · right;apply ZMod.val_injective k;rw [ZMod.neg_val]
      split_ifs with z
      · subst r;have hs:=s.val_lt;simp only [ZMod.val_zero,Nat.cast_zero,sub_zero] at B;omega
      · omega
  · rintro (rfl|rfl);exact rfl;exact q_inv _
theorem rho_inv {k:ℕ} [NeZero k] (s:ZMod k):rho (-s)=rho s:=by simp only [rho,q_inv]
theorem separates {k:ℕ} [NeZero k] (s r:ZMod k):rho s=rho r ↔ s=r ∨ s= -r:=by
  rw [←q_fiber];constructor
  · intro h
    have hk:(k:ℚ)≠0:=by exact_mod_cast NeZero.ne k
    unfold rho at h
    have e:((q s:ℚ)-q r)*((q s:ℚ)+q r+2)=0:=by field_simp [hk] at h;linear_combination h
    have hn:0<(q s:ℚ)+(q r:ℚ)+2:=by have A:=q_pos s;have B:=q_pos r;exact_mod_cast (show (0:ℤ)<q s+q r+2 by omega)
    have z:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hn.ne');exact_mod_cast z
  · intro h;simp only [rho,h]

theorem relative_eta {k:ℕ} [NeZero k] (s:ZMod k) (R:ℝ):
    eta k (twist s) R 0-eta k 0 R 0=(rho s:ℂ):=by
  rw [canonical,closed,twist,rep_small k _ (-s).val_lt]
  rw [←rho_inv s];unfold rho q LensEtaQuartic.quart
  push_cast;ring
theorem character_spectral_fiber {k:ℕ} [NeZero k] (s r:ZMod k) (R:ℝ):
    eta k (twist s) R 0=eta k (twist r) R 0 ↔ s=r ∨ s= -r:=by
  rw [←separates,← Rat.cast_inj (α:=ℂ),← relative_eta s R,←relative_eta r R,sub_left_inj]
theorem relative_phase {k:ℕ} [NeZero k] (s:ZMod k) (R:ℝ):
    phase k (twist s) R/phase k 0 R=Complex.exp (-Complex.I*(Real.pi:ℂ)*(rho s:ℂ)/2):=by
  unfold phase;rw [←Complex.exp_sub];congr 1
  linear_combination (-Complex.I*(Real.pi:ℂ)/2)*relative_eta s R
theorem all_unitary {k:ℕ} [NeZero k] (χ:PiOne k→*Circle) (R:ℝ):
    ∃!s:ZMod k, character k s=χ ∧ eta k (twist s) R 0-eta k 0 R 0=(rho s:ℂ):=by
  obtain ⟨s,hs⟩:=onto k χ;exact ⟨s,⟨hs,relative_eta s R⟩,fun r hr=>(injective k) (hr.1.trans hs.symm)⟩
end AdS4CFT3.LensCharacterRho
#print axioms AdS4CFT3.LensCharacterRho.all_unitary
#print axioms AdS4CFT3.LensCharacterRho.character_spectral_fiber
#print axioms AdS4CFT3.LensCharacterRho.relative_phase
