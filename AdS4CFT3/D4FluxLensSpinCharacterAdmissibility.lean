import AdS4CFT3.D4FluxHopfFiniteCharacterAverage
import AdS4CFT3.D4FluxHopfSpinVectorGeometricLift

/-! # Genuine spin-lens signs versus general character twists

The canonical inverse spin lift is a true circle action (its
Fock weights are integers for the simultaneous four-plane rotor).
On a cyclic quotient a different genuine spin lift differs only
by a central sign. Therefore among integer character residues
0≤m<k the lift is untwisted m=0, or if and only if k is even
the second spin lift m=k/2. All other m describe extra flat
line twisting, not additional spin structures. -/
noncomputable section
namespace AdS4CFT3.D4FluxLensSpinCharacterAdmissibility
open D4FluxActualHopfChargeEvaluation (phase phase_add phase_zero)
open D4FluxHopfLensCharacterOrbit (angle deck_phase_iff)
open D4FluxHopfFiniteCharacterAverage (phase_root)

def spinSign (k:ℕ) (m:ℤ):Prop:=(phase m (angle k))^2=1
theorem spin_sign_iff {k:ℕ} (hk:0<k) (m:ℤ):spinSign k m↔(k:ℤ)∣2*m:=by
  unfold spinSign
  rw [pow_two,←phase_add,show m+m=2*m by ring,show (1:ℂ)=phase 0 (angle k) from (phase_zero _).symm]
  simpa using deck_phase_iff hk (2*m) 0
theorem normalized_spin_characters {k:ℕ} (hk:0<k) {m:ℤ} (h0:0≤m) (hlt:m<(k:ℤ)):
    spinSign k m↔m=0∨2*m=(k:ℤ):=by
  rw [spin_sign_iff hk]
  constructor
  · rintro ⟨j,h⟩
    have kp:0<(k:ℤ):=by exact_mod_cast hk
    have hj0:0≤j:=by
      by_contra! hj
      have Z:=mul_neg_of_pos_of_neg kp hj
      linarith
    have hj2:j<2:=by
      by_contra! hj
      have Z:=mul_nonneg kp.le (show 0≤j-2 by omega)
      nlinarith
    have E:j=0∨j=1:=by omega
    rcases E with rfl|rfl
    · simp at h;exact Or.inl h
    · simp at h;exact Or.inr h
  · rintro (rfl|h)
    · simp
    · exact ⟨1,by simpa using h⟩
theorem alternative_requires_even {k:ℕ} {m:ℤ} (h:2*m=(k:ℤ)):Even k:=by
  have hm:0≤m:=by omega
  refine ⟨m.toNat,?_⟩
  have E:(m.toNat:ℤ)=m:=Int.toNat_of_nonneg hm
  omega
theorem canonical_phase (k:ℕ):phase 0 (angle k)=1:=phase_zero _
theorem alternative_phase {k:ℕ} (hk:0<k) {m:ℤ} (h:2*m=(k:ℤ)):
    phase m (angle k)= -1:=by
  have E:phase m (angle k)^2=1:=(spin_sign_iff hk m).mpr ⟨1,by simpa using h⟩
  have Z:phase m (angle k)≠1:=by
    intro H
    have HH:phase m (angle k)=phase 0 (angle k):=H.trans (phase_zero _).symm
    have D:(k:ℤ)∣m:=by simpa using (deck_phase_iff hk m 0).mp HH
    obtain ⟨j,hj⟩:=D
    have kp:0<(k:ℤ):=by exact_mod_cast hk
    have x:2*j=1:=by
      apply (mul_left_cancel₀ kp.ne' : (k:ℤ)*(2*j)=(k:ℤ)*1→_)
      rw [←h]
      nlinarith [hj]
    omega
  have Q:(phase m (angle k)-1)*(phase m (angle k)+1)=0:=by
    calc _=phase m (angle k)^2-1:=by ring
         _=0:=by rw [E,sub_self]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp Q).resolve_left (sub_ne_zero.mpr Z))
end D4FluxLensSpinCharacterAdmissibility
#print axioms AdS4CFT3.D4FluxLensSpinCharacterAdmissibility.normalized_spin_characters
#print axioms AdS4CFT3.D4FluxLensSpinCharacterAdmissibility.alternative_phase
