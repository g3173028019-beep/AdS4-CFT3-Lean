import AdS4CFT3.TwistedABJMGeneralEscapeCompactness
import AdS4CFT3.TwistedABJMGeneralInversion
/-! # All actual regular Bethe spectra stay in a uniform compact annulus
Away from the general positive-degree resonance locus, both the
large and the small physical holonomies of every nearby balanced
four-flavor vacuum admit common bounds. The lower bound follows by
the exact original inversion plus exchange of the two chiral doublets,
not by assuming reciprocal masses, or dropping zero or repeated roots.
This controls finite-rank compactness only, not large-N rates,
regularity of the limiting internal divisors, or orbit dominance. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Filter Star
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem exchanged_resonance_reduces {Y:Flavors}{τ:ℂ}{k N:ℕ}
    (R:degreeResonance (exchanged Y) τ⁻¹ k N):degreeResonance Y τ k N:=by
  obtain ⟨m,P,B,e,D,E⟩:=R
  refine ⟨m,P,B,e∘exchangeDoublets.symm,by rw [exchanged_exponentDegree,D],?_⟩
  rw [exchanged_exponentValue,inv_pow,inv_pow,←mul_inv] at E
  exact inv_eq_one.mp E

theorem exchanged_fugacity_distance_le(Y Y₀:Flavors):
    ‖exchanged Y-exchanged Y₀‖≤‖Y-Y₀‖:=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  exact norm_le_pi_norm (Y-Y₀) (exchangeDoublets a)

theorem all_regular_original_spectra_in_one_annulus(k:ℕ)(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(BY:balanced Y₀)
    (NR:¬degreeResonance Y₀ τ k (Fintype.card J)):
    ∃ε M:ℝ,0<ε∧0<M∧∀(Y:Flavors)(x y:J→ℂ),balanced Y→‖Y-Y₀‖<ε→
      solutions k τ Y x y→configurationRegular Y x y→
      (∀i,M⁻¹≤‖x i‖∧‖x i‖≤M)∧(∀j,M⁻¹≤‖y j‖∧‖y j‖≤M):=by
  obtain ⟨e₁,M₁,p₁,q₁,H₁⟩:=all_nearby_original_radii_bounded (J:=J) k hk nt ny BY NR
  obtain ⟨e₂,M₂,p₂,q₂,H₂⟩:=all_nearby_original_radii_bounded (J:=J) k hk (inv_ne_zero nt)
    (fun a=>ny (exchangeDoublets a)) (exchanged_balanced BY) (fun R=>NR (exchanged_resonance_reduces R))
  let M:=max M₁ M₂
  have mp:0<M:=q₁.trans_le (le_max_left _ _)
  refine ⟨min e₁ e₂,M,lt_min p₁ p₂,mp,?_⟩
  intro Y x y B close S R
  have close1:=close.trans_le (min_le_left _ _)
  have close2:‖exchanged Y-exchanged Y₀‖<e₂:=
    (exchanged_fugacity_distance_le Y Y₀).trans_lt (close.trans_le (min_le_right _ _))
  have bound1:cartanRadius x y≤M:= (H₁ Y x y close1 S R).trans (le_max_left _ _)
  obtain ⟨sInv,rInv⟩:=exchanged_inverted_solutions B R S
  have bound2:cartanRadius (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)≤M:=
    (H₂ _ _ _ close2 sInv rInv).trans (le_max_right _ _)
  have boundLow(z:ℂ)(n:z≠0)(h:‖z⁻¹‖≤M):M⁻¹≤‖z‖:=by
    rw [norm_inv] at h
    exact (inv_le_inv₀ mp (inv_pos.mpr (norm_pos_iff.mpr n))).mpr h |>.trans_eq (inv_inv _)
  constructor
  · intro i
    exact ⟨boundLow (x i) (R.1 i) ((norm_le_pi_norm
      (wholeSpectrum (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)) (.inl i)).trans bound2),
      (norm_le_pi_norm (wholeSpectrum x y) (.inl i)).trans bound1⟩
  · intro j
    exact ⟨boundLow (y j) (R.2.1 j) ((norm_le_pi_norm
      (wholeSpectrum (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)) (.inr j)).trans bound2),
      (norm_le_pi_norm (wholeSpectrum x y) (.inr j)).trans bound1⟩

#print axioms all_regular_original_spectra_in_one_annulus
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
