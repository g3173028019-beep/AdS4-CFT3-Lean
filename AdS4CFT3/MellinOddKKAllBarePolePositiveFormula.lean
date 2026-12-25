import AdS4CFT3.MellinOddKKAllBarePoleCoefficients
/-!
# Uniform bare-pole normalization and strict interior positivity

The ordinary Pochhammer duplication cancels the original
a₀-ladder, and Pochhammer concatenation cancels the remaining
rising block. Every true physical bare pole at 0≤k≤q is
strictly positive for p>1. These are the original source poles,
not the descendant-subtracted tree primaries.
-/
namespace AdS4CFT3.MellinOddKKAllBarePolePositiveFormula
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ residue₀)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKAllBarePoleCoefficients (bare coeff normalized)
open MellinOddKKSpinFactoredSource (ratio)
open MellinOddKKRelativeWeightShiftProducts (radialProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA)
noncomputable section

def short (p:ℚ) (q k:ℕ):ℚ:=
    B₀ p*(q.choose k:ℚ)*poch (1/2) (q-k)^2*poch (B₀ p) k/
      (4^q*q.factorial*poch (B₀ p) (q-k))

theorem exact {p:ℚ} (hp:1<p) (q k:ℕ) (K:k≤q):residue₀ p q k=short p q k:=by
  let B:=B₀ p
  have hB:0<B:=by unfold B B₀;linarith
  have hA:0<a₀ p:=by unfold a₀;linarith
  have E:B+1/2=a₀ p:=by unfold B B₀ a₀;ring
  have P:poch B q=poch B (q-k)*poch (B+(q-k:ℕ)) k:=by rw [←append,Nat.sub_add_cancel K]
  rw [MellinOddKKAllBarePoleCoefficients.exact_bare]
  unfold bare coeff short
  change B*poch (a₀ p) q*((q.choose k:ℚ)*poch (1/2) (q-k)^2*
      poch (B+(q-k:ℕ)) k)*poch B k/((q.factorial:ℚ)*poch (2*B) (2*q))=
      B*(q.choose k:ℚ)*poch (1/2) (q-k)^2*poch B k/(4^q*q.factorial*poch B (q-k))
  rw [MellinOddKKCollinearDirectIncoming.duplicate,E,P]
  have A0:poch (a₀ p) q≠0:=(positive hA _).ne'
  have B0:poch B (q-k)≠0:=(positive hB _).ne'
  have B1:poch (B+(q-k:ℕ)) k≠0:=(positive (by positivity) _).ne'
  field_simp [A0,B0,B1] <;> ring

theorem strict {p:ℚ} (hp:1<p) (q k:ℕ) (K:k≤q):0<residue₀ p q k:=by
  rw [exact hp q k K]
  unfold short
  have B:0<B₀ p:=by unfold B₀;linarith
  have C:0<(q.choose k:ℚ):=by exact_mod_cast Nat.choose_pos K
  have P:0<poch (1/2) (q-k):=positive (by norm_num) _
  have Q:0<poch (B₀ p) k:=positive B _
  have R:0<poch (B₀ p) (q-k):=positive B _
  positivity

theorem ratio_pos {x:ℚ} (t n:ℕ) (H:(t:ℚ)<x):0<ratio x t n:=by
  unfold ratio
  have X:0<x:=by linarith [Nat.cast_nonneg (α:=ℚ) t]
  have P:0<poch (x-t) t:=positive (by linarith) _
  have Q:0<poch x t:=positive X _
  have N:0<poch (x+n-t) t:=positive (by linarith [Nat.cast_nonneg (α:=ℚ) n]) _
  have M:0<poch (x+n+1) t:=positive (by positivity) _
  positivity

theorem rawNormalized_pos {p:ℚ} (hp:1<p) (q l:ℕ):0<normalized p q l:=by
  have A:0<a₀ p:=by unfold a₀;linarith
  have B:0<B₀ p:=by unfold B₀;linarith
  have W:0<radialProduct (a₀ p) (2*l:ℕ) q:=by
    unfold radialProduct
    apply prod_pos
    intro i _
    unfold shiftA
    positivity
  unfold normalized
  apply mul_pos W
  apply sum_pos
  · intro k K
    have K':k≤q:=by have:=mem_range.mp K;omega
    rw [←MellinOddKKAllBarePoleCoefficients.exact_bare]
    exact mul_pos (strict hp q k K')
      (ratio_pos _ _ (by rw [Nat.cast_sub K'];linarith [Nat.cast_nonneg (α:=ℚ) k]))
  · exact ⟨0,mem_range.mpr (by omega)⟩

#print axioms exact
#print axioms rawNormalized_pos
end
end AdS4CFT3.MellinOddKKAllBarePolePositiveFormula
