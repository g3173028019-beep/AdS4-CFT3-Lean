import AdS4CFT3.D4FluxActualMetricVectorFluxMixing
import AdS4CFT3.D4FluxActualCoexactLensCompletion
import AdS4CFT3.D4FluxActualLowCoexactLensRanks

/-! # Actual weak lens one-form modes and both standard metric/flux vector branches

The ordinary/twisted compactification one-form positive
angular spectrum is the genuine weak Haar spectrum, with
exact fixed-charge rank from the true joint kernel. Applying
the explicit local standard mixed Einstein-Maxwell equations
to any nonzero angular eigenvector and performing the
checked nonsingular light/heavy field split determines the
two vector mass branches. At the lowest angular level the
light branch is massless while the heavy one remains
massive, even on the ordinary lens quotient. This is a local
linearized dictionary under the stated standard equations;
the complete nonlinear eleven-dimensional Einstein action
and gauge fixing are not asserted here. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMetricVectorWeakTower
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
open D4FluxActualMetricVectorFluxMixing
open D4FluxActualCoexactLensCompletion (quotientWeak weakLensEigen weak_lens_exhausted)
open D4FluxActualCoexactLensLayers (quotientLayer quotient_rank sourceWindow)
open D4FluxActualFiniteChargeSubspaceDecomposition (residues)
open D4FluxActualJointChargeRecurrence (jointRank)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualWeakHodgeLaplaceSpectrum (frequency)
open D4FluxActualCoexactFormLayers (coexactLayer)
open D4FluxActualRoundCoexactVectorRanks (oneform_multiplicity)
variable {E:Type*} [AddCommGroup E] [Module ℝ E]

theorem actual_lens_angular_mode (k:ℕ) (m:ℤ) (hk:0 < k) {lam:ℝ} {w:H 1}
    (hw:w∈quotientWeak 0 k m) (he:weakLensEigen 0 k m lam w) (hn:w≠0):
    ∃n:ℕ,lam=angular n∧w∈quotientLayer n 1 k m∧
    Module.finrank ℂ (quotientLayer n 1 k m)=∑q∈residues (sourceWindow n 1) k m,jointRank n 2 q:=by
  obtain ⟨n,hl,hW⟩:=weak_lens_exhausted 0 k m hk lam w hw he hn
  exact ⟨n,hl,hW,quotient_rank n 1 k m hk⟩
theorem complete_local_two_branches (K:E→ₗ[ℝ] E) (B V:E) (k:ℕ) (m:ℤ) (hk:0 < k)
    {lam:ℝ} {w:H 1} (hw:w∈quotientWeak 0 k m) (he:weakLensEigen 0 k m lam w) (hn:w≠0):
    ∃n:ℕ,lam=angular n∧w∈quotientLayer n 1 k m∧
    ((einstein K n B V=0∧maxwell K n B V=0)↔
      proca K (light n) (lightField n B V)=0∧proca K (heavy n) (heavyField n B V)=0)∧
    (lightDelta n-1)*(lightDelta n-2)=light n/4∧
    (heavyDelta n-1)*(heavyDelta n-2)=heavy n/4∧
    Module.finrank ℂ (quotientLayer n 1 k m)=∑q∈residues (sourceWindow n 1) k m,jointRank n 2 q:=by
  obtain ⟨n,hl,hW,hR⟩:=actual_lens_angular_mode k m hk hw he hn
  exact ⟨n,hl,hW,diagonal_equiv K n B V,light_boundary n,heavy_boundary n,hR⟩
theorem standard_light_branch (n:ℕ) (d:ℝ) (h:2≤d):
    (d-1)*(d-2)=light n/4↔d=lightDelta n:=by
  constructor
  · intro E
    have F:(d-lightDelta n)*(d+((n:ℝ)-2)/2)=0:=by unfold lightDelta light at *;linear_combination E
    rcases mul_eq_zero.mp F with A|B
    · exact sub_eq_zero.mp A
    · linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rintro rfl;exact light_boundary n
theorem standard_heavy_branch (n:ℕ) (d:ℝ) (h:2≤d):
    (d-1)*(d-2)=heavy n/4↔d=heavyDelta n:=by
  constructor
  · intro E
    have F:(d-heavyDelta n)*(d+((n:ℝ)+4)/2)=0:=by unfold heavyDelta heavy at *;linear_combination E
    rcases mul_eq_zero.mp F with A|B
    · exact sub_eq_zero.mp A
    · linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rintro rfl;exact heavy_boundary n
theorem ordinary_massless_current_rank (k:ℕ) (hk:0 < k):
    Module.finrank ℂ (quotientLayer 0 1 k 0)=if k≤2 then 28 else 16:=by
  by_cases H:k≤2
  · interval_cases k
    · simpa using D4FluxActualLowCoexactLensRanks.oneform_k_one
    · simpa using D4FluxActualLowCoexactLensRanks.oneform_k_two
  · rw [if_neg H]
    exact D4FluxActualLowCoexactLensRanks.oneform_high k (by omega)
theorem only_massless_layer (n:ℕ):light n=0↔n=0:=light_massless n
theorem no_heavy_massless (n:ℕ):heavy n≠0:=(heavy_positive n).ne'
/-- The standard external div∘δd=0 identity is explicit. Every
massive diagonal branch then satisfies its own Lorenz constraint;
the massless light branch is not incorrectly divided by its mass. -/
theorem proca_divergence {W:Type*} [AddCommGroup W] [Module ℝ W]
    (K:E→ₗ[ℝ] E) (div:E→ₗ[ℝ] W) (Kdiv:∀v:E,div (K v)=0)
    (mu:ℝ) (hm:mu≠0) (x:E) (hx:proca K mu x=0):div x=0:=by
  have H:=congrArg div hx
  simp only [proca,map_add,map_smul,Kdiv,zero_add,map_zero] at H
  exact (smul_eq_zero.mp H).resolve_left hm
theorem coupled_subsidiary {W:Type*} [AddCommGroup W] [Module ℝ W]
    (K:E→ₗ[ℝ] E) (div:E→ₗ[ℝ] W) (Kdiv:∀v:E,div (K v)=0)
    (n:ℕ) (B V:E) (h:einstein K n B V=0∧maxwell K n B V=0):
    div (heavyField n B V)=0∧(n≠0→div (lightField n B V)=0):=by
  have H:=(diagonal_equiv K n B V).mp h
  exact ⟨proca_divergence K div Kdiv _ (heavy_positive n).ne' _ H.2,
    fun hn=>proca_divergence K div Kdiv _ (fun E=>(hn ((light_massless n).mp E))) _ H.1⟩
end D4FluxActualMetricVectorWeakTower
#print axioms AdS4CFT3.D4FluxActualMetricVectorWeakTower.complete_local_two_branches
