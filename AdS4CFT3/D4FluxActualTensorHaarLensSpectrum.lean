import AdS4CFT3.D4FluxActualTensorHaarHopfAction
import AdS4CFT3.D4FluxActualTensorExactReynolds
import AdS4CFT3.D4FluxActualTensorWeakMassSpectrum

/-! # Complete weak internal TT spectrum on the true Hopf lens quotient

The genuine two-slot Haar pullback preserves every actual
finite TT harmonic polynomial layer. Its bounded twisted
cyclic average therefore maps the complete TT round weak
Hilbert sector onto the actual lens residual-character sector.
The finite quotient layers remain orthogonal and exhaust
the weak mass eigenvectors with the same physical local FR
eigenvalues. Ordinary quotient corresponds to m=0.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHaarLensSpectrum
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualTensorWeakTests (weakTT)
open D4FluxActualWeakTensorTTCompleteness (physical physical_mem_iff physical_complete physical_orthogonal)
open D4FluxActualTensorWeakMassSpectrum (frequency frequency_inj standard_weight physical_finite)
open D4FluxActualTensorHopfDifferential (tensor_TT_equiv)
open D4FluxActualTensorHaarHopfAction
open D4FluxActualTensorExactReynolds
open D4FluxActualFormCircleCharacter (phase angle)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def hCircle:Circle HT where
  turn t:=(hTurn t).toLinearMap
  zero v:=by change hTurn 0 v=v;rw [hTurn_zero];rfl
  add:=hTurn_add
  period t v:=DFunLike.congr_fun (hTurn_period t) v
def avgCL (k:ℕ) (m:ℤ):HT→L[ℂ]HT:=
  (k:ℂ)⁻¹ • ∑j∈Finset.range k,phase (-m) ((j:ℝ)*angle k) • hTurn ((j:ℝ)*angle k)
theorem avgCL_eq (k:ℕ) (m:ℤ) (v:HT):avgCL k m v=avg hCircle k m v:=by
  rw [avg_apply]
  simp [avgCL,twist_apply,hCircle]
theorem hTurn_physical (n:ℕ) (t:ℝ) {v:HT} (hv:v∈physical n):hTurn t v∈physical n:=by
  obtain ⟨T,hT,rfl⟩:=(physical_mem_iff _ _).mp hv
  rw [hTurn_repr]
  exact (physical_mem_iff _ _).mpr ⟨_,tensor_TT_equiv t hT,rfl⟩
def lens (n k:ℕ) (m:ℤ):Submodule ℂ HT:=physical n⊓fixed hCircle k m
def lensWeak (k:ℕ) (m:ℤ):Submodule ℂ HT:=weakTT⊓fixed hCircle k m
theorem equivariance_closed (k:ℕ) (m:ℤ):IsClosed (fixed hCircle k m:Set HT):=by
  change IsClosed {v:HT|v∈fixed hCircle k m}
  simp_rw [fixed_character]
  exact isClosed_eq (hTurn (angle k)).continuous (continuous_const_smul _)
theorem lensWeak_closed (k:ℕ) (m:ℤ):IsClosed (lensWeak k m:Set HT):=by
  have W:IsClosed (weakTT:Set HT):=by
    rw [←physical_complete]
    exact Submodule.isClosed_topologicalClosure _
  exact W.inter (equivariance_closed k m)
theorem avg_physical (n k:ℕ) (m:ℤ) {v:HT} (hv:v∈physical n):avgCL k m v∈physical n:=by
  rw [avgCL_eq,avg_apply]
  apply (physical n).smul_mem
  apply Submodule.sum_mem
  intro j _
  rw [twist_apply]
  exact (physical n).smul_mem _ (hTurn_physical n _ hv)
theorem avg_lens (n k:ℕ) (m:ℤ) (hk:0<k) {v:HT} (hv:v∈physical n):avgCL k m v∈lens n k m:=by
  refine ⟨avg_physical n k m hv,?_⟩
  rw [avgCL_eq]
  exact avg_fixed hCircle hk m v
theorem lens_complete (k:ℕ) (m:ℤ) (hk:0<k):
    (⨆n:ℕ,lens (n+2) k m).topologicalClosure=lensWeak k m:=by
  let S:Submodule ℂ HT:=⨆n:ℕ,physical (n+2)
  let L:Submodule ℂ HT:=⨆n:ℕ,lens (n+2) k m
  change L.topologicalClosure=lensWeak k m
  apply le_antisymm
  · have E:L≤lensWeak k m:=by
      apply iSup_le
      intro n
      exact inf_le_inf (show physical (n+2) ≤ weakTT by
        rw [←physical_complete]
        exact (le_iSup (fun n=>physical (n+2)) n).trans (Submodule.le_topologicalClosure _)) le_rfl
    exact Submodule.topologicalClosure_minimal _ E (lensWeak_closed k m)
  · intro v hv
    have hS:v∈S.topologicalClosure:=by
      change v∈(⨆n:ℕ,physical (n+2)).topologicalClosure
      rw [physical_complete]
      exact hv.1
    have mapSmall:S.map (avgCL k m).toLinearMap≤L:=by
      apply Submodule.map_le_iff_le_comap.mpr
      apply iSup_le
      intro n w hw
      exact (le_iSup (fun n=>lens (n+2) k m) n) (avg_lens (n+2) k m hk hw)
    have E:avgCL k m v∈L.topologicalClosure:=
      ((S.topologicalClosure_map (avgCL k m)).trans (Submodule.topologicalClosure_mono mapSmall)) ⟨v,hS,rfl⟩
    rw [avgCL_eq,avg_same hCircle hk hv.2] at E
    exact E
theorem lens_orthogonal {n j k:ℕ} {m:ℤ} (hne:n≠j) {v w:HT}
    (hv:v∈lens (n+2) k m) (hw:w∈lens (j+2) k m):inner ℂ v w=0:=
  physical_orthogonal (by omega) hv.1 hw.1
instance lens_finite (n k:ℕ) (m:ℤ):Module.Finite ℂ (lens n k m):=
  Submodule.finiteDimensional_of_le (show lens n k m≤physical n from inf_le_left)
def weakLensEigen (k:ℕ) (m:ℤ) (lam:ℝ) (v:HT):Prop:=
  D4FluxWeakSpectralExhaustion.weak (fun n=>lens (n+2) k m) frequency lam v
theorem lens_eigen (n k:ℕ) (m:ℤ) {v:HT} (hv:v∈lens (n+2) k m):weakLensEigen k m (frequency n) v:=by
  intro j w hw
  by_cases E:j=n
  · subst j;simp
  · rw [lens_orthogonal E hw hv,mul_zero]
theorem lens_exhausted (k:ℕ) (m:ℤ) (hk:0<k) (lam:ℝ) (v:HT)
    (hv:v∈lensWeak k m) (he:weakLensEigen k m lam v) (hn:v≠0):
    ∃n:ℕ,lam=frequency n∧v∈lens (n+2) k m:=
  D4FluxRelativeWeakSpectralExhaustion.exhausted _ frequency _ (lens_complete k m hk)
    frequency_inj (fun n v h=>lens_eigen n k m h) lam v hv he hn
end D4FluxActualTensorHaarLensSpectrum
#print axioms AdS4CFT3.D4FluxActualTensorHaarLensSpectrum.lens_complete
#print axioms AdS4CFT3.D4FluxActualTensorHaarLensSpectrum.lens_exhausted
