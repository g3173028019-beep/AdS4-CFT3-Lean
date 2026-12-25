import AdS4CFT3.D4FluxLensProjectedPhysicalKernel
import AdS4CFT3.D4FluxWeakTTPhysicalTowerConverse

/-! # Complete physical TT spectrum in each actual lens spin character

The genuine round-sphere TT Hilbert space equals the closed span
of the true positive/negative polynomial kernels at all levels.
The actual bounded deck projector selects the chosen character,
preserves these physical kernel images, and agrees with the
already verified all-level refined null-coordinate charge kernels.
Consequently the closed equivariant TT space is exactly the
closed span of the selected physical modes, with an exact
finite-layer identity. The remaining covering interpretation is
the usual descent of deck-equivariant sections to the lens
quotient, with the chosen spin character. -/
noncomputable section
namespace AdS4CFT3.D4FluxLensPhysicalTTCompletion
open D4FluxWeakTTActualHilbertReduction (H BV transverse)
open D4FluxWeakTTPhysicalTowerSpan (physical negativeRep positiveRep)
open D4FluxWeakTTPhysicalTowerConverse (complete_physical exact_layer)
open D4FluxActualLensHilbertProjection (projector character projector_character projector_fixed closed_character)
open D4FluxLensProjectedPhysicalKernel (admissible projectedKernel project_negative project_positive charged_negative_fixed charged_positive_fixed)
open D4FluxRaritaHopfPhysicalTower (K cartKernel)
open D4FluxOrdinarySphereHilbertCore (Index)

def negativeLens (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool):K (admissible k m) b p→ₗ[ℂ] H:=
  (negativeRep p b).comp (cartKernel (admissible k m) b p)
def positiveLens (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool):K (admissible k m) (!b) p→ₗ[ℂ] H:=
  (positiveRep p b).comp (cartKernel (admissible k m) (!b) p)
def lensMode (k:ℕ) (m:ℤ) (b:Bool) (i:Index):Submodule ℂ H:=
  if i.2 then LinearMap.range (positiveLens k m i.1 b) else LinearMap.range (negativeLens k m i.1 b)
def lensTT (k:ℕ) (m:ℤ) (b:Bool):Submodule ℂ H:=transverse b⊓character b k m
theorem lens_mode_physical (k:ℕ) (m:ℤ) (b:Bool) (i:Index):lensMode k m b i≤physical b i:=by
  rcases i with ⟨p,s⟩
  cases s
  · rintro v ⟨u,rfl⟩
    exact ⟨cartKernel (admissible k m) b p u,rfl⟩
  · rintro v ⟨u,rfl⟩
    exact ⟨cartKernel (admissible k m) (!b) p u,rfl⟩
theorem lens_mode_fixed {k:ℕ} (hk:0<k) (m:ℤ) (b:Bool) (i:Index) (v:H)
    (hv:v∈lensMode k m b i):projector b k m v=v:=by
  rcases i with ⟨p,s⟩
  cases s
  · obtain ⟨u,rfl⟩:=hv
    exact charged_negative_fixed hk m p b u
  · obtain ⟨u,rfl⟩:=hv
    exact charged_positive_fixed hk m p b u
theorem lens_mode_character {k:ℕ} (hk:0<k) (m:ℤ) (b:Bool) (i:Index):
    lensMode k m b i≤character b k m:=by
  intro v hv
  have H:=projector_character b hk m v
  rwa [lens_mode_fixed hk m b i v hv] at H
theorem lens_mode_TT {k:ℕ} (hk:0<k) (m:ℤ) (b:Bool) (i:Index):
    lensMode k m b i≤lensTT k m b:=by
  intro v hv
  refine ⟨?_,lens_mode_character hk m b i hv⟩
  have H:=lens_mode_physical k m b i hv
  rw [←exact_layer b i] at H
  exact H.2
theorem project_physical {k:ℕ} (hk:0<k) (m:ℤ) (b:Bool) (i:Index) (v:H)
    (hv:v∈physical b i):projector b k m v∈lensMode k m b i:=by
  rcases i with ⟨p,s⟩
  cases s
  · obtain ⟨u,rfl⟩:=hv
    exact ⟨projectedKernel k m p b u,(project_negative hk m p b u).symm⟩
  · obtain ⟨u,rfl⟩:=hv
    exact ⟨projectedKernel k m p (!b) u,(project_positive hk m p b u).symm⟩
theorem exact_lens_layer {k:ℕ} (hk:0<k) (m:ℤ) (b:Bool) (i:Index):
    BV b i⊓lensTT k m b=lensMode k m b i:=by
  apply le_antisymm
  · intro v hv
    have H:v∈physical b i:=by
      rw [←exact_layer b i]
      exact ⟨hv.1,hv.2.1⟩
    have P:=project_physical hk m b i v H
    rwa [projector_fixed b hk m hv.2.2] at P
  · intro v hv
    have H:=lens_mode_physical k m b i hv
    rw [←exact_layer b i] at H
    exact ⟨H.1,H.2,lens_mode_character hk m b i hv⟩

theorem closed_lensTT (k:ℕ) (m:ℤ) (b:Bool):IsClosed (lensTT k m b:Set H):=
  (Submodule.isClosed_orthogonal _).inter (closed_character b k m)
theorem complete_lens {k:ℕ} (hk:0<k) (m:ℤ) (b:Bool):
    (⨆i:Index,lensMode k m b i).topologicalClosure=lensTT k m b:=by
  let S:=⨆i:Index,lensMode k m b i
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _
      (iSup_le fun i=>lens_mode_TT hk m b i) (closed_lensTT k m b)
  · intro v hv
    let P:=projector b k m
    let T:=⨆i:Index,physical b i
    have ht:v∈T.topologicalClosure:=by rw [show T.topologicalClosure=transverse b from complete_physical b];exact hv.1
    have HS:T≤S.comap P.toLinearMap:=by
      apply iSup_le
      intro i v hv
      change P v∈S
      exact (le_iSup (lensMode k m b) i) (project_physical hk m b i v hv)
    have A:P v∈closure (P '' (T:Set H)):=mem_closure_image P.continuous.continuousAt ht
    have J:P '' (T:Set H)⊆S.topologicalClosure:=by
      rintro _ ⟨z,hz,rfl⟩
      exact Submodule.le_topologicalClosure _ (HS hz)
    have R:P v∈S.topologicalClosure:=closure_minimal J (Submodule.isClosed_topologicalClosure _) A
    have E:P v=v:=projector_fixed b hk m hv.2
    rwa [E] at R
end D4FluxLensPhysicalTTCompletion
#print axioms AdS4CFT3.D4FluxLensPhysicalTTCompletion.exact_lens_layer
#print axioms AdS4CFT3.D4FluxLensPhysicalTTCompletion.complete_lens
