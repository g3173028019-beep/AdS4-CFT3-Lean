import AdS4CFT3.D4FluxWeakSpectralExhaustion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Closed physical spectral span from invariant weak tests

The weak transverse space is the Hilbert orthogonal annihilator of
normal/trace/divergence tests. If the finite ordinary spectral
projections preserve the test span, self-adjointness immediately
makes them preserve the annihilator. Totality of the ordinary
spectral span then implies totality of the constrained finite
spectral spaces. This closes the topological step using only
bounded individual projections, not a series of differentiated
spinor-vector eigenfunctions. -/
noncomputable section
namespace AdS4CFT3.D4FluxWeakTTClosedSpectralSpan
open scoped InnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I:Type*} (B:I→Submodule ℂ H) [∀i,FiniteDimensional ℂ (B i)]
variable (C:Submodule ℂ H)

theorem projection_transverse
    (h:∀i c,c∈C→(B i).starProjection c∈C)
    (i:I) {u:H} (hu:u∈Cᗮ):
    (B i).starProjection u∈Cᗮ:=by
  rw [Submodule.mem_orthogonal]
  intro c hc
  rw [←Submodule.inner_starProjection_left_eq_right]
  exact Submodule.inner_right_of_mem_orthogonal (h i c hc) hu

def modes (i:I):Submodule ℂ H:=B i⊓Cᗮ
def finished:Submodule ℂ H:=(⨆i,modes B C i).topologicalClosure
theorem finished_sub:finished B C≤Cᗮ:=by
  apply Submodule.topologicalClosure_minimal
  · exact iSup_le fun _=>inf_le_right
  · exact C.isClosed_orthogonal

theorem annihilator_zero
    (hd:(⨆i,B i).topologicalClosure=⊤)
    (h:∀i c,c∈C→(B i).starProjection c∈C)
    (u:H) (hu:u∈Cᗮ) (hperp:u∈(finished B C)ᗮ):u=0:=by
  apply D4FluxWeakSpectralExhaustion.dense_annihilator B hd u
  intro i v hv
  have P:(B i).starProjection u∈modes B C i:=
    ⟨(B i).starProjection_apply_mem u,projection_transverse B C h i hu⟩
  have M:(B i).starProjection u∈finished B C:=
    (Submodule.le_topologicalClosure _) ((le_iSup (modes B C) i) P)
  have Q:inner ℂ ((B i).starProjection u) u=0:=
    Submodule.inner_right_of_mem_orthogonal M hperp
  have self:inner ℂ ((B i).starProjection u) ((B i).starProjection u)=0:=by
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K:=B i) ⟨(B i).starProjection u,(B i).starProjection_apply_mem u⟩ u).trans Q
  have Z:(B i).starProjection u=0:=inner_self_eq_zero.mp self
  have E:inner ℂ v ((B i).starProjection u)=inner ℂ v u:=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K:=B i) ⟨v,hv⟩ u
  rw [Z,inner_zero_right] at E
  exact E.symm

theorem complete
    (hd:(⨆i,B i).topologicalClosure=⊤)
    (h:∀i c,c∈C→(B i).starProjection c∈C):
    finished B C=Cᗮ:=by
  apply le_antisymm (finished_sub B C)
  intro u hu
  let S:=finished B C
  have closed:IsClosed (S:Set H):=Submodule.isClosed_topologicalClosure _
  letI:CompleteSpace S:=closed.completeSpace_coe
  have hq:S.starProjection u∈S:=S.starProjection_apply_mem u
  have hr:u-S.starProjection u∈Cᗮ:=Cᗮ.sub_mem hu (finished_sub B C hq)
  have hperp:u-S.starProjection u∈Sᗮ:=S.sub_starProjection_mem_orthogonal u
  have Z:=annihilator_zero B C hd h _ hr hperp
  rwa [sub_eq_zero.mp Z]
end D4FluxWeakTTClosedSpectralSpan
#print axioms AdS4CFT3.D4FluxWeakTTClosedSpectralSpan.complete
