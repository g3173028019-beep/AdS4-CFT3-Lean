import AdS4CFT3.S3SpectralDomain
/-! # The geometric polynomial core and maximal weak domain are the same closure
For each actual first-order operator, the densely defined round-polynomial
differential graph closes to the self-adjoint spectral graph. The maximal
distributional domain is characterized by tests against those same polynomials. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Synthesis
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.MatrixModes AdS4CFT3.OneLoop.S3Skew
open MeasureTheory Submodule
open scoped InnerProductSpace LinearPMap
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
def polyGraph {n:ℕ} (P:(Fin n→MP)→Fin n→MP):Submodule ℂ (HFld n×HFld n) :=
  Submodule.span ℂ (Set.range (fun p:Fin n→MP=>(lift n (rp p), lift n (rp (P p)))))
private theorem eigen_to_graph {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP}
    (hr:realizes T P) {a:ℝ} {u:CFld n} (hu:u∈atFrequency T a):
    (lift n u,(a:ℂ) • lift n u)∈polyGraph P := by
  obtain ⟨p,rfl,hp⟩:=hu
  have he : rp (P p)=(a:ℂ) • rp p := by
    funext k;ext q;change restr (P p k) q=(a:ℂ)*rp p k q
    rw [restriction,←hr p q k];exact hp q k
  apply Submodule.subset_span
  exact ⟨p,by simp only [he,map_smul];rfl⟩
theorem fiber_graph {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} (hr:realizes T P)
    {a:ℝ} {z:HFld n} (hz:z∈fiber T a) : (z,(a:ℂ) • z) ∈ (polyGraph P).topologicalClosure := by
  let L:HFld n→L[ℂ]HFld n×HFld n:=
    (ContinuousLinearMap.id ℂ _).prod ((a:ℂ) • ContinuousLinearMap.id ℂ _)
  have h : fiber T a ≤ (polyGraph P).topologicalClosure.comap L.toLinearMap := by
    apply (Submodule.span ℂ _).topologicalClosure_minimal _
      ((polyGraph P).isClosed_topologicalClosure.preimage L.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact (polyGraph P).le_topologicalClosure (eigen_to_graph hr hu)
  exact h hz
theorem elliptic_core {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} {S:Set ℝ}
    (hr:realizes T P) (hs:symPoly P) (hd:Dense (eigenSpan T S:Set (CFld n))) :
    (spectralOperator (hilbert_resolution hr hs hd) hd).graph=(polyGraph P).topologicalClosure := by
  classical
  let R:=hilbert_resolution hr hs hd
  let A:=spectralOperator R hd
  change A.graph=_
  apply le_antisymm
  · rw [show A.graph=(Submodule.span ℂ (Set.range (fun i:bIndex T S=>
      (eigenBasis R hd i,(bFreq i:ℂ) • eigenBasis R hd i)))).topologicalClosure from
      HilbertDiagonal.eigen_graph_core ..]
    apply Submodule.topologicalClosure_minimal _ _ (polyGraph P).isClosed_topologicalClosure
    apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩
    exact fiber_graph hr (basis_mem R hd i)
  · apply (polyGraph P).topologicalClosure_minimal _ (spectral_selfadjoint R hd).isClosed
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩
    obtain ⟨h,he⟩:=polynomial_image hr hs hd p
    change (lift n (rp p),lift n (rp (P p)))∈A.graph
    change A ⟨_,h⟩=lift n (rp (P p)) at he
    rw [←he];exact A.mem_graph ⟨_,h⟩
theorem dirac_graph_core : diracSA.graph=(polyGraph pDirac).topologicalClosure :=
  elliptic_core realized_dirac dirac_symmetric dirac_uniform_complete
theorem curl_graph_core : curlSA.graph=(polyGraph pCurl).topologicalClosure :=
  elliptic_core realized_curl curl_symmetric curl_uniform_complete
set_option maxHeartbeats 1200000 in
theorem maximal_weak_graph {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} {S:Set ℝ}
    (hr:realizes T P) (hs:symPoly P) (hd:Dense (eigenSpan T S:Set (CFld n))) (x y:HFld n) :
    (x,y)∈(spectralOperator (hilbert_resolution hr hs hd) hd).graph ↔
      ∀p:Fin n→MP,inner ℂ (lift n (rp (P p))) x=inner ℂ (lift n (rp p)) y := by
  classical
  let R:=hilbert_resolution hr hs hd
  let A:=spectralOperator R hd
  have hsa:IsSelfAdjoint A:=spectral_selfadjoint R hd
  have hsym:A.IsFormalAdjoint A:=
    HilbertDiagonal.formal_self_adjoint (eigenBasis R hd) bFreq
  change (x,y)∈A.graph ↔ _
  constructor
  · intro hz;obtain ⟨u,e⟩:=(LinearPMap.mem_graph_iff' A).mp hz
    have ex: u.val=x:=congrArg Prod.fst e
    have ey: A u=y:=congrArg Prod.snd e
    intro p
    obtain ⟨hp,ep⟩:=polynomial_image hr hs hd p
    rw [←ex,←ey,←ep];exact hsym ⟨_,hp⟩ u
  · intro hw
    let C:Set (HFld n×HFld n):={q | inner ℂ q.2 x=inner ℂ q.1 y}
    have hc:IsClosed C:=isClosed_eq (by fun_prop) (by fun_prop)
    have halg:(polyGraph P:Set (HFld n×HFld n)) ⊆ C:=by
      intro z hz;induction hz using Submodule.span_induction with
      | mem q hq => obtain ⟨p,rfl⟩:=hq;exact hw p
      | zero => change inner ℂ 0 x=inner ℂ 0 y;simp
      | add v w _ _ hv hw =>
        change inner ℂ v.2 x=inner ℂ v.1 y at hv
        change inner ℂ w.2 x=inner ℂ w.1 y at hw
        change inner ℂ (v.2+w.2) x=inner ℂ (v.1+w.1) y
        simp only [inner_add_left,hv,hw]
      | smul c v _ hv =>
        change inner ℂ v.2 x=inner ℂ v.1 y at hv
        change inner ℂ (c • v.2) x=inner ℂ (c • v.1) y
        simp only [inner_smul_left,hv]
    have hall:(A.graph:Set (HFld n×HFld n)) ⊆ C := by
      rw [show A.graph=(polyGraph P).topologicalClosure from elliptic_core hr hs hd]
      exact closure_minimal halg hc
    have htest (u:A.domain):inner ℂ y u.val=inner ℂ x (A u) := by
      have he := @hall (u.val,A u) (A.mem_graph u)
      change inner ℂ (A u) x=inner ℂ u.val y at he
      exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) he.symm).trans (inner_conj_symm _ _))
    have hx:x∈A.adjoint.domain:=LinearPMap.mem_adjoint_domain_of_exists (T:=A) x ⟨y,htest⟩
    have hy:A.adjoint ⟨x,hx⟩=y:=LinearPMap.adjoint_apply_eq (T:=A) (x₀:=y) hsa.dense_domain ⟨x,hx⟩ htest
    have hg:(x,y)∈A.adjoint.graph:=by rw [←hy];exact A.adjoint.mem_graph ⟨x,hx⟩
    rwa [LinearPMap.isSelfAdjoint_def.mp hsa] at hg
theorem dirac_maximal (x y:HFld 2) : (x,y)∈diracSA.graph ↔
    ∀p:Fin 2→MP,inner ℂ (lift 2 (rp (pDirac p))) x=inner ℂ (lift 2 (rp p)) y :=
  maximal_weak_graph realized_dirac dirac_symmetric dirac_uniform_complete x y
theorem curl_maximal (x y:HFld 3) : (x,y)∈curlSA.graph ↔
    ∀p:Fin 3→MP,inner ℂ (lift 3 (rp (pCurl p))) x=inner ℂ (lift 3 (rp p)) y :=
  maximal_weak_graph realized_curl curl_symmetric curl_uniform_complete x y
#print axioms dirac_graph_core
#print axioms curl_graph_core
#print axioms dirac_maximal
#print axioms curl_maximal
end AdS4CFT3.OneLoop.S3Synthesis
