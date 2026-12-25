import AdS4CFT3.S3Eigenvectors
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! # Uniform and Hilbert completeness of the geometric Dirac and curl eigensections
Every scalar coefficient in every Cartesian component belongs to the span of
polynomial eigensections with one of the computed eigenvalues. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Synthesis
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.Angular AdS4CFT3.OneLoop.MatrixModes
open Matrix Complex MeasureTheory
def rightBasis {n:ℕ} (B:Fin n→Fin n→ℂ) := ∀ t:Fin n,∃ d:Fin n→ℂ,∀k,∑s,d s*B s k=if t=k then 1 else 0
theorem std_right (n:ℕ) : rightBasis (@stdB n) := by
  intro t;exact ⟨stdB t,fun k =>by simp [stdB,ite_mul,mul_ite]⟩
theorem vec_right : rightBasis vectorBasis := by
  let W:Fin 3→Fin 3→ℂ:=![![1/2,0,-1/2],![I/2,0,I/2],![0,1,0]]
  intro t;refine ⟨W t,?_⟩;intro k
  fin_cases t <;> fin_cases k <;> norm_num [W,vectorBasis,Fin.sum_univ_three] <;>
    ring_nf <;> simp [I_sq] <;> ring
theorem synthesized_single {n l:ℕ} (B:Fin n→Fin n→ℂ) (hB:rightBasis B)
    (m r:Fin (l+1)) (t:Fin n) : ∃v:Ix n l→ℂ,synth B m v=Pi.single t (Y l (r,m)) := by
  obtain ⟨d,hd⟩:=hB t
  use fun b=>if b.2=r then d b.1 else 0
  funext k;ext q
  change (∑b:Ix n l,((if b.2=r then d b.1 else 0)*B b.1 k) • Y l (b.2,m)) q=_
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [←Finset.sum_mul,hd]
  by_cases hh:t=k <;> simp [hh,Pi.single_apply,eq_comm]
theorem component_spans {n:ℕ} {T:Op n} {S:Set ℝ} (B:Fin n→Fin n→ℂ) (hb:rightBasis B)
    (h:∀{l:ℕ}(m:Fin (l+1))(v:Ix n l→ℂ),synth B m v∈eigenSpan T S)
    (t:Fin n) : ∀f∈spanModes qa qb qc qd,Pi.single t f∈eigenSpan T S := by
  let L:=LinearMap.single ℂ (fun _:Fin n=>CC) t
  change spanModes qa qb qc qd ≤ (eigenSpan T S).comap L
  apply Submodule.span_le.mpr
  rintro _ ⟨r,s,m,rfl⟩
  by_cases hm:m≤r+s
  · let b:Fin (r+s+1):=⟨r,by omega⟩
    let j:Fin (r+s+1):=⟨m,by omega⟩
    obtain ⟨v,hv⟩:=synthesized_single B hb j b t
    have he:Y (r+s) (b,j)=(p qa qb qc qd r s).coeff m:=by simp [Y,b,j]
    rw [he] at hv
    change Pi.single t ((p qa qb qc qd r s).coeff m)∈eigenSpan T S
    rw [←hv];exact h j v
  · rw [coefficient_beyond _ _ _ (by omega)];exact Submodule.zero_mem _
theorem uniform_complete {n:ℕ} {T:Op n} {S:Set ℝ} (B:Fin n→Fin n→ℂ) (hb:rightBasis B)
    (h:∀{l:ℕ}(m:Fin (l+1))(v:Ix n l→ℂ),synth B m v∈eigenSpan T S) :
    Dense (eigenSpan T S : Set (CFld n)) := by
  let K:=(eigenSpan T S).topologicalClosure
  have one (t:Fin n) (f:CC) : Pi.single t f∈K := by
    let L:CC→L[ℂ]CFld n:=ContinuousLinearMap.single ℂ (fun _:Fin n=>CC) t
    have hc:IsClosed (L ⁻¹' (K:Set (CFld n))):=(eigenSpan T S).isClosed_topologicalClosure.preimage L.continuous
    have hi:(spanModes qa qb qc qd:Set CC) ⊆ L ⁻¹' (K:Set (CFld n)) :=
      fun g hg => (eigenSpan T S).le_topologicalClosure <| component_spans B hb h t g hg
    have H:=closure_minimal hi hc
    rw [matrix_modes_dense.closure_eq] at H
    exact H (Set.mem_univ f)
  intro f
  change f∈K
  have hs: (∑k,Pi.single k (f k))=f:=by ext j q;simp
  exact hs ▸ K.sum_mem (fun k _=>one k (f k))
theorem dirac_uniform_complete : Dense (eigenSpan DO diracFreq : Set (CFld 2)) :=
  uniform_complete stdB (std_right _) dirac_synthesis_mem
theorem curl_uniform_complete : Dense (eigenSpan CO curlFreq : Set (CFld 3)) :=
  uniform_complete vectorBasis vec_right curl_synthesis_mem
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
abbrev HFld (n:ℕ):=PiLp 2 (fun _:Fin n=>Lp ℂ 2 area)
def lift (n:ℕ):CFld n→L[ℂ]HFld n :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i=>(ContinuousMap.toLp 2 area ℂ).comp (ContinuousLinearMap.proj i))
theorem lift_dense (n:ℕ) : DenseRange (lift n) := by
  let U:=PiLp.continuousLinearEquiv 2 ℂ (fun _:Fin n=>Lp ℂ 2 area)
  have hd : DenseRange (Pi.map (fun _:Fin n=>ContinuousMap.toLp 2 area ℂ)) :=
    DenseRange.piMap (fun _=>ContinuousMap.toLp_denseRange ℂ area ℂ (by norm_num))
  exact U.symm.surjective.denseRange.comp hd U.symm.continuous
theorem hilbert_complete {n:ℕ} {T:Op n} {S:Set ℝ} (hd:Dense (eigenSpan T S : Set (CFld n))) :
    ((eigenSpan T S).map (lift n).toLinearMap).topologicalClosure=⊤ :=
  SetLike.ext' ((lift_dense n).dense_image (lift n).continuous hd).closure_eq
theorem dirac_eigenfunctions_L2_complete :
    ((eigenSpan DO diracFreq).map (lift 2).toLinearMap).topologicalClosure=⊤ :=
  hilbert_complete dirac_uniform_complete
theorem curl_eigenfunctions_L2_complete :
    ((eigenSpan CO curlFreq).map (lift 3).toLinearMap).topologicalClosure=⊤ :=
  hilbert_complete curl_uniform_complete
#print axioms dirac_eigenfunctions_L2_complete
#print axioms curl_eigenfunctions_L2_complete
end AdS4CFT3.OneLoop.S3Synthesis
