import AdS4CFT3.S3HilbertResolution
import AdS4CFT3.HilbertDiagonal
/-! # Closed spectral domains of the round three-sphere Dirac and curl operators
We choose an orthonormal basis only *inside* each proved Haar-orthogonal
spectral fiber. No assumed completeness or spectral decomposition appears. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Synthesis
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.MatrixModes AdS4CFT3.OneLoop.S3Skew
open MeasureTheory Complex Submodule
open scoped InnerProductSpace LinearPMap
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
def fIndex {n:ℕ} (T:Op n) (a:ℝ):Set (fiber T a):=Classical.choose (exists_hilbertBasis ℂ (fiber T a))
def inside {n:ℕ} (T:Op n) (a:ℝ):HilbertBasis (fIndex T a) ℂ (fiber T a):=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ (fiber T a)))
abbrev bIndex {n:ℕ} (T:Op n) (S:Set ℝ):=Σa:S,fIndex T a.val
def vec {n:ℕ} (T:Op n) (S:Set ℝ) (i:bIndex T S):HFld n:=(inside T i.1.val i.2).val
def bFreq {n:ℕ} {T:Op n} {S:Set ℝ} (i:bIndex T S):ℝ:=i.1.val
def resolution {n:ℕ} (T:Op n) (S:Set ℝ):=
  IsHilbertSum ℂ (fun a:S=>fiber T a.val) (fun a=>(fiber T a.val).subtypeₗᵢ)
theorem orthonormal_vec {n:ℕ} {T:Op n} {S:Set ℝ} (hr:resolution T S) : Orthonormal ℂ (vec T S) := by
  refine ⟨fun i=>(inside T i.1.val).orthonormal.1 i.2,?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ hh
  by_cases hab:a=b
  · subst b;exact (inside T a.val).orthonormal.2 (fun e=>hh (congrArg (Sigma.mk a) e))
  · exact hr.OrthogonalFamily hab _ _
theorem vec_dense {n:ℕ} {T:Op n} {S:Set ℝ} (hd:Dense (eigenSpan T S:Set (CFld n))) :
    ⊤≤(Submodule.span ℂ (Set.range (vec T S))).topologicalClosure := by
  let K:=Submodule.span ℂ (Set.range (vec T S))
  have hf (a:S) : fiber T a.val ≤ K.topologicalClosure := by
    intro x hx
    let z:fiber T a.val:=⟨x,hx⟩
    have hh:=((fiber T a.val).subtypeL).hasSum ((inside T a.val).hasSum_repr z)
    apply K.isClosed_topologicalClosure.mem_of_tendsto hh
    filter_upwards [] with s
    apply K.le_topologicalClosure;apply K.sum_mem;intro i _
    exact K.smul_mem _ (Submodule.subset_span ⟨⟨a,i⟩,rfl⟩)
  exact (total_fibers hd).trans ((⨆a:S,fiber T a.val).topologicalClosure_minimal (iSup_le hf) K.isClosed_topologicalClosure)
def eigenBasis {n:ℕ} {T:Op n} {S:Set ℝ} (hr:resolution T S) (hd:Dense (eigenSpan T S:Set (CFld n))) :
    HilbertBasis (bIndex T S) ℂ (HFld n):=HilbertBasis.mk (orthonormal_vec hr) (vec_dense hd)
theorem basis_mem {n:ℕ} {T:Op n} {S:Set ℝ} (hr:resolution T S) (hd:Dense (eigenSpan T S:Set (CFld n)))
    (i:bIndex T S) : eigenBasis hr hd i∈fiber T (bFreq i) := by
  rw [show ⇑(eigenBasis hr hd)=vec T S from HilbertBasis.coe_mk ..]
  exact (inside T i.1.val i.2).property
local instance {n:ℕ} (T:Op n) (S:Set ℝ) : DecidableEq (bIndex T S):=Classical.decEq _
def spectralOperator {n:ℕ} {T:Op n} {S:Set ℝ} (hr:resolution T S) (hd:Dense (eigenSpan T S:Set (CFld n))) :
    HFld n→ₗ.[ℂ]HFld n:=HilbertDiagonal.operator (eigenBasis hr hd) bFreq
theorem spectral_selfadjoint {n:ℕ} {T:Op n} {S:Set ℝ} (hr:resolution T S) (hd:Dense (eigenSpan T S:Set (CFld n))) :
    IsSelfAdjoint (spectralOperator hr hd) := HilbertDiagonal.operator_selfAdjoint _ _
theorem spectral_domain {n:ℕ} {T:Op n} {S:Set ℝ} (hr:resolution T S) (hd:Dense (eigenSpan T S:Set (CFld n))) (x:HFld n) :
    x∈(spectralOperator hr hd).domain ↔
      Summable (fun i:bIndex T S=>(bFreq i)^2 * ‖inner ℂ (eigenBasis hr hd i) x‖^2) := by
  unfold spectralOperator
  rw [HilbertDiagonal.mem_operator_domain,memℓp_gen_iff (by norm_num : 0<(2:ENNReal).toReal)]
  simp [HilbertBasis.repr_apply_apply,norm_mul,mul_pow,sq_abs]
abbrev diracSA:=spectralOperator (T:=DO) (S:=diracFreq) dirac_resolution dirac_uniform_complete
abbrev curlSA:=spectralOperator (T:=CO) (S:=curlFreq) curl_resolution curl_uniform_complete
theorem dirac_selfadjoint : IsSelfAdjoint diracSA:= spectral_selfadjoint .. 
theorem curl_selfadjoint : IsSelfAdjoint curlSA:= spectral_selfadjoint ..
/-- Test a round-polynomial derivative against a genuine eigensection. -/
theorem test_identity {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} (hr:realizes T P) (hs:symPoly P)
    {a:ℝ} {u:CFld n} (hu:u∈atFrequency T a) (p:Fin n→MP) :
    inner ℂ (lift n u) (lift n (rp (P p)))=(a:ℂ)*inner ℂ (lift n u) (lift n (rp p)) := by
  obtain ⟨v,rfl,hv⟩:=hu
  have he:rp (P v)=(a:ℂ) • rp v:=by
    funext k;ext q;change restr (P v k) q=(a:ℂ)*rp v k q
    rw [restriction,←hr v q k];exact hv q k
  have hh:=hs v p
  rw [←hilbert_parts,←hilbert_parts,he,map_smul,inner_smul_left,Complex.conj_ofReal] at hh
  exact hh.symm
theorem fiber_test {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} (hr:realizes T P) (hs:symPoly P)
    {a:ℝ} {z:HFld n} (hz:z∈fiber T a) (p:Fin n→MP) :
    inner ℂ z (lift n (rp (P p)))=(a:ℂ)*inner ℂ z (lift n (rp p)) := by
  let d:=lift n (rp (P p))-(a:ℂ) • lift n (rp p)
  have he:d∈(fiber T a)ᗮ := by
    rw [fiber,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,hw,rfl⟩:=hx
      simp only [d,inner_sub_right,inner_smul_right,test_identity hr hs hw p,sub_self]
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
    | smul c x _ hx => simp [inner_smul_left,hx]
  have hh:= (Submodule.mem_orthogonal _ _).mp he z hz
  simpa only [d,inner_sub_right,inner_smul_right,sub_eq_zero] using hh
theorem polynomial_image {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} {S:Set ℝ}
    (hr:realizes T P) (hs:symPoly P) (hd:Dense (eigenSpan T S:Set (CFld n))) (p:Fin n→MP) :
    let A:=spectralOperator (hilbert_resolution hr hs hd) hd
    ∃h:lift n (rp p)∈A.domain,A ⟨lift n (rp p),h⟩=lift n (rp (P p)) := by
  let b:=eigenBasis (hilbert_resolution hr hs hd) hd
  let y:=lift n (rp (P p))
  let x:=lift n (rp p)
  have he (i:bIndex T S) : b.repr y i=(bFreq i:ℂ)*b.repr x i:=by
    rw [b.repr_apply_apply,b.repr_apply_apply]
    exact fiber_test hr hs (basis_mem _ hd i) p
  change ∃h:x∈(HilbertDiagonal.operator b bFreq).domain,HilbertDiagonal.operator b bFreq ⟨x,h⟩=y
  have hm:x∈(HilbertDiagonal.operator b bFreq).domain:=by
    rw [HilbertDiagonal.mem_operator_domain]
    convert (b.repr y).memℓp using 1
    funext i;exact (he i).symm
  refine ⟨hm,b.repr.injective ?_⟩
  ext i;rw [HilbertDiagonal.repr_operator,he];rfl
theorem dirac_polynomial_action (p:Fin 2→MP) :
    ∃h:lift 2 (rp p)∈diracSA.domain,diracSA ⟨lift 2 (rp p),h⟩=lift 2 (rp (pDirac p)) :=
  polynomial_image realized_dirac dirac_symmetric dirac_uniform_complete p
theorem curl_polynomial_action (p:Fin 3→MP) :
    ∃h:lift 3 (rp p)∈curlSA.domain,curlSA ⟨lift 3 (rp p),h⟩=lift 3 (rp (pCurl p)) :=
  polynomial_image realized_curl curl_symmetric curl_uniform_complete p
#print axioms spectral_domain
#print axioms dirac_polynomial_action
#print axioms curl_polynomial_action
#print axioms dirac_selfadjoint
#print axioms curl_selfadjoint
end AdS4CFT3.OneLoop.S3Synthesis
