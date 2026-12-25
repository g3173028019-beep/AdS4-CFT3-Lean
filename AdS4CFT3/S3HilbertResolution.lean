import AdS4CFT3.S3EigenDense
import Mathlib.Analysis.InnerProductSpace.l2Space
/-! # Orthogonal Hilbert resolution into actual geometric eigenspaces
Unlike an algebraic direct sum, the fibers here are closed in the true L² norm.
Orthogonality is proved from the geometric Haar integration-by-parts identities. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Synthesis
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.MatrixModes AdS4CFT3.OneLoop.S3Skew
open MeasureTheory Complex Submodule
open scoped InnerProductSpace
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
def rp {n:ℕ} (p:Fin n→MP):CFld n:=fun i=>restr (p i)
theorem hilbert_parts {n:ℕ} (p w:Fin n→MP) : inner ℂ (lift n (rp p)) (lift n (rp w))=parts p w := by
  rw [PiLp.inner_apply];rfl
def realizes {n:ℕ} (T:Op n) (P:(Fin n→MP)→Fin n→MP) :=
  ∀p:Fin n→MP,∀q:S3,∀k,T (fun j=>ambient (p j)) q.val k=ambient (P p k) q.val
def symPoly {n:ℕ} (P:(Fin n→MP)→Fin n→MP) := ∀p w,parts (P p) w=parts p (P w)
theorem realized_dirac : realizes DO pDirac :=
  fun p q k=>congrFun (geometric_dirac_polynomial p (mem_sphere_zero_iff_norm.mp q.property)) k
theorem realized_curl : realizes CO pCurl :=
  fun p q k=>congrFun (geometric_curl_polynomial p (mem_sphere_zero_iff_norm.mp q.property)) k
private theorem eigen_poly {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} (h:realizes T P)
    {a:ℝ} {p:Fin n→MP} (e:∀q:S3,∀k,T (fun j=>ambient (p j)) q.val k=(a:ℂ)*rp p k q) :
    rp (P p)=(a:ℂ) • rp p := by
  funext k;ext q;change restr (P p k) q=(a:ℂ)*rp p k q
  rw [restriction,←h p q k];exact e q k
theorem separate {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} (hr:realizes T P) (hs:symPoly P)
    {a b:ℝ} (hne:a≠b) {u v:CFld n} (hu:u∈atFrequency T a) (hv:v∈atFrequency T b) :
    inner ℂ (lift n u) (lift n v)=0 := by
  obtain ⟨p,rfl,hp⟩:=hu;obtain ⟨w,rfl,hw⟩:=hv
  have H:=hs p w
  rw [←hilbert_parts,←hilbert_parts,eigen_poly hr hp,eigen_poly hr hw,map_smul,map_smul,
    inner_smul_left,inner_smul_right] at H
  simp only [Complex.conj_ofReal] at H
  apply (mul_eq_zero.mp (show ((a:ℂ)-b)*inner ℂ (lift n (rp p)) (lift n (rp w))=0 by
    rw [sub_mul,sub_eq_zero];exact H)).resolve_left
  exact sub_ne_zero.mpr (fun e=>hne (Complex.ofReal_injective e))
def fiber {n:ℕ} (T:Op n) (a:ℝ):Submodule ℂ (HFld n) :=
  (Submodule.span ℂ (lift n '' atFrequency T a)).topologicalClosure
instance fiber_complete {n:ℕ} (T:Op n) (a:ℝ):CompleteSpace (fiber T a) :=
  (Submodule.span ℂ (lift n '' atFrequency T a)).isClosed_topologicalClosure.completeSpace_coe
theorem orthogonal_fibers {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} (hr:realizes T P)
    (hs:symPoly P) {a b:ℝ} (hne:a≠b) : fiber T a ⟂ fiber T b := by
  unfold fiber
  rw [Submodule.isOrtho_iff_le,Submodule.orthogonal_closure]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
  apply Submodule.isOrtho_span.mpr
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact separate hr hs hne hu hv
theorem total_fibers {n:ℕ} {T:Op n} {S:Set ℝ} (hd:Dense (eigenSpan T S:Set (CFld n))) :
    ⊤ ≤ (⨆a:S,fiber T a.val).topologicalClosure := by
  have he : (eigenSpan T S).map (lift n).toLinearMap ≤ ⨆a:S,fiber T a.val := by
    rw [eigenSpan,Submodule.map_span];apply Submodule.span_le.mpr
    rintro _ ⟨u,⟨a,ha,hu⟩,rfl⟩
    exact le_iSup (fun b:S=>fiber T b.val) ⟨a,ha⟩ <|
      (Submodule.span ℂ _).le_topologicalClosure <| Submodule.subset_span ⟨u,hu,rfl⟩
  rw [←hilbert_complete hd]
  exact Submodule.topologicalClosure_mono he
theorem hilbert_resolution {n:ℕ} {T:Op n} {P:(Fin n→MP)→Fin n→MP} {S:Set ℝ}
    (hr:realizes T P) (hs:symPoly P) (hd:Dense (eigenSpan T S:Set (CFld n))) :
    IsHilbertSum ℂ (fun a:S=>fiber T a.val) (fun a=>(fiber T a.val).subtypeₗᵢ) := by
  apply IsHilbertSum.mkInternal _ _ (total_fibers hd)
  apply OrthogonalFamily.of_pairwise
  exact fun a b h=>orthogonal_fibers hr hs (fun e=>h (Subtype.ext e))
theorem dirac_resolution : IsHilbertSum ℂ (fun a:diracFreq=>fiber DO a.val)
    (fun a=>(fiber DO a.val).subtypeₗᵢ) :=
  hilbert_resolution realized_dirac dirac_symmetric dirac_uniform_complete
theorem curl_resolution : IsHilbertSum ℂ (fun a:curlFreq=>fiber CO a.val)
    (fun a=>(fiber CO a.val).subtypeₗᵢ) :=
  hilbert_resolution realized_curl curl_symmetric curl_uniform_complete
#print axioms dirac_resolution
#print axioms curl_resolution
end AdS4CFT3.OneLoop.S3Synthesis
