import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Differentiating twice under a finite law through a compact parameter
The compact set controls all source derivatives uniformly, even if the original
eigenvalue coordinates have unbounded support. -/
noncomputable section
namespace AdS4CFT3.CompactParameter
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
def D (f:ℝ×V→ℝ) (x:ℝ×V) := (fderiv ℝ f x) (1,0)
lemma D_smooth {f:ℝ×V→ℝ} (hf:ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
lemma slice {f:ℝ×V→ℝ} (hf:ContDiff ℝ ∞ f) (v:V) (s:ℝ) :
    HasDerivAt (fun t=>f (t,v)) (D f (s,v)) s :=
  ((hf.differentiable (by simp) (s,v)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s v))

lemma compact_bound {K:Set V} (hK:IsCompact K) {f:ℝ×V→ℝ} (hf:Continuous f) (t:ℝ) :
    ∃C:ℝ,∀ s∈Icc (t-1) (t+1),∀ u∈K, ‖f (s,u)‖≤C := by
  obtain ⟨C,hC⟩:=(isCompact_Icc.prod hK).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,fun _ hs _ hu=>hC _ ⟨hs,hu⟩⟩

lemma deriv_under {K:Set V} (hK:IsCompact K) {q:Ω→V} (hq:Measurable q)
    (hqK:∀x,q x∈K) {f:ℝ×V→ℝ} (hf:ContDiff ℝ ∞ f) (s:ℝ) :
    HasDerivAt (fun t=>∫x,f (t,q x) ∂μ) (∫x,D f (s,q x) ∂μ) s := by
  obtain ⟨C,hC⟩:=compact_bound hK hf.continuous s
  obtain ⟨B,hB⟩:=compact_bound hK (D_smooth hf).continuous s
  have hmid:s∈Icc (s-1) (s+1) := ⟨by linarith,by linarith⟩
  have hm (g:ℝ×V→ℝ) (hg:Continuous g) (t:ℝ) : AEStronglyMeasurable (fun x=>g (t,q x)) μ :=
    (hg.measurable.comp (measurable_const.prodMk hq)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith : s-1<s) (by linarith : s<s+1))
    (.of_forall fun t=>hm f hf.continuous t)
    ((integrable_const (μ:=μ) C).mono' (hm f hf.continuous s) (.of_forall fun x=>hC s hmid (q x) (hqK x)))
    (hm (D f) (D_smooth hf).continuous s)
    (.of_forall fun x t ht=>hB t ht (q x) (hqK x))
    (integrable_const (μ:=μ) B) (.of_forall fun x t _=>slice hf (q x) t)).2

lemma second {K:Set V} (hK:IsCompact K) {q:Ω→V} (hq:Measurable q) (hqK:∀x,q x∈K)
    {f:ℝ×V→ℝ} (hf:ContDiff ℝ ∞ f) (s:ℝ) :
    iteratedDeriv 2 (fun t=>∫x,f (t,q x) ∂μ) s=∫x,iteratedDeriv 2 (fun t=>f (t,q x)) s ∂μ := by
  have hleft : deriv (fun t=>∫x,f (t,q x) ∂μ)=(fun t=>∫x,D f (t,q x) ∂μ) := funext fun t=>(deriv_under hK hq hqK hf t).deriv
  have hright (u:V):deriv (fun t=>f (t,u))=fun t=>D f (t,u) := funext fun t=>(slice hf u t).deriv
  simp only [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one,hleft,hright]
  rw [(deriv_under hK hq hqK (D_smooth hf) s).deriv]
  apply integral_congr_ae;exact .of_forall fun x=>(slice (D_smooth hf) (q x) s).deriv.symm

end AdS4CFT3.CompactParameter
