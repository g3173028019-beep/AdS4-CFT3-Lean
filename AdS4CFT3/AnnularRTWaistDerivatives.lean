import AdS4CFT3.AnnularRTFiniteAction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiability of the actual on-shell action and boundary width

The regular angular chart is smooth in the waist parameter even at its
two angular endpoints. A local compact waist neighborhood gives an
honest uniform majorant for its partial derivative. This justifies
differentiating the finite action and width under their integrals before
identifying the Hamilton–Jacobi coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace AdS4CFT3.AnnularRT

def paramSlope (F : ℝ→ℝ→ℝ) (a s : ℝ) := (fderiv ℝ (fun p:ℝ×ℝ=>F p.1 p.2) (a,s)) (1,0)
def WaistRegular (F : ℝ→ℝ→ℝ) : Prop := ∀(a : ℝ),a∈Ioo (0:ℝ) 1→∀s:ℝ,ContDiffAt ℝ 1 (fun p:ℝ×ℝ=>F p.1 p.2) (a,s)

theorem waist_partial {F : ℝ→ℝ→ℝ} (C : WaistRegular F) {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : ℝ) :
    HasDerivAt (fun x=>F x s) (paramSlope F a s) a := by
  let G := fun z:ℝ×ℝ=>F z.1 z.2
  have D : DifferentiableAt ℝ G (a,s) := (C a A s).differentiableAt one_ne_zero
  have H := D.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a s))
  simpa only [G,Function.comp_def,paramSlope] using H

theorem waist_partial_cont {F : ℝ→ℝ→ℝ} (C : WaistRegular F) {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : ℝ) :
    ContinuousAt (fun p:ℝ×ℝ=>paramSlope F p.1 p.2) (a,s) :=
  ((C a A s).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem waist_integral_partial {F : ℝ→ℝ→ℝ} (C : WaistRegular F) {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun x=>∫s in 0..π/2,F x s) (∫s in 0..π/2,paramSlope F a s) a := by
  let K := Icc (a/2) ((a+1)/2)
  have K1 : K⊆Ioo (0:ℝ) 1 := Icc_subset_Ioo (by linarith only [A.1]) (by linarith only [A.2])
  have KN : K∈𝓝 a := Icc_mem_nhds (by linarith only [A.1]) (by linarith only [A.2])
  let T := Icc (0:ℝ) (π/2)
  let μ := volume.restrict (Ioc (0:ℝ) (π/2))
  have O : (0:ℝ)≤π/2 := by positivity
  have C1 : ContinuousOn (fun p:ℝ×ℝ=>paramSlope F p.1 p.2) (K×ˢT) := fun p hp=>(waist_partial_cont C (K1 hp.1) p.2).continuousWithinAt
  obtain ⟨B,Bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn C1
  have Fcont (x : ℝ) (X : x∈Ioo (0:ℝ) 1) : Continuous (F x) := by
    apply continuous_iff_continuousAt.mpr; intro y; exact (C x X y).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have Dcont : Continuous (paramSlope F a) := by
    apply continuous_iff_continuousAt.mpr; intro y; exact (waist_partial_cont C A y).comp (continuousAt_const.prodMk continuousAt_id)
  have E : ∀ᶠ x in 𝓝 a,x∈Ioo (0:ℝ) 1 := mem_of_superset KN K1
  have FI : IntegrableOn (F a) (Icc 0 (π/2)) volume := (Fcont a A).continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=π/2))
  have J := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=paramSlope F) (μ:=μ) (bound:=fun _=>B) KN
    (E.mono (fun x X=>(Fcont x X).aestronglyMeasurable))
    (FI.mono_set Ioc_subset_Icc_self) Dcont.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) (π/2)) measurableSet_Ioc] with s S
        intro x X; exact Bd (x,s) ⟨X,Ioc_subset_Icc_self S⟩)
    (by dsimp [μ]; simp) (.of_forall fun s x X=>waist_partial C (K1 X) s)
  simpa only [intervalIntegral.integral_of_le O] using J.2

theorem waist_speed_regular : WaistRegular waistSpeed := by
  intro a A s
  have g := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have b := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  have n := ang_pos A
  have d := mul_pos (sqrt_pos.mpr g) (sqrt_pos.mpr b)
  unfold waistSpeed gapA gapB ang at *
  fun_prop (disch:=first|assumption|positivity|exact g.ne'|exact b.ne'|exact n.ne'|exact d.ne')

theorem finite_surface_regular : WaistRegular finiteSurface := by
  intro a A s
  have g := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have b := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  have d := mul_pos (mul_pos A.1 (sqrt_pos.mpr b)) (add_pos (sqrt_pos.mpr g) (sqrt_pos.mpr b))
  unfold finiteSurface gapA gapB ang at *
  fun_prop (disch:=first|assumption|positivity|exact g.ne'|exact b.ne'|exact d.ne')

theorem width_waist_derivative {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    HasDerivAt halfWidth (∫s in 0..π/2,paramSlope waistSpeed a s) a := waist_integral_partial waist_speed_regular A

theorem action_waist_derivative {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    HasDerivAt finiteHalfArea (∫s in 0..π/2,paramSlope finiteSurface a s) a := waist_integral_partial finite_surface_regular A

#print axioms action_waist_derivative
end AdS4CFT3.AnnularRT
