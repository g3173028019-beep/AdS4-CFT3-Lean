import AdS4CFT3.DiskQESCovariantPoissonPDE
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Full angular kernel superposition, with the physical parameter derivatives

An integral of pointwise HRT solutions is not automatically an HRT
solution. For a continuous boundary amplitude only the kernel is
differentiated. On a compact sub-band away from the two singular
radial endpoints its flux derivatives are uniformly bounded over the
whole angular integration circle. No angular derivatives of the datum
are needed to form the bulk field.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

def Regular (F : ℝ→ℝ→ℝ) := ∀t∈Ioo (0:ℝ) 1,∀φ:ℝ,
  ContinuousAt (fun q:ℝ×ℝ=>F q.1 q.2) (t,φ)
def average (F : ℝ→ℝ→ℝ) (b : ℝ→ℝ) (t φ : ℝ) := (∫y in -π..π,F t (φ-y)*b y)/(2*π)

theorem compact_derivative {a x c : ℝ} (X : x∈Ioo a c) (F V : ℝ→ℝ→ℝ)
    (FC : ∀u∈Ioo a c,Continuous (F u))
    (VC : ∀u∈Ioo a c,∀y:ℝ,ContinuousAt (fun q:ℝ×ℝ=>V q.1 q.2) (u,y))
    (D : ∀u∈Ioo a c,∀y,HasDerivAt (fun s=>F s y) (V u y) u) :
    HasDerivAt (fun s=>∫y in -π..π,F s y) (∫y in -π..π,V x y) x := by
  let J:=Icc ((a+x)/2) ((x+c)/2); let S:=Icc (-π) π
  let μ:=volume.restrict (Ioc (-π) π)
  have O : -π≤π := by linarith only [pi_pos]
  have JJ : J⊆Ioo a c := Icc_subset_Ioo (by linarith only [X.1]) (by linarith only [X.2])
  have JN : J∈𝓝 x := Icc_mem_nhds (by linarith only [X.1]) (by linarith only [X.2])
  have VJ : ContinuousOn (fun q:ℝ×ℝ=>V q.1 q.2) (J×ˢS) := fun q Q=>(VC q.1 (JJ Q.1) q.2).continuousWithinAt
  obtain ⟨m,H⟩:= (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn VJ
  have Cx : Continuous (V x) := continuous_iff_continuousAt.mpr fun y=>(VC x X y).comp (continuousAt_const.prodMk continuousAt_id)
  have Fint : IntegrableOn (F x) S := (FC x X).continuousOn.integrableOn_compact isCompact_Icc
  have openJ : ∀ᶠ u in 𝓝 x,u∈Ioo a c := mem_of_superset JN JJ
  have G:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=V) (bound:=fun _=>m) JN
    (openJ.mono (fun u U=>(FC u U).aestronglyMeasurable))
    (Fint.mono_set Ioc_subset_Icc_self) Cx.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (-π) π) measurableSet_Ioc] with y Y
        intro u U; exact H (u,y) ⟨U,Ioc_subset_Icc_self Y⟩)
    (by dsimp [μ]; simp) (ae_of_all _ (fun y u U=>D u (JJ U) y))
  simpa only [intervalIntegral.integral_of_le O] using G.2

#print axioms compact_derivative
end AdS4CFT3.DiskQES.ConeKernel
