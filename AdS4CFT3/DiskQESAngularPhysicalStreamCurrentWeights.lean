import AdS4CFT3.DiskQESAngularPhysicalStreamCurrentCore

/-!
# Genuine weighted L² and bounded scaled current for compact stream tests
The actual stream current divided by the square root
physical radial/angular weight has compact-interior
continuous representatives: the weights are smooth
positive on the chart and zero outside support collars
is harmless. This supplies true L² current components
and actual bounded scaled norms on the measured disk,
not a purely formal divergence-free test.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def compactStreamWeightedR (ψ : ℝ×ℝ→ℝ):ℝ×ℝ→ℝ:=
  compactPhysicalInteriorExtension (fun x=>compactStreamRadialCurrent ψ x.1 x.2/sqrt (radialWeight x.1))

def compactStreamWeightedA (ψ : ℝ×ℝ→ℝ):ℝ×ℝ→ℝ:=
  compactPhysicalInteriorExtension (fun x=>compactStreamAngularCurrent ψ x.1 x.2/sqrt (angularWeight x.1))

theorem actual_compact_stream_weighted_contDiff {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ContDiff ℝ 1 (compactStreamWeightedR ψ) ∧ ContDiff ℝ 1 (compactStreamWeightedA ψ) := by
  obtain ⟨R,T⟩:=smooth_compact_chart_partials_contDiff C
  refine ⟨?_,?_⟩
  · apply compact_physical_interior_extension_contDiff A B
    · intro x X
      have P:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>radialWeight y.1) x:=by
        unfold radialWeight ang
        fun_prop (disch:=exact pow_ne_zero _ X.1.ne')
      have G:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
      exact T.contDiffAt.div (P.sqrt G.ne') (sqrt_pos.mpr G).ne'
    · intro x X Y
      rw [(actual_compact_stream_fields_support C S Y).1,zero_div]
  · apply compact_physical_interior_extension_contDiff A B
    · intro x X
      have P:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>angularWeight y.1) x:=by
        unfold angularWeight ang
        fun_prop (disch:=exact (mul_pos (sq_pos_of_pos X.1) (ang_pos X)).ne')
      have G:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
      exact R.contDiffAt.neg.div (P.sqrt G.ne') (sqrt_pos.mpr G).ne'
    · intro x X Y
      rw [(actual_compact_stream_fields_support C S Y).2,zero_div]

theorem actual_compact_stream_weighted_support {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (X : x.1∉Icc a b):
    compactStreamWeightedR ψ x=0 ∧ compactStreamWeightedA ψ x=0 := by
  refine ⟨?_,?_⟩
  · exact compact_physical_interior_extension_support
      (f:=fun x=>compactStreamRadialCurrent ψ x.1 x.2/sqrt (radialWeight x.1))
      (a:=a) (b:=b) (fun y _ Y=>by rw [(actual_compact_stream_fields_support C S Y).1,zero_div]) X
  · exact compact_physical_interior_extension_support
      (f:=fun x=>compactStreamAngularCurrent ψ x.1 x.2/sqrt (angularWeight x.1))
      (a:=a) (b:=b) (fun y _ Y=>by rw [(actual_compact_stream_fields_support C S Y).2,zero_div]) X

theorem actual_compact_stream_weighted_representatives (ψ : ℝ×ℝ→ℝ):
    compactStreamWeightedR ψ=ᵐ[diskMeasure] (fun x=>compactStreamRadialCurrent ψ x.1 x.2/sqrt (radialWeight x.1)) ∧
    compactStreamWeightedA ψ=ᵐ[diskMeasure] (fun x=>compactStreamAngularCurrent ψ x.1 x.2/sqrt (angularWeight x.1)) := by
  constructor <;> filter_upwards [ae_actual_depth] with x X
  · unfold compactStreamWeightedR compactPhysicalInteriorExtension
    rw [if_pos X]
  · unfold compactStreamWeightedA compactPhysicalInteriorExtension
    rw [if_pos X]

theorem actual_compact_stream_weighted_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    MemLp (fun x:ℝ×ℝ=>compactStreamRadialCurrent ψ x.1 x.2/sqrt (radialWeight x.1)) 2 diskMeasure ∧
    MemLp (fun x:ℝ×ℝ=>compactStreamAngularCurrent ψ x.1 x.2/sqrt (angularWeight x.1)) 2 diskMeasure := by
  obtain ⟨R,T⟩:=actual_compact_stream_weighted_contDiff C A B S
  obtain ⟨U,V⟩:=actual_compact_stream_weighted_representatives ψ
  exact ⟨(actual_compact_chart_continuous_support_memLp R.continuous
      (fun x X=>(actual_compact_stream_weighted_support C S X).1)).ae_eq U,
    (actual_compact_chart_continuous_support_memLp T.continuous
      (fun x X=>(actual_compact_stream_weighted_support C S X).2)).ae_eq V⟩

#print axioms actual_compact_stream_weighted_memLp
end AdS4CFT3.DiskQES.Angular
