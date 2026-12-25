import AdS4CFT3.DiskQESAngularPhysicalStreamCurrentData

/-!
# Continuous functions vanishing AE on the physical disk vanish on the interior chart

The actual measure is the product of the radial
Lebesgue restriction and the full angular circle
restriction. Every interior point has a genuine
positive-measure product neighborhood. Thus a
continuous value nonzero at an interior point would
contradict AE zero. This makes the weak curl-to-
classical step legitimate on the actual chart.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_continuous_disk_ae_zero_interior {f : ℝ×ℝ→ℝ}
    (C : Continuous f) (Z : f=ᵐ[diskMeasure] 0) {x : ℝ×ℝ}
    (T : x.1∈Ioo (0:ℝ) 1) (P : x.2∈Ioo (0:ℝ) (2*π)):
    f x=0 := by
  by_contra N
  have S:∀ᶠy in 𝓝 x,f y≠0:=C.continuousAt.tendsto.eventually
    ((isClosed_singleton (x:=(0:ℝ))).isOpen_compl.mem_nhds N)
  have V:∀ᶠy:ℝ×ℝ in 𝓝 x,y.1∈Ioo (0:ℝ) 1 ∧ y.2∈Ioo (0:ℝ) (2*π):=
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨T,P⟩)
  obtain ⟨r,R,L⟩:=Metric.mem_nhds_iff.mp (S.and V)
  let a:=x.1-r/2
  let b:=x.1+r/2
  let c:=x.2-r/2
  let d:=x.2+r/2
  have A:x.1∈Ioo a b:=by unfold a b;exact ⟨by linarith only [R],by linarith only [R]⟩
  have B:x.2∈Ioo c d:=by unfold c d;exact ⟨by linarith only [R],by linarith only [R]⟩
  have W:∀y∈Ioo a b×ˢ Ioo c d,y∈ball x r:=by
    intro y Y
    have A0:x.1-r/2<y.1:=Y.1.1
    have B0:y.1<x.1+r/2:=Y.1.2
    have C0:x.2-r/2<y.2:=Y.2.1
    have D0:y.2<x.2+r/2:=Y.2.2
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨(abs_lt.mpr ⟨by linarith only [A0,R],by linarith only [B0,R]⟩),
      (abs_lt.mpr ⟨by linarith only [C0,R],by linarith only [D0,R]⟩)⟩
  have U:Ioo a b×ˢ Ioo c d⊆{y:ℝ×ℝ | ¬f y=0}:=fun y Y=>(L (W y Y)).1
  have E:=measure_mono_null U (ae_iff.mp Z)
  have S0:Ioo a b⊆Ioo (0:ℝ) 1:=by
    intro t X
    exact (L (W (t,x.2) ⟨X,B⟩)).2.1
  have S1:Ioo c d⊆Ioc (0:ℝ) (2*π):=by
    intro φ X
    exact Ioo_subset_Ioc_self ((L (W (x.1,φ) ⟨A,X⟩)).2.2)
  change (RadialChartMeasure.prod fullCircleVolume) (Ioo a b×ˢ Ioo c d)=0 at E
  rw [Measure.prod_prod] at E
  have R0:RadialChartMeasure (Ioo a b)=ENNReal.ofReal r:=by
    unfold RadialChartMeasure a b
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left S0,Real.volume_Ioo]
    congr 1
    unfold a b
    ring
  have R1:fullCircleVolume (Ioo c d)=ENNReal.ofReal r:=by
    unfold fullCircleVolume c d
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left S1,Real.volume_Ioo]
    congr 1
    unfold c d
    ring
  rw [R0,R1] at E
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr R).ne' (ENNReal.ofReal_pos.mpr R).ne') E

#print axioms actual_continuous_disk_ae_zero_interior
end AdS4CFT3.DiskQES.Angular
