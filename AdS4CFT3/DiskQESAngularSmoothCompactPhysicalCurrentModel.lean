import AdS4CFT3.DiskQESAngularSmoothCompactCurrentL2

/-!
# Actual compact physical current contract from an arbitrary smooth compact chart graph
A C² periodic graph supported strictly inside the radial
chart provides both genuine nonlinear physical momenta,
true indicated partial derivatives, jointly continuous
divergence, actual enlarged-strip support, periodic
angular momentum and actual measured L² work/source
classes. Thus the actual all-periodic-test Green identity
can be applied to these real chart surfaces without
inventing current or regularity hypotheses.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem smooth_compact_physical_current_model {ψ : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 2 ψ) (P : CirclePeriodicGraph (compactChartGraph ψ))
    {a₀ b₀ a b : ℝ} (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (K : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→ψ x=0):
    CompactPhysicalCurrentData a b (smoothCompactRadialCurrent ψ) (smoothCompactAngularCurrent ψ) := by
  have A0:0<a₀:=A.trans L
  have B0:b₀<1:=R.trans B
  have E:∀t∉Ioo a b,t∉Icc a₀ b₀:=fun t X Y=>X ⟨L.trans_le Y.1,Y.2.trans_lt R⟩
  refine ⟨A,O,B,smooth_compact_current_radial_differentiable C A0 B0 K,
    smooth_compact_current_angular_differentiable C A0 B0 K,
    smooth_compact_radial_current_div_continuous C A0 B0 K,
    smooth_compact_angular_current_div_continuous C A0 B0 K,
    smooth_compact_angular_current_periodic C P,?_,?_,?_,?_,
    smooth_compact_weighted_radial_current_memLp C P A0 B0 K,
    smooth_compact_weighted_angular_current_memLp C P A0 B0 K,
    smooth_compact_radial_div_memLp C A0 B0 K,smooth_compact_angular_div_memLp C A0 B0 K⟩
  · intro t T φ
    exact (smooth_compact_momenta_outside_support C K (x:=(t,φ)) (E t T)).1
  · intro t T φ
    exact (smooth_compact_momenta_outside_support C K (x:=(t,φ)) (E t T)).2
  · intro x X
    exact smooth_compact_radial_current_div_outside C K (E x.1 X)
  · intro x X
    exact smooth_compact_angular_current_div_outside C K (E x.1 X)

#print axioms smooth_compact_physical_current_model
end AdS4CFT3.DiskQES.Angular
