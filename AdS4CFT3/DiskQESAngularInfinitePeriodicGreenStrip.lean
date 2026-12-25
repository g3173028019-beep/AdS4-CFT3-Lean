import AdS4CFT3.DiskQESAngularInfiniteCompactGreenMeasure

/-!
# Actual compact physical Green identity for an arbitrary periodic trial

The independently integrated radial and angular physical
current work combine, by Fubini and the genuine infinite
Jacobi equation, into the full quadratic cross term plus
true affine source work on the compact disk strip. There
is no angular boundary work for periodic admissible tests;
the result is precisely the difference of actual radial
edge works. This is a two-dimensional physical identity
on the real weighted chart, not a formal spectral pairing.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def infiniteGreenDensity (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (g : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=
  fullCross (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j)) (measuredGraphR g) (measuredGraphA g) x+infiniteClosedForce n α j x*measuredGraphHeight g x

theorem infinite_green_density_integrable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):Integrable (infiniteGreenDensity n α j g) diskMeasure := by
  have P:=infinite_closed_graph_physical H α O
  exact (full_cross_integrable P.measuredR P.measuredA G.measuredR G.measuredA P.finiteQuad G.finiteQuad).add
    (infinite_affine_source_integrable H α G)

theorem infinite_compact_radial_green_integral {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    (∫x,infiniteRadialWeakDensity n α j g x.1 x.2 ∂compactGreenMeasure r s)=
      radialWeakBoundaryWork (infiniteClosedGraph n α j) g s-radialWeakBoundaryWork (infiniteClosedGraph n α j) g r := by
  let h:=infiniteClosedGraph n α j
  have I:Integrable (fun x=>infiniteRadialWeakDensity n α j g x.1 x.2) (compactGreenMeasure r s):=
    (infinite_compact_green_integrability H α O G R RS S).1
  unfold compactGreenMeasure at I ⊢
  rw [integral_prod_symm _ I]
  have E:(fun φ=>∫t in Ioc r s,infiniteRadialWeakDensity n α j g t φ)=
    fun φ=>linearRadial h s φ*g s φ-linearRadial h r φ*g r φ:=by
    funext φ;rw [←intervalIntegral.integral_of_le RS.le]
    exact infinite_compact_radial_green_slice H α G R RS S φ
  rw [E]
  have T0:r∈Ioo (0:ℝ) 1:=⟨R,RS.trans S⟩
  have T1:s∈Ioo (0:ℝ) 1:=⟨R.trans RS,S⟩
  have J:=infinite_closed_graph_actual_jets H α
  have C (t : ℝ) (T : t∈Ioo (0:ℝ) 1):Continuous (fun φ=>linearRadial h t φ*g t φ):=by
    have A:Continuous (graphRadial h t):=continuous_iff_continuousAt.mpr (fun φ=>(J.pφ t T φ).continuousAt)
    have B:Continuous (g t):=continuous_iff_continuousAt.mpr (fun φ=>(G.jets.q0 t T φ).continuousAt)
    unfold linearRadial
    exact (A.const_mul _).mul B
  unfold radialWeakBoundaryWork
  rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π),intervalIntegral.integral_sub ((C s T1).intervalIntegrable 0 (2*π)) ((C r T0).intervalIntegrable 0 (2*π))]

theorem infinite_compact_angular_green_integral {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    (∫x,infiniteAngularWeakDensity n α j g x.1 x.2 ∂compactGreenMeasure r s)=0 := by
  have I:Integrable (fun x=>infiniteAngularWeakDensity n α j g x.1 x.2) (compactGreenMeasure r s):=
    (infinite_compact_green_integrability H α O G R RS S).2
  unfold compactGreenMeasure at I ⊢
  rw [integral_prod _ I]
  have E:(fun t=>∫φ in Ioc (0:ℝ) (2*π),infiniteAngularWeakDensity n α j g t φ)=ᵐ[volume.restrict (Ioc r s)] fun _=>0:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t X
    rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
    exact infinite_compact_angular_green_slice H α G Q ⟨R.trans X.1,X.2.trans_lt S⟩
  rw [integral_congr_ae E];simp

theorem infinite_periodic_compact_green_identity {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    (∫x,infiniteGreenDensity n α j g x ∂compactGreenMeasure r s)=
      radialWeakBoundaryWork (infiniteClosedGraph n α j) g s-radialWeakBoundaryWork (infiniteClosedGraph n α j) g r := by
  have I:=infinite_compact_green_integrability H α O G R RS S
  have E:infiniteGreenDensity n α j g=ᵐ[compactGreenMeasure r s] fun x=>
    infiniteRadialWeakDensity n α j g x.1 x.2+infiniteAngularWeakDensity n α j g x.1 x.2:=by
    filter_upwards [compact_green_ae_radial (r:=r) (s:=s)] with x X
    have T:x.1∈Ioo (0:ℝ) 1:=⟨R.trans X.1,X.2.trans_lt S⟩
    have F:=actual_infinite_current_derivative_sum H α T x.2
    have K:=infinite_closed_force_on_chart n α j (Ioo_subset_Icc_self T) x.2
    unfold infiniteGreenDensity fullCross crossDensity infiniteRadialWeakDensity infiniteAngularWeakDensity
      measuredGraphR measuredGraphA measuredGraphHeight linearRadial linearAngular
    change _+infiniteClosedForce n α j (x.1,x.2)*_= _
    rw [K,←F];ring
  rw [integral_congr_ae E,integral_add I.1 I.2,infinite_compact_radial_green_integral H α O G R RS S,
    infinite_compact_angular_green_integral H α O G Q R RS S,add_zero]

#print axioms infinite_periodic_compact_green_identity
end AdS4CFT3.DiskQES.Angular
