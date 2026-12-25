import AdS4CFT3.DiskQESAngularInfiniteJacobiEquation
import AdS4CFT3.DiskQESAngularOrthogonalPhaseEnergy

/-!
# Globally measurable representative of the physical infinite response

The physical radial coordinate is the closed interval [0,1].
Extend the summed graph by clamping outside the physical
chart, rather than leaving the sum unconstrained where it
need not converge. The representative is globally continuous,
agrees with the genuine infinite Fourier solution on the
physical chart, and retains all actual interior derivatives
and the sourced Jacobi PDE.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def infinitePhysicalClamp (t : ℝ) := max 0 (min 1 t)

def infiniteClosedGraph (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  infinitePhysicalGraph n α j (infinitePhysicalClamp t) φ

theorem infinite_clamp_mem (t : ℝ):infinitePhysicalClamp t∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem infinite_closed_graph_on_chart (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) {t : ℝ}
    (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    infiniteClosedGraph n α j t φ=infinitePhysicalGraph n α j t φ := by
  unfold infiniteClosedGraph infinitePhysicalClamp
  rw [min_eq_right T.2,max_eq_right T.1]

theorem infinite_closed_graph_measurable {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ι→ℝ):
    Measurable (measuredGraphHeight (infiniteClosedGraph n α j)) := by
  have A:ContinuousOn (positiveInfiniteLeading n α j) infinitePhysicalChart:=
    positive_fourier_response_continuous H α
  have B:Continuous (fun x:ℝ×ℝ=>(infinitePhysicalClamp x.1,x.2)):=by unfold infinitePhysicalClamp;fun_prop
  have C0:∀x:ℝ×ℝ,(infinitePhysicalClamp x.1,x.2)∈infinitePhysicalChart:=fun x=>⟨infinite_clamp_mem x.1,mem_univ _⟩
  exact (A.comp_continuous B C0).measurable

theorem infinite_closed_radial_eq (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (infiniteClosedGraph n α j) t φ=graphRadial (infinitePhysicalGraph n α j) t φ := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact infinite_closed_graph_on_chart n α j (Ioo_subset_Icc_self X) φ

theorem infinite_closed_angular_eq (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphAngular (infiniteClosedGraph n α j) t φ=graphAngular (infinitePhysicalGraph n α j) t φ := by
  unfold graphAngular
  rw [show infiniteClosedGraph n α j t=infinitePhysicalGraph n α j t from
    funext (infinite_closed_graph_on_chart n α j (Ioo_subset_Icc_self T))]

theorem infinite_closed_graph_actual_jets {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ):
    InteriorGraphJets (infiniteClosedGraph n α j) := by
  have G:=infinite_graph_actual_jets H α
  constructor
  · intro t T φ
    apply (G.p0 t T φ).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using
      infinite_closed_graph_on_chart n α j (Ioo_subset_Icc_self X) φ
  · intro t T φ
    apply (G.q0 t T φ).congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>infinite_closed_graph_on_chart n α j (Ioo_subset_Icc_self T) θ
  · intro t T φ
    apply (G.pt t T φ).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using infinite_closed_radial_eq n α j X φ
  · intro t T φ
    apply (G.qt t T φ).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using infinite_closed_angular_eq n α j X φ
  · intro t T φ
    apply (G.pφ t T φ).congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>infinite_closed_radial_eq n α j T θ
  · intro t T φ
    apply (G.qφ t T φ).congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>infinite_closed_angular_eq n α j T θ

theorem infinite_closed_graph_jacobi_equation {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (infiniteClosedGraph n α j) t φ=infiniteAffineForce n α j t φ := by
  rw [←actual_infinite_jacobi_equation H α T φ,jacobi_divergence,jacobi_divergence]
  have R:deriv (fun x=>linearRadial (infiniteClosedGraph n α j) x φ) t=
      deriv (fun x=>linearRadial (infinitePhysicalGraph n α j) x φ) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold linearRadial;rw [infinite_closed_radial_eq n α j X φ]
  have A:linearAngular (infiniteClosedGraph n α j) t=linearAngular (infinitePhysicalGraph n α j) t:=by
    funext x;unfold linearAngular;rw [infinite_closed_angular_eq n α j T x]
  rw [R,A]

#print axioms infinite_closed_graph_measurable
#print axioms infinite_closed_graph_jacobi_equation
end AdS4CFT3.DiskQES.Angular
