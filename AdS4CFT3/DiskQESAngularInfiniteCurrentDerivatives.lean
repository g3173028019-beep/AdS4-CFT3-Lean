import AdS4CFT3.DiskQESAngularInfiniteFirstJetContinuity
import AdS4CFT3.DiskQESAngularPeriodicWeakBoundaryFlux

/-!
# Actual continuous Jacobi current derivatives of the infinite physical graph

In the genuine weighted polar chart the radial current
derivative is p′h_t+p h_tt and the angular current
derivative is w h_φφ. For the infinite physical response
these are the actual derivatives, not formal series. The
verified locally uniform derivative series are jointly
continuous on every compact radial strip, so both current
derivatives are too. This supplies the genuine compact
calculus side of the all-periodic-test weak Green identity.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT
variable {ι : Type*}

def infiniteJacobiRadialD (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  -2/t^3*infiniteModeR n α j t φ+radialWeight t*infiniteModeRR n α j t φ

def infiniteJacobiAngularD (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  angularWeight t*infiniteModeAA n α j t φ

theorem infinite_closed_current_radial_derivative {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun x=>linearRadial (infiniteClosedGraph n α j) x φ) (infiniteJacobiRadialD n α j t φ) t := by
  have D:=positive_infinite_jet_identities H α T φ
  unfold infiniteJacobiRadialD
  apply ((jacobi_radial_weight_d T).fun_mul D.radialRadial).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  unfold linearRadial
  rw [infinite_closed_radial_eq n α j X φ,infinite_radial_graph_eq H α X φ]
  rfl

theorem infinite_closed_current_angular_derivative {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (linearAngular (infiniteClosedGraph n α j) t) (infiniteJacobiAngularD n α j t φ) φ := by
  unfold infiniteJacobiAngularD
  apply ((positive_infinite_jet_identities H α T φ).angularAngular.const_mul (angularWeight t)).congr_of_eventuallyEq
  exact Eventually.of_forall fun θ=>by unfold linearAngular;rw [infinite_closed_angular_eq n α j T θ,infinite_angular_graph_eq H α T θ]

theorem actual_infinite_current_derivative_sum {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    infiniteJacobiRadialD n α j t φ+infiniteJacobiAngularD n α j t φ=infiniteAffineForce n α j t φ := by
  have A:=infinite_closed_graph_jacobi_equation H α T φ
  rw [jacobi_divergence,(infinite_closed_current_radial_derivative H α T φ).deriv,
    (infinite_closed_current_angular_derivative H α T φ).deriv] at A
  exact A

theorem actual_infinite_current_derivatives_continuous_on_strip {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {b c d : ℝ}
    (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1):
    ContinuousOn (fun x:ℝ×ℝ=>infiniteJacobiRadialD n α j x.1 x.2) (Icc b c ×ˢ univ) ∧
    ContinuousOn (fun x:ℝ×ℝ=>infiniteJacobiAngularD n α j x.1 x.2) (Icc b c ×ˢ univ) := by
  have Z:∀x:ℝ×ℝ,x∈Icc b c ×ˢ univ→x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨B.trans_le X.1.1,X.1.2.trans_lt (CD.trans D)⟩
  have ⟨R,_,AA⟩:=actual_infinite_first_angular_jets_continuous_on_strip H α B BC CD D
  have RR:=actual_infinite_second_radial_continuous_on_strip H α B BC CD D
  have P:ContinuousOn (fun x:ℝ×ℝ=>radialWeight x.1) (Icc b c ×ˢ univ):=fun x X=>
    (((jacobi_radial_weight_d (Z x X)).continuousAt).comp continuous_fst.continuousAt).continuousWithinAt
  have W:ContinuousOn (fun x:ℝ×ℝ=>angularWeight x.1) (Icc b c ×ˢ univ):=by
    intro x X
    have T:=Z x X
    have C0:ContinuousAt angularWeight x.1:=by unfold angularWeight ang;fun_prop
      (disch:=exact (mul_pos (sq_pos_of_pos T.1) (Renyi.Disk.gap T.1.le T.2)).ne')
    exact (C0.comp continuous_fst.continuousAt).continuousWithinAt
  have V:ContinuousOn (fun x:ℝ×ℝ=> -2/x.1^3) (Icc b c ×ˢ univ):=by
    intro x X
    have T:=Z x X
    have C0:ContinuousAt (fun y:ℝ=> -2/y^3) x.1:=by fun_prop (disch:=exact pow_ne_zero _ T.1.ne')
    exact (C0.comp continuous_fst.continuousAt).continuousWithinAt
  exact ⟨(V.mul R).add (P.mul RR),W.mul AA⟩

#print axioms actual_infinite_current_derivative_sum
#print axioms actual_infinite_current_derivatives_continuous_on_strip
end AdS4CFT3.DiskQES.Angular
