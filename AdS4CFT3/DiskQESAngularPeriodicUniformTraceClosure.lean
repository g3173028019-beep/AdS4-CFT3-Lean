import AdS4CFT3.DiskQESAngularPeriodicWeakStateFeedback
import AdS4CFT3.DiskQESAngularStateForceDirectPhysicalCutoff
import AdS4CFT3.DiskQESAngularInfiniteCubicDirectPhysicalCutoff
import AdS4CFT3.DiskQESAngularDerivedSourceAngularRegularity

/-!
# True uniform measured UV trace is linear in the complete periodic shape
A periodic physical energy vector has the direct-cutoff
trace property if its actual canonical L² height admits
a measured uniform t sqrt(t) representative. The property
is closed under real addition and scale by the actual
height operator's bounded linearity. Genuine physical
leading graphs, full L² state adjoint responses, and
angular-regular geometric cubic correction all have this
property. This is the direct physical-z finite entropy
bridge for their true perturbative state-feedback sum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def PeriodicUniformWeakTrace {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P) : Prop :=
  ∃g:ℝ×ℝ→ℝ,Measurable g ∧ g=ᵐ[diskMeasure] (periodicHeightOperator H P u:DiskGradientL2) ∧
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤C*t*sqrt t

theorem periodic_uniform_weak_trace_add {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {u v : periodicPhysicalClosure H P} (U : PeriodicUniformWeakTrace H P u) (V : PeriodicUniformWeakTrace H P v):
    PeriodicUniformWeakTrace H P (u+v) := by
  obtain ⟨f,F,FE,C,C0,CF⟩:=U
  obtain ⟨g,G,GE,D,D0,DG⟩:=V
  refine ⟨fun x=>f x+g x,F.add G,?_,C+D,by linarith only [C0,D0],?_⟩
  · rw [map_add]
    filter_upwards [FE,GE,Lp.coeFn_add (periodicHeightOperator H P u) (periodicHeightOperator H P v)] with x X Y Z
    rw [Z,Pi.add_apply,X,Y]
  · intro t T φ
    have A:=abs_add_le (f (t,φ)) (g (t,φ))
    nlinarith only [A,CF t T φ,DG t T φ]

theorem periodic_uniform_weak_trace_scale {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {u : periodicPhysicalClosure H P} (U : PeriodicUniformWeakTrace H P u) (a : ℝ):
    PeriodicUniformWeakTrace H P (a • u) := by
  obtain ⟨f,F,FE,C,C0,CF⟩:=U
  refine ⟨fun x=>a*f x,measurable_const.mul F,?_,|a| * C,mul_nonneg (abs_nonneg _) C0,?_⟩
  · rw [map_smul]
    filter_upwards [FE,Lp.coeFn_smul a (periodicHeightOperator H P u)] with x X Z
    rw [Z,Pi.smul_apply,smul_eq_mul,X]
  · intro t T φ
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (CF t T φ) (abs_nonneg _)).trans_eq (by ring)

theorem periodic_physical_leading_uniform_trace {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    PeriodicUniformWeakTrace H P (periodicLeadingVector H P) := by
  obtain ⟨C,C0,CF⟩:=H.uvCubic
  refine ⟨measuredGraphHeight h,H.measuredHeight,?_,C,C0,?_⟩
  · rw [show periodicHeightOperator H P (periodicLeadingVector H P)=diskPhysicalHeightL2 H from periodic_height_operator_actual H P H P]
    exact (physical_graph_height_memLp H).coeFn_toLp.symm
  · intro t T φ
    have R:t≤sqrt t:=by
      apply (sq_le_sq₀ T.1 (sqrt_nonneg _)).mp
      rw [sq_sqrt T.1]
      nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1]
    have X:t^2≤sqrt t:=(by nlinarith only [mul_le_mul_of_nonneg_left T.2 T.1] : t^2≤t).trans R
    exact (CF t T φ).trans (by nlinarith only [mul_le_mul_of_nonneg_left X (mul_nonneg C0 T.1)])

theorem periodic_state_force_uniform_trace {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2):
    PeriodicUniformWeakTrace H P (periodicHeightForce H P F) := by
  obtain ⟨g,M,E,B,L⟩:=actual_state_force_direct_physical_cutoff H P F
  exact ⟨g,M,E,B⟩

theorem periodic_geometric_cubic_uniform_trace {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (D : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (S : Summable (fun i=>(n i:ℝ)*M i)):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
    PeriodicUniformWeakTrace H P (periodicGeometricThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X)) := by
  dsimp only
  obtain ⟨cs,sn,C0,M0,E,R0,B,L⟩:=actual_infinite_cubic_direct_physical_cutoff D α O
    (actual_infinite_cubic_source_angular_regular D α O S)
  exact ⟨_,M0,E,C0,R0,B⟩

#print axioms periodic_geometric_cubic_uniform_trace
#print axioms periodic_state_force_uniform_trace
end AdS4CFT3.DiskQES.Angular
