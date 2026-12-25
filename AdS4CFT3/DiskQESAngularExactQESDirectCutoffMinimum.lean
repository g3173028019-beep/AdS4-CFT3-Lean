import AdS4CFT3.DiskQESAngularExactConvexStateGlobalMinimum
import AdS4CFT3.DiskQESAngularDirectWeakPhysicalCutoff

/-!
# Conditional exact QES minimum for the genuine direct physical-z cutoff
If an exact weak residual solution and a physical weak
competitor have genuine measured height representatives
with the required uniform physical conformal-rim trace,
their actual direct regulated generalized entropies have
the finite physical-z limits previously derived. For a
supplied convex actual bulk-state entropy, exact residual
zero minimizes those genuine limits. The additional trace
condition is explicit and neither existence nor full
nonperturbative regularity is asserted.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def exactStateDirectRegulatedEntropy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (S : DiskGradientL2→ℝ) (u : periodicPhysicalClosure H P) (g : ℝ×ℝ→ℝ) (eps p : ℝ):ℝ :=
  fullPhysicalArea p g (weakUnweightedR u.1) (weakUnweightedA u.1)/eps-2*π/(p*eps)+
    S (periodicHeightOperator H P u)

theorem actual_exact_weak_state_direct_cutoff_limit {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (S : DiskGradientL2→ℝ)
    (u : periodicPhysicalClosure H P) {g : ℝ×ℝ→ℝ} (M : Measurable g) {C : ℝ} (C0 : 0≤C)
    (B : ∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤C*t*sqrt t) (eps : ℝ):
    Tendsto (fun p:ℝ=>exactStateDirectRegulatedEntropy H P S u g eps p)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+actualExactWeakGeneralizedEntropy H P S u eps)) := by
  have L:=direct_weak_measured_physical_finite_part M u.1 C0 B
  have E:= (L.div_const eps).add_const (S (periodicHeightOperator H P u))
  have Z:(-2*π+weakPhysicalAreaDefect u.1)/eps+S (periodicHeightOperator H P u)=
      -2*π/eps+actualExactWeakGeneralizedEntropy H P S u eps:=by unfold actualExactWeakGeneralizedEntropy;ring
  rw [Z] at E
  apply E.congr
  intro p
  unfold exactStateDirectRegulatedEntropy
  ring

theorem actual_convex_exact_qes_direct_cutoff_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (S : DiskGradientL2→ℝ) (C : ConvexOn ℝ univ S)
    (F : DiskGradientL2→DiskGradientL2) (D : ∀x,StateDirectionalForceAt S x (F x))
    {eps : ℝ} (E : 0<eps) (u v : periodicPhysicalClosure H P)
    (U : exactPeriodicQESResidual H P u (F (periodicHeightOperator H P u)) eps=0)
    {g k : ℝ×ℝ→ℝ} (MG : Measurable g) (MK : Measurable k)
    (G : g=ᵐ[diskMeasure] (periodicHeightOperator H P u:DiskGradientL2))
    (K : k=ᵐ[diskMeasure] (periodicHeightOperator H P v:DiskGradientL2))
    {a b : ℝ} (A : 0≤a) (B : 0≤b)
    (GA : ∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤a*t*sqrt t)
    (KB : ∀t∈Icc (0:ℝ) 1,∀φ,|k (t,φ)|≤b*t*sqrt t):
    let s:=-2*π/eps+actualExactWeakGeneralizedEntropy H P S u eps
    let t:=-2*π/eps+actualExactWeakGeneralizedEntropy H P S v eps
    Tendsto (fun p=>exactStateDirectRegulatedEntropy H P S u g eps p) (𝓝[>] (0:ℝ)) (𝓝 s) ∧
    Tendsto (fun p=>exactStateDirectRegulatedEntropy H P S v k eps p) (𝓝[>] (0:ℝ)) (𝓝 t) ∧ s≤t := by
  dsimp only
  refine ⟨actual_exact_weak_state_direct_cutoff_limit H P S u MG A GA eps,
    actual_exact_weak_state_direct_cutoff_limit H P S v MK B KB eps,?_⟩
  exact add_le_add (le_refl _) (actual_convex_state_exact_qes_global_minimum H P S C F D E u U v)

#print axioms actual_convex_exact_qes_direct_cutoff_minimum
end AdS4CFT3.DiskQES.Angular
