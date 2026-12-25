import AdS4CFT3.ThermalHairPolarStaticTracedSuperposition

/-!
# The actual static holographic stress/scalar reciprocity with finite contacts

The zero-frequency canonical reciprocity is written in the true
counterterm-renormalized pressure and scalar-density observables.
The weighted scalar response is γ times the holographic scalar
density. The fixed/Robin contact shifts cancel between the metric
and scalar terms; omitting either contact would yield a wrong
cross-response. These are the z=0 values of the archived full
Brown–York source-work conventions, not a dynamic limiting assumed
identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology

def staticPressure (lam h : ℂ):=(1+lam/2)*(h/2)
def staticDirPressure (γ lam B h a : ℂ):=staticPressure lam h+2*γ*B*a
def staticDirScalar (B m β : ℂ):=β+2*B*m
def staticRobinSource (κ a β : ℂ):=κ*a-β
def staticMixedPressure (γ lam A κ h a β : ℂ):=staticPressure lam h+2*γ*A*staticRobinSource κ a β
def staticMixedScalar (A m a : ℂ):=a+2*A*m

theorem fixed_contact_pair (γ lam B m h a β n k c d : ℂ):
    2*(staticDirPressure γ lam B h a*n-m*staticDirPressure γ lam B k c+
      γ*(staticDirScalar B m β*c-a*staticDirScalar B n d))=
      boundaryForm γ lam m h a β n k c d:=by
  unfold staticDirPressure staticPressure staticDirScalar boundaryForm;ring

theorem mixed_contact_pair (γ lam A κ m h a β n k c d : ℂ):
    2*(staticMixedPressure γ lam A κ h a β*n-m*staticMixedPressure γ lam A κ k c d+
      γ*(staticMixedScalar A m a*staticRobinSource κ c d-staticRobinSource κ a β*staticMixedScalar A n c))=
      boundaryForm γ lam m h a β n k c d:=by
  unfold staticMixedPressure staticPressure staticMixedScalar staticRobinSource boundaryForm;ring

theorem dirichlet_reciprocal {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ}
    (H : Exterior R d s Z p b M γ)
    {D K P B : ℂ} (t : Horizon R d s Z p b D K P B) {L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    {u v : ℝ→State} {C V m h a β C' V' n k c δ : ℂ}
    (U : Packet R d s Z p b M L W γ lam C V m h a β u)
    (T : Packet R d s Z p b M L W γ lam C' V' n k c δ v) (B₀ : ℂ):
    staticDirPressure γ lam B₀ h a*n+γ*staticDirScalar B₀ m β*c=
      m*staticDirPressure γ lam B₀ k c+γ*a*staticDirScalar B₀ n δ:=by
  have e:=actual_static_reciprocity H t U.radial T.radial U.tip T.tip G S U.metric T.metric U.scalar T.scalar
  have j:=fixed_contact_pair γ lam B₀ m h a β n k c δ
  rw [e] at j;linear_combination j/2

theorem robin_reciprocal {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ}
    (H : Exterior R d s Z p b M γ)
    {D K P B : ℂ} (t : Horizon R d s Z p b D K P B) {L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    {u v : ℝ→State} {C V m h a β C' V' n k c δ : ℂ}
    (U : Packet R d s Z p b M L W γ lam C V m h a β u)
    (T : Packet R d s Z p b M L W γ lam C' V' n k c δ v) (A κ : ℂ):
    staticMixedPressure γ lam A κ h a β*n+γ*staticMixedScalar A m a*staticRobinSource κ c δ=
      m*staticMixedPressure γ lam A κ k c δ+γ*staticRobinSource κ a β*staticMixedScalar A n c:=by
  have e:=actual_static_reciprocity H t U.radial T.radial U.tip T.tip G S U.metric T.metric U.scalar T.scalar
  have j:=mixed_contact_pair γ lam A κ m h a β n k c δ
  rw [e] at j;linear_combination j/2

theorem fixed_to_robin_pressure (γ lam A B κ h a β : ℂ) :
    staticMixedPressure γ lam A κ h a β-staticDirPressure γ lam B h a=
      2*γ*((κ*A-B)*a-A*β):=by
  unfold staticMixedPressure staticDirPressure staticRobinSource;ring

theorem dirichlet_scale_contact (γ lam A B ell h a m β : ℂ):
    staticDirPressure γ lam (B+ell*A) h a-staticDirPressure γ lam B h a=2*γ*ell*A*a ∧
    staticDirScalar (B+ell*A) m (β+ell*a)-staticDirScalar B m β=ell*(a+2*A*m):=by
  unfold staticDirPressure staticDirScalar;constructor <;> ring

theorem robin_scale_invariant (γ lam A κ ell h a m β : ℂ):
    staticMixedPressure γ lam A (κ+ell) h a (β+ell*a)=staticMixedPressure γ lam A κ h a β ∧
    staticRobinSource (κ+ell) a (β+ell*a)=staticRobinSource κ a β :=by
  unfold staticMixedPressure staticRobinSource;constructor <;> ring

#print axioms dirichlet_reciprocal
#print axioms robin_reciprocal
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
