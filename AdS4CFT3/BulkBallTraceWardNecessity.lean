import AdS4CFT3.BulkBallCovariantFirstLaw

/-!
# Boundary trace information is necessary for abstract residual recovery

The tensor with only E_zz=c z is smooth, symmetric, invisible to all
boundary-boosted timelike normals and divergence-free on AdS. Its
unfixed trace-Ward coefficient is precisely c. This is a counterexample
at the conserved-residual level, not a claim that a holographic state
with the usual trace Ward identity realizes a nonzero c.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.BulkBallGravity

def traceMode (c : ℝ) (p : Four) (i j : Fin 4) := if i=3 ∧ j=3 then c*p 3 else 0
theorem mode_symmetric (c : ℝ) (p : Four) : symmetric (traceMode c p) := by
  intro i j; simp [traceMode,and_comm]

theorem mode_probe_zero (L c : ℝ) (p : Four) (k:Fin 6) : spatialProbe L (p 3) (traceMode c p) k=0 := by
  rw [probe_polynomial _ (mode_symmetric c p)]
  simp [evaluation,poly,traceMode]

theorem mode_divergence (L c : ℝ) : divergenceFree L (traceMode c) := by
  intro p Z j
  rw [explicit_bianchi _ _ _ (mode_symmetric c p)]
  fin_cases j <;> norm_num [tensorD,traceMode,Function.update_of_ne,deriv_const_mul_field] <;>
    field_simp [Z.ne'] <;> ring
  all_goals exact Or.inr True.intro

theorem mode_momentum_clean (c : ℝ) : MomentumWardUV (traceMode c) := by
  intro p j; simp [traceMode,not_rad j]

theorem mode_trace_iff (c : ℝ) : TraceWardUV (traceMode c) ↔ c=0 := by
  have D (p:Four) : Tendsto (fun z=>traceMode c (rayAt p z) 3 3/z) (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z Z
    simp [traceMode,rayAt,show z≠0 from ne_of_gt Z]
  constructor
  · intro H; exact tendsto_nhds_unique (D 0) (H 0)
  · intro H p; simpa [H] using D p

#print axioms mode_divergence
#print axioms mode_trace_iff
end AdS4CFT3.BulkBallGravity
