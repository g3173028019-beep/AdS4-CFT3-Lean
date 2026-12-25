import AdS4CFT3.BulkBallCovariantFirstLaw

/-!
# Independent UV momentum mode invisible to boosted entanglement tests

In contrast with E_zz=c z, the parallel, homogeneous mixed residual
E_tz=E_zt=c z² does obey the trace-Ward condition. It is conserved
and similarly invisible to boundary-normal disk projections; only
the momentum Ward condition removes it. This checks independence at
the tensor constraint level, not existence of a corresponding CFT state.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.BulkBallGravity

def mixedMode (c : ℝ) (p : Four) (i j : Fin 4) :=
  if (i=3 ∧ j=0) ∨ (i=0 ∧ j=3) then c*(p 3)^2 else 0

theorem mixed_symmetric (c : ℝ) (p : Four) : symmetric (mixedMode c p) := by
  intro i j; unfold mixedMode
  by_cases h : (i=3 ∧ j=0) ∨ (i=0 ∧ j=3)
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  · have n : ¬((j=3 ∧ i=0) ∨ (j=0 ∧ i=3)) := by tauto
    simp [h,n]

theorem mixed_invisible (L c : ℝ) (p : Four) (k:Fin 6) : spatialProbe L (p 3) (mixedMode c p) k=0 := by
  rw [probe_polynomial _ (mixed_symmetric c p)]
  norm_num [evaluation,poly,mixedMode]

theorem mixed_conserved (L c : ℝ) : divergenceFree L (mixedMode c) := by
  intro p Z j; rw [explicit_bianchi _ _ _ (mixed_symmetric c p)]
  fin_cases j <;> norm_num [tensorD,mixedMode,Function.update_of_ne,deriv_const_mul_field] <;>
    field_simp [Z.ne'] <;> ring <;> simp

theorem mixed_trace_clean (c : ℝ) : TraceWardUV (mixedMode c) := by
  intro p; norm_num [mixedMode]

theorem mixed_ward_iff (c : ℝ) : MomentumWardUV (mixedMode c) ↔ c=0 := by
  have H : Tendsto (fun z=>mixedMode c (rayAt (0:Four) z) 3 0/z^2) (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_const_nhds.congr'; filter_upwards [self_mem_nhdsWithin] with z Z
    change 0<z at Z
    simp [mixedMode,rayAt,Z.ne']
  constructor
  · intro W; exact tendsto_nhds_unique H (W 0 0)
  · rintro rfl p j; simp [mixedMode]

#print axioms mixed_conserved
#print axioms mixed_ward_iff
end AdS4CFT3.BulkBallGravity
