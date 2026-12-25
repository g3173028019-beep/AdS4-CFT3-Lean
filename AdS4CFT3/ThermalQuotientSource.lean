import AdS4CFT3.ThermalQuotientVacua

/-! An external mixed-boundary source explicitly breaks the scalar sign
symmetry. The matching nonlinear solution minimizes the *same* bulk
functional (with its linear boundary term), not a guessed Landau potential. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qDrive (μ κ g α:ℝ):ℝ:=κ*α-qBeta μ α (g*α^2)
def qDrivenEnergy (μ κ g j:ℝ)(v:ℝ→ℝ):ℝ:=qEnergy μ κ g v-j*v 0
lemma qDrive_formula (μ κ g α:ℝ):qDrive μ κ g α=α*(κ-qRobinBranch μ (g*α^2)):=by rw[qDrive,landau_boundary_equation];ring
lemma qDrive_critical (μ g α:ℝ):qDrive μ (qCritical μ) g α=g*α^3*qBranchCoeff (g*α^2):=by rw[qDrive_formula,qRobinBranch,qDeficit];ring
lemma qEnergy_shift (μ κ κ₀ g:ℝ)(v:ℝ→ℝ):qEnergy μ κ g v=qEnergy μ κ₀ g v+(κ-κ₀)*(v 0)^2/2:=by unfold qEnergy;ring
lemma qDrive_square (μ κ g α:ℝ)(v:ℝ→ℝ):
    let t:=g*α^2
    let κ₀:=qRobinBranch μ t
    let j:=qDrive μ κ g α
    qDrivenEnergy μ κ g j v-qDrivenEnergy μ κ g j (qRatioField α t)=
      (qEnergy μ κ₀ g v-qProbeEnergy μ κ₀ g α)+(κ-κ₀)/2*(v 0-α)^2:=by
  dsimp only
  rw[qDrivenEnergy,qDrivenEnergy,qEnergy_shift μ κ (qRobinBranch μ (g*α^2)) g v,
    qEnergy_shift μ κ (qRobinBranch μ (g*α^2)) g (qRatioField α (g*α^2)),qRatio_zero,qEnergy_branch,qDrive_formula];ring
lemma qDriven_saddle_value {μ κ g α:ℝ}(T:qSmall (g*α^2)):
    qDrivenEnergy μ κ g (qDrive μ κ g α) (qRatioField α (g*α^2))=
    -(qDrive μ κ g α)*α/2-g/4*qQuarticPower α (g*α^2):=by
  rw[qDrivenEnergy,qEnergy_branch,qRatio_zero,probe_free_energy_identity μ κ g α T,qDrive];ring
/-- A source aligned with the nonzero regular order parameter selects one
and only one global minimum, including against arbitrary large competitors. -/
theorem explicitly_broken_unique_minimum {μ κ g α:ℝ}(G:0<g)(T:qSmall (g*α^2))(S:0<α*qDrive μ κ g α){v:ℝ→ℝ}(F:QAdmissible v):
    let j:=qDrive μ κ g α
    let h:=qRatioField α (g*α^2)
    qDrivenEnergy μ κ g j h≤qDrivenEnergy μ κ g j v ∧ (qDrivenEnergy μ κ g j v=qDrivenEnergy μ κ g j h ↔ EqOn v h (Icc 0 1)):=by
  let t:=g*α^2;let κ₀:=qRobinBranch μ t;let j:=qDrive μ κ g α;let h:=qRatioField α t
  have A:α≠0:=fun E=>by rw[E,zero_mul] at S;exact S.false
  have D:0<κ-κ₀:=by by_contra! N;rw[qDrive_formula] at S;have B:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) N;unfold κ₀ t at B;linarith only [S,show α*(α*(κ-qRobinBranch μ (g*α^2)))≤0 by nlinarith only [B] ]
  have V:qBeta μ α (g*α^2)=κ₀*α:=by rw[landau_boundary_equation,mul_comm]
  have M:=robin_global_probe_minimum G A T V F
  have W:=qDrive_square μ κ g α v
  change qDrivenEnergy μ κ g j v-qDrivenEnergy μ κ g j h=qEnergy μ κ₀ g v-qProbeEnergy μ κ₀ g α+(κ-κ₀)/2*(v 0-α)^2 at W
  have P:=mul_nonneg (by linarith:0≤(κ-κ₀)/2) (sq_nonneg (v 0-α))
  change _≤_ ∧ (_=_ ↔ EqOn v h (Icc 0 1))
  constructor
  · linarith
  · constructor
    · intro E
      have E0:qDrivenEnergy μ κ g j v=qDrivenEnergy μ κ g j h:=E
      have Q:qEnergy μ κ₀ g v=qProbeEnergy μ κ₀ g α:=by linarith
      have Z:(κ-κ₀)/2*(v 0-α)^2=0:=by linarith
      have Z0:v 0=α:=sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp Z).resolve_left (by linarith)))
      obtain B|B:=(condensed_minimizer_iff G A T V F).mp Q
      · exact B
      · have e:=B (left_mem_Icc.mpr zero_le_one);change v 0= -qRatioField α (g*α^2) 0 at e;rw[qRatio_zero,Z0] at e;exact (A (by linarith)).elim
    · intro E;rw[qDrivenEnergy,qDrivenEnergy,qEnergy_congr E μ κ g,E (left_mem_Icc.mpr zero_le_one)]
#print axioms explicitly_broken_unique_minimum
#print axioms qDriven_saddle_value
end
end AdS4CFT3.Scalar.Thermal
