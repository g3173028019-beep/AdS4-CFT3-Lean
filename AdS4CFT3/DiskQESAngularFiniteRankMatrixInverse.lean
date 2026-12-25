import AdS4CFT3.DiskQESAngularPhaseResponseMatrix

/-!
# Exact finite-rank feedback inverse near zero coupling

For the actual measured Green susceptibility G and supplied
bulk-state entropy Hessian coefficient matrix M, the finite
feedback coefficients solve (I−ε M G)c=ε M μ(h₀). The
matrix is invertible for a genuine neighborhood of ε=0
since its determinant is continuous and equals one there.
The inverse solves the exact finite-rank linearized shape
equation; a truncation of a perturbative Neumann series is
not substituted for an actual inverse.
-/
noncomputable section
open Real Set Filter Matrix
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteRankFeedbackMatrix (G M : Matrix ι ι ℝ) (eps : ℝ) : Matrix ι ι ℝ :=
  1-eps • (M*G)

def finiteRankFeedbackCoeff (G M : Matrix ι ι ℝ) (u : ι→ℝ) (eps : ℝ) : ι→ℝ :=
  (finiteRankFeedbackMatrix G M eps)⁻¹ *ᵥ (eps • (M *ᵥ u))

theorem finite_rank_matrix_det_cont (G M : Matrix ι ι ℝ):
    Continuous (fun eps:ℝ=>(finiteRankFeedbackMatrix G M eps).det) := by
  simp_rw [Matrix.det_apply']
  apply continuous_finsetSum
  intro σ S
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i I
  change Continuous (fun eps:ℝ=>(1 : Matrix ι ι ℝ) (σ i) i-eps*(M*G) (σ i) i)
  fun_prop

theorem finite_rank_matrix_unit_near_zero (G M : Matrix ι ι ℝ):
    ∀ᶠ eps:ℝ in 𝓝 0,IsUnit (finiteRankFeedbackMatrix G M eps).det := by
  have O:IsOpen {x:ℝ | 0<(finiteRankFeedbackMatrix G M x).det}:=
    isOpen_lt continuous_const (finite_rank_matrix_det_cont G M)
  have B:(0:ℝ)∈{x:ℝ | 0<(finiteRankFeedbackMatrix G M x).det}:=by
    change 0<(finiteRankFeedbackMatrix G M 0).det
    simp [finiteRankFeedbackMatrix]
  filter_upwards [O.mem_nhds B] with eps E
  have P:0<(finiteRankFeedbackMatrix G M eps).det:=E
  exact isUnit_iff_ne_zero.mpr P.ne'

theorem finite_rank_matrix_coeff_solves (G M : Matrix ι ι ℝ) (u : ι→ℝ) {eps : ℝ}
    (U : IsUnit (finiteRankFeedbackMatrix G M eps).det):
    finiteRankFeedbackMatrix G M eps *ᵥ finiteRankFeedbackCoeff G M u eps=eps • (M *ᵥ u) := by
  unfold finiteRankFeedbackCoeff
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ U,Matrix.one_mulVec]

theorem finite_rank_matrix_coeff_unique (G M : Matrix ι ι ℝ) (u c : ι→ℝ) {eps : ℝ}
    (U : IsUnit (finiteRankFeedbackMatrix G M eps).det)
    (E : finiteRankFeedbackMatrix G M eps *ᵥ c=eps • (M *ᵥ u)):
    c=finiteRankFeedbackCoeff G M u eps := by
  unfold finiteRankFeedbackCoeff
  rw [←E,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ U,Matrix.one_mulVec]

theorem finite_rank_matrix_coeff_selfconsistent (G M : Matrix ι ι ℝ) (u : ι→ℝ) {eps : ℝ}
    (U : IsUnit (finiteRankFeedbackMatrix G M eps).det):
    let c:=finiteRankFeedbackCoeff G M u eps
    c=M *ᵥ (eps • u+eps • (G *ᵥ c)) := by
  dsimp only
  let c:=finiteRankFeedbackCoeff G M u eps
  have E:=finite_rank_matrix_coeff_solves G M u U
  change finiteRankFeedbackMatrix G M eps *ᵥ c=eps • (M *ᵥ u) at E
  unfold finiteRankFeedbackMatrix at E
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec] at E
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
  funext i
  have K:=congrFun E i
  change c i-eps*(M *ᵥ (G *ᵥ c)) i=eps*(M *ᵥ u) i at K
  change c i=eps*(M *ᵥ u) i+eps*(M *ᵥ (G *ᵥ c)) i
  linarith only [K]

#print axioms finite_rank_matrix_unit_near_zero
#print axioms finite_rank_matrix_coeff_selfconsistent
end AdS4CFT3.DiskQES.Angular
