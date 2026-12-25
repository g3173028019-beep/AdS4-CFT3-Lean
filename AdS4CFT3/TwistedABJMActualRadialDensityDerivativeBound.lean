import AdS4CFT3.TwistedABJMActualRadialShellCounting
import AdS4CFT3.TwistedABJMActualMixedCandidateRootCertificate
/-! # Actual derivative scaling from explicit radial shell populations

The mixed slope and change budgets fit the single exponential weight
W=min(ρ,ρ⁻¹). For 0<d≤3/8 they are bounded by (20/d)W and
(64h/d²)W, since W≥1/2 on the compact radial band. Thus if every
opposite-node radial unit shell has population ≤B, the actual
row sums obey S≤20 B/[d(1−e⁻¹)], T≤64h B/[d²(1−e⁻¹)].

For h(k+2S)≤1, the actual Gronwall row error is controlled by
2A h(k+2S), and the original derivative variation by
2A h(k+2S)²+2A T. In a sequence with fixed nonzero d and B=O(√N)
this is O(A h N), rather than the O(A h N²) worst-edge scaling.
The theorem is finite-rank and premises explicitly expose density
and divisor clearance; those are not inferred from large-N lore.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Set Metric
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualRadialTailWeight(l:CoeffPoint N)(i j:Fin N):ℝ:=
  min (actualCandidateRadialModulus l i j) (actualCandidateRadialModulus l i j)⁻¹

theorem actual_mixed_edge_budgets_by_tail_weight(l:CoeffPoint N){h d:ℝ}
    (h0:0≤h)(d0:0<d)(d38:d≤3/8)(i j:Fin N):
    actualMixedRadialSlopeBudget l d i j≤(20/d)*actualRadialTailWeight l i j∧
    actualMixedRadialSlopeChangeBudget l h d i j≤(64*h/d^2)*actualRadialTailWeight l i j:=by
  let ρ:=actualCandidateRadialModulus l i j
  have rp:0<ρ:=by dsimp [ρ];rw [actual_log_cartan_ratio_modulus];exact Real.exp_pos _
  have rn:ρ≠0:=ne_of_gt rp
  have sd:16≤20/d:=by rw [le_div_iff₀ d0];linarith
  have ed:128*h≤64*h/d^2:=by
    rw [le_div_iff₀ (pow_pos d0 _)]
    have D2:d^2≤(3/8:ℝ)^2:=by gcongr
    nlinarith [mul_nonneg h0 (show 0≤(3/8:ℝ)^2-d^2 by linarith)]
  unfold actualMixedRadialSlopeBudget actualMixedRadialSlopeChangeBudget actualRadialTailWeight
  change (if ρ≤1/2 then 16*ρ else if 2≤ρ then 16/ρ else 10/d)≤(20/d)*min ρ ρ⁻¹ ∧
    (if ρ≤1/2 then 128*h*ρ else if 2≤ρ then 128*h/ρ else 32*h/d^2)≤(64*h/d^2)*min ρ ρ⁻¹
  by_cases small:ρ≤1/2
  · have E:ρ≤ρ⁻¹:=by rw [inv_eq_one_div,le_div_iff₀ rp];nlinarith [mul_nonneg rp.le (show 0≤1/2-ρ by linarith)]
    simp only [if_pos small,min_eq_left E]
    exact ⟨mul_le_mul_of_nonneg_right sd rp.le,mul_le_mul_of_nonneg_right ed rp.le⟩
  · by_cases large:2≤ρ
    · have E:ρ⁻¹≤ρ:=by rw [inv_eq_one_div,div_le_iff₀ rp];nlinarith
      simp only [if_neg small,if_pos large,min_eq_right E,←div_eq_mul_inv]
      exact ⟨div_le_div_of_nonneg_right sd rp.le,div_le_div_of_nonneg_right ed rp.le⟩
    · have E:(1/2:ℝ)≤min ρ ρ⁻¹:=le_min (lt_of_not_ge small).le (by
        rw [inv_eq_one_div,le_div_iff₀ rp];linarith)
      simp only [if_neg small,if_neg large]
      constructor
      · have F:=mul_le_mul_of_nonneg_left E (show 0≤20/d by positivity)
        calc
          10/d=(20/d)*(1/2):=by ring
          _≤_:=F
      · have F:=mul_le_mul_of_nonneg_left E (show 0≤64*h/d^2 by positivity)
        calc
          32*h/d^2=(64*h/d^2)*(1/2):=by ring
          _≤_:=F

def actualShellSlopeSumBudget(B d:ℝ):ℝ:=20/d*(B/(1-Real.exp (-1)))
def actualShellChangeSumBudget(B h d:ℝ):ℝ:=64*h/d^2*(B/(1-Real.exp (-1)))

theorem actual_mixed_row_budgets_from_shell_population(l:CoeffPoint N){B h d:ℝ}
    (B0:0≤B)(h0:0≤h)(d0:0<d)(d38:d≤3/8)
    (C:actualRadialRowShellPopulationBound l B)(u:CoeffIndex N):
    actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u≤actualShellSlopeSumBudget B d ∧
    actualEdgeBudgetRowSum (actualMixedRadialSlopeChangeBudget l h d) u≤actualShellChangeSumBudget B h d:=by
  have W:=actual_radial_row_tail_population_bound l B0 C
  have E(i j:Fin N):actualMixedRadialSlopeBudget l d i j≤20/d*actualRadialTailWeight l i j∧
      actualMixedRadialSlopeChangeBudget l h d i j≤64*h/d^2*actualRadialTailWeight l i j:=
    actual_mixed_edge_budgets_by_tail_weight l h0 d0 d38 i j
  cases u with
  | inl i=>
    change (∑j:Fin N,actualMixedRadialSlopeBudget l d i j)≤_∧
      (∑j:Fin N,actualMixedRadialSlopeChangeBudget l h d i j)≤_
    constructor
    · calc
        _≤∑j:Fin N,20/d*actualRadialTailWeight l i j:=sum_le_sum fun j _=>(E i j).1
        _=20/d*∑j:Fin N,actualRadialTailWeight l i j:=by rw [mul_sum]
        _≤_:=mul_le_mul_of_nonneg_left (W.1 i) (by positivity)
    · calc
        _≤∑j:Fin N,64*h/d^2*actualRadialTailWeight l i j:=sum_le_sum fun j _=>(E i j).2
        _=64*h/d^2*∑j:Fin N,actualRadialTailWeight l i j:=by rw [mul_sum]
        _≤_:=mul_le_mul_of_nonneg_left (W.1 i) (by positivity)
  | inr j=>
    change (∑i:Fin N,actualMixedRadialSlopeBudget l d i j)≤_∧
      (∑i:Fin N,actualMixedRadialSlopeChangeBudget l h d i j)≤_
    constructor
    · calc
        _≤∑i:Fin N,20/d*actualRadialTailWeight l i j:=sum_le_sum fun i _=>(E i j).1
        _=20/d*∑i:Fin N,actualRadialTailWeight l i j:=by rw [mul_sum]
        _≤_:=mul_le_mul_of_nonneg_left (W.2 j) (by positivity)
    · calc
        _≤∑i:Fin N,64*h/d^2*actualRadialTailWeight l i j:=sum_le_sum fun i _=>(E i j).2
        _=64*h/d^2*∑i:Fin N,actualRadialTailWeight l i j:=by rw [mul_sum]
        _≤_:=mul_le_mul_of_nonneg_left (W.2 j) (by positivity)

theorem actual_shell_derivative_row_budget(l:CoeffPoint N){B h d A:ℝ}
    (B0:0≤B)(h0:0≤h)(d0:0<d)(d38:d≤3/8)(A0:0≤A)
    (Count:actualRadialRowShellPopulationBound l B)
    (H:h*((k:ℝ)+2*actualShellSlopeSumBudget B d)≤1)
    (Rows:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤A)
    (u:CoeffIndex N):
    actualMixedDerivativeRowBudget k τ Y l h d u≤
      2*A*h*((k:ℝ)+2*actualShellSlopeSumBudget B d)^2+
        2*A*actualShellChangeSumBudget B h d:=by
  let S:=actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u
  let T:=actualEdgeBudgetRowSum (actualMixedRadialSlopeChangeBudget l h d) u
  let X:ℝ:=(k:ℝ)+2*S
  let X':ℝ:=(k:ℝ)+2*actualShellSlopeSumBudget B d
  let R:=‖trueRows k τ Y (actualExpCartanLogPoint l) u‖
  have E:=actual_mixed_row_budgets_from_shell_population l B0 h0 d0 d38 Count u
  have EX:X≤X':=by dsimp [X,X'];linarith [E.1]
  have m0(i j:Fin N):0≤actualMixedRadialSlopeBudget l d i j:=by
    by_cases small:actualCandidateRadialModulus l i j≤1/2
    · simp only [actualMixedRadialSlopeBudget,if_pos small,actualCandidateRadialModulus]
      positivity
    · by_cases large:2≤actualCandidateRadialModulus l i j
      · simp only [actualMixedRadialSlopeBudget,if_neg small,if_pos large,actualCandidateRadialModulus]
        positivity
      · simp only [actualMixedRadialSlopeBudget,if_neg small,if_neg large]
        positivity
  have e0(i j:Fin N):0≤actualMixedRadialSlopeChangeBudget l h d i j:=by
    by_cases small:actualCandidateRadialModulus l i j≤1/2
    · simp only [actualMixedRadialSlopeChangeBudget,if_pos small,actualCandidateRadialModulus]
      positivity
    · by_cases large:2≤actualCandidateRadialModulus l i j
      · simp only [actualMixedRadialSlopeChangeBudget,if_neg small,if_pos large,actualCandidateRadialModulus]
        positivity
      · simp only [actualMixedRadialSlopeChangeBudget,if_neg small,if_neg large]
        positivity
  have XS:0≤S:=actual_edge_budget_row_nonneg _ m0 u
  have XT:0≤T:=actual_edge_budget_row_nonneg _ e0 u
  have X0:0≤X:=by dsimp [X];positivity
  have X'0:0≤X':=X0.trans EX
  have R0:0≤R:=norm_nonneg _
  have K0:0≤X*h:=mul_nonneg X0 h0
  have Kh:X*h≤1:=by
    have E:=mul_le_mul_of_nonneg_right EX h0
    dsimp [X'] at E
    linarith
  have G:Real.exp (X*h)-1≤2*(X*h):=by
    have C:|X*h|≤1:=by rw [abs_of_nonneg K0];exact Kh
    have E:=Real.abs_exp_sub_one_le C
    rw [abs_of_nonneg K0] at E
    exact (le_abs_self _).trans E
  have D:0≤Real.exp (X*h)-1:=sub_nonneg.mpr (by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr K0)
  have ER:R*(Real.exp (X*h)-1)≤A*(2*(X'*h)):=
    mul_le_mul (Rows u) (G.trans (by nlinarith [mul_le_mul_of_nonneg_right EX h0])) D A0
  have AT:0≤2*A*(X'*h):=by positivity
  change R*(Real.exp (X*h)-1)*X+2*R*T≤2*A*h*X'^2+2*A*actualShellChangeSumBudget B h d
  calc
    _≤A*(2*(X'*h))*X'+2*A*actualShellChangeSumBudget B h d:=
      add_le_add (mul_le_mul ER EX X0 (by positivity))
        (mul_le_mul (by linarith [Rows u]) E.2 XT (by positivity))
    _=_:=by ring

#print axioms actual_mixed_row_budgets_from_shell_population
#print axioms actual_shell_derivative_row_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
