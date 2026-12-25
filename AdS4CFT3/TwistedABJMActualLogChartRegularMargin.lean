import AdS4CFT3.TwistedABJMActualQuantitativeLogRootCertificate
/-! # Explicit physical matter and Weyl separation in a logarithmic trial ball

A supremum log perturbation of radius r≤1/2 changes each original root
ratio by at most 4r times the modulus of its center ratio, using the
complex exponential rather than an angular linearization. The entire
ball is then matter-regular and same-node roots distinct if the center
ratios have the stated strict distances from the true four chiral
divisors and from one respectively.

Thus the regular-ball hypothesis in the quantitative microscopic root
certificate can be replaced by explicit inequalities on the finite
trial data. This is sufficient, not a spacing claim at large N.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric
variable {N:ℕ}{Y:Flavors}

def actualLogChartRatio(l:CoeffPoint N)(i j:CoeffIndex N):ℂ:=
  Complex.exp (l j-l i)

theorem actual_log_chart_ratio_eq(l:CoeffPoint N)(i j:CoeffIndex N):
    actualLogChartRatio l i j=actualExpCartanLogPoint l j/actualExpCartanLogPoint l i:=by
  simp [actualLogChartRatio,actualExpCartanLogPoint,Complex.exp_sub]

theorem actual_log_chart_ratio_perturbation(l w:CoeffPoint N){r:ℝ}
    (rhalf:r≤1/2)(W:w∈closedBall l r)(i j:CoeffIndex N):
    ‖actualLogChartRatio w i j-actualLogChartRatio l i j‖≤
      4*r*‖actualLogChartRatio l i j‖:=by
  have rad:‖w-l‖≤r:=by rw [←dist_eq_norm];exact W
  let d:ℂ:=(w j-l j)-(w i-l i)
  have I:‖w i-l i‖≤r:=(norm_le_pi_norm (w-l) i).trans rad
  have J:‖w j-l j‖≤r:=(norm_le_pi_norm (w-l) j).trans rad
  have D:‖d‖≤2*r:=(norm_sub_le _ _).trans (by linarith)
  have D1:‖d‖≤1:=D.trans (by linarith)
  have E:actualLogChartRatio w i j=actualLogChartRatio l i j*Complex.exp d:=by
    unfold actualLogChartRatio
    rw [←Complex.exp_add]
    congr 1
    dsimp [d];ring
  rw [E,show actualLogChartRatio l i j*Complex.exp d-actualLogChartRatio l i j=
    actualLogChartRatio l i j*(Complex.exp d-1) by ring,norm_mul]
  have H:=Complex.norm_exp_sub_one_le D1
  have K:‖Complex.exp d-1‖≤4*r:=H.trans (by linarith)
  exact (mul_le_mul_of_nonneg_left K (norm_nonneg _)).trans_eq (by ring)

def actualLogChiralCenterMargin(Y:Flavors)(l:CoeffPoint N)(r:ℝ):Prop:=
  ∀i j:Fin N,let t:=actualLogChartRatio l (.inl i) (.inr j)
    4*r*‖t‖<‖Y 0-t‖ ∧
    4*r*‖t‖<‖Y 1-t‖ ∧
    ‖Y 2‖*(4*r*‖t‖)<‖1-Y 2*t‖ ∧
    ‖Y 3‖*(4*r*‖t‖)<‖1-Y 3*t‖

def actualLogWeylCenterMargin(l:CoeffPoint N)(r:ℝ):Prop:=
  ∀i j:Fin N,i≠j→
    (let t:=actualLogChartRatio l (.inl i) (.inl j);4*r*‖t‖<‖t-1‖)∧
    (let t:=actualLogChartRatio l (.inr i) (.inr j);4*r*‖t‖<‖t-1‖)

theorem actual_log_chiral_margin_regular_ball(l:CoeffPoint N){r:ℝ}
    (rhalf:r≤1/2)(M:actualLogChiralCenterMargin Y l r):
    ∀w∈closedBall l r,actualLogChartRegular Y w:=by
  intro w hw
  refine ⟨fun i=>Complex.exp_ne_zero _,fun j=>Complex.exp_ne_zero _,?_⟩
  intro i j
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  have E:‖s-t‖≤4*r*‖t‖:=actual_log_chart_ratio_perturbation l w rhalf hw (.inl i) (.inr j)
  obtain ⟨A,B,C,D⟩:=M i j
  have pole(a:Fin 4)(H:4*r*‖t‖<‖Y a-t‖):Y a-s≠0:=by
    intro bad
    have S:Y a=s:=sub_eq_zero.mp bad
    rw [S] at H
    exact (not_lt_of_ge E) H
  have zero(a:Fin 4)(H:‖Y a‖*(4*r*‖t‖)<‖1-Y a*t‖):1-Y a*s≠0:=by
    intro bad
    have S:1=Y a*s:=sub_eq_zero.mp bad
    rw [S,←mul_sub,norm_mul] at H
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left E (norm_nonneg _))) H
  change regular Y (actualExpCartanLogPoint w (.inr j)/actualExpCartanLogPoint w (.inl i))
  rw [←actual_log_chart_ratio_eq]
  exact ⟨mul_ne_zero (zero 2 C) (zero 3 D),mul_ne_zero (pole 0 A) (pole 1 B)⟩

theorem actual_log_weyl_margin_distinct_ball(l:CoeffPoint N){r:ℝ}
    (rhalf:r≤1/2)(M:actualLogWeylCenterMargin l r):
    ∀w∈closedBall l r,actualLogChartDistinct w:=by
  intro w hw
  have exactRatio(i j:CoeffIndex N)
      (H:4*r*‖actualLogChartRatio l i j‖<‖actualLogChartRatio l i j-1‖):
      actualExpCartanLogPoint w i≠actualExpCartanLogPoint w j:=by
    intro E
    have F:actualLogChartRatio w i j=1:=by
      rw [actual_log_chart_ratio_eq,E]; exact div_self (Complex.exp_ne_zero _)
    have B:=actual_log_chart_ratio_perturbation l w rhalf hw i j
    rw [F,norm_sub_rev] at B
    exact (not_lt_of_ge B) H
  constructor
  · intro i j E
    by_contra ne
    exact (exactRatio (.inl i) (.inl j) (M i j ne).1) E
  · intro i j E
    by_contra ne
    exact (exactRatio (.inr i) (.inr j) (M i j ne).2) E

#print axioms actual_log_chiral_margin_regular_ball
#print axioms actual_log_weyl_margin_distinct_ball
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
