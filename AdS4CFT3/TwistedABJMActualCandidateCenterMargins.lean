import AdS4CFT3.TwistedABJMActualChiralSlopePerturbation
import AdS4CFT3.TwistedABJMActualRowRelativePerturbation
/-! # Center-only clearance suffices throughout actual log trial ball

The physical four normalized letters differ by at most 4rL if all
center moduli are ≤L, so center clearance d+4rL supplies divisor
clearance d throughout the ball. Actual rational original rows are
nonzero there (for nonzero topological and flavor fugacities).
The center clearance and original Weyl distance conditions are finite
tests, rather than assuming regularity on infinitely many trial points.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualCandidateLetterBound(Y:Flavors)(l:CoeffPoint N)(L:ℝ):Prop:=
  ∀i j:Fin N,∀a:Fin 4,
    ‖normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖≤L

def actualCandidateDivisorClearance(Y:Flavors)(l:CoeffPoint N)(D:ℝ):Prop:=
  ∀i j:Fin N,∀a:Fin 4,
    D≤‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖

theorem actual_center_clearance_controls_ball(l w:CoeffPoint N){r L d:ℝ}
    (r0:0≤r)(rhalf:r≤1/2)(L0:0≤L)(W:w∈closedBall l r)
    (M:actualCandidateLetterBound Y l L)
    (P:actualCandidateDivisorClearance Y l (d+4*r*L)):
    actualCandidateDivisorClearance Y l d ∧ actualCandidateDivisorClearance Y w d:=by
  have nr:0≤4*r*L:=by positivity
  constructor
  · intro i j a
    linarith [P i j a]
  · intro i j a
    let s:=normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a
    let t:=normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a
    have E:‖s-t‖≤4*r*L:=
      (actual_normalized_letters_log_perturbation l w rhalf W i j a).trans
        (mul_le_mul_of_nonneg_left (M i j a) (by positivity))
    have H:‖1-t‖≤‖1-s‖+‖s-t‖:=by
      simpa only [show 1-s+(s-t)=1-t by ring] using norm_add_le (1-s) (s-t)
    have K:d+4*r*L≤‖1-t‖:=P i j a
    change d≤‖1-s‖
    linarith

theorem actual_log_positive_clearance_regular(ny:∀a,Y a≠0)
    (l:CoeffPoint N){d:ℝ}(d0:0<d)(P:actualCandidateDivisorClearance Y l d):
    actualLogChartRegular Y l:=by
  refine ⟨fun _=>Complex.exp_ne_zero _,fun _=>Complex.exp_ne_zero _,?_⟩
  intro i j
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  have E(a:Fin 4):1-normalizedLetter Y t a≠0:=
    norm_pos_iff.mp (lt_of_lt_of_le d0 (P i j a))
  have p0:Y 0-t≠0:=by
    intro e
    apply E 0
    change 1-t/Y 0=0
    have eq:=sub_eq_zero.mp e
    rw [←eq,div_self (ny 0),sub_self]
  have p1:Y 1-t≠0:=by
    intro e
    apply E 1
    change 1-t/Y 1=0
    have eq:=sub_eq_zero.mp e
    rw [←eq,div_self (ny 1),sub_self]
  have n2:1-Y 2*t≠0:=E 2
  have n3:1-Y 3*t≠0:=E 3
  change regular Y (actualExpCartanLogPoint l (.inr j)/actualExpCartanLogPoint l (.inl i))
  rw [←actual_log_chart_ratio_eq]
  exact ⟨mul_ne_zero n2 n3,mul_ne_zero p0 p1⟩

theorem actual_original_log_rows_nonzero (ny:∀a,Y a≠0)(nt:τ≠0)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l)(u:CoeffIndex N):
    trueRows k τ Y (actualExpCartanLogPoint l) u≠0:=by
  let z:=actualExpCartanLogPoint l
  cases u with
  | inl i=>
    change z (.inl i)^k*(∏j:Fin N,matter Y (z (.inr j)/z (.inl i)))≠0
    exact mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (prod_ne_zero_iff.mpr (fun j _=>torus_matter_nz Y _ (R.2.2 i j) ny))
  | inr j=>
    change τ*(z (.inr j)^k*(∏i:Fin N,matter Y (z (.inr j)/z (.inl i))))≠0
    exact mul_ne_zero nt (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (prod_ne_zero_iff.mpr (fun i _=>torus_matter_nz Y _ (R.2.2 i j) ny)))

theorem actual_log_row_absolute_change_from_relative(ny:∀a,Y a≠0)(nt:τ≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)
    {A b:ℝ}(A0:0≤A)(S:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤A)
    (D:∀u,‖trueRows k τ Y (actualExpCartanLogPoint w) u/
      trueRows k τ Y (actualExpCartanLogPoint l) u-1‖≤b)
    (u:CoeffIndex N):
    ‖trueRows k τ Y (actualExpCartanLogPoint w) u-
      trueRows k τ Y (actualExpCartanLogPoint l) u‖≤A*b:=by
  let x:=trueRows k τ Y (actualExpCartanLogPoint w) u
  let y:=trueRows k τ Y (actualExpCartanLogPoint l) u
  have yn:y≠0:=actual_original_log_rows_nonzero ny nt l R u
  have E:x-y=(x/y-1)*y:=by field_simp [yn] <;> ring
  change ‖x-y‖≤A*b
  rw [E,norm_mul]
  exact (mul_le_mul (D u) (S u) (norm_nonneg _) ((norm_nonneg _).trans (D u))).trans_eq (by ring)

#print axioms actual_center_clearance_controls_ball
#print axioms actual_log_positive_clearance_regular
#print axioms actual_log_row_absolute_change_from_relative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
