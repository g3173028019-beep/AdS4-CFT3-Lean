import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-!
# Frequency perturbation without differentiating a singular optical kernel

In advanced coordinates the two principal normal equations change by
2(z−z₀)r²u and 2(z−z₀)Y. Freeze the already bounded inverse at z₀.
The new normal equation is exactly a bounded perturbation of the old
one; its inverse is analytic as a map of closed-slab paths near z₀,
including when z₀ is on the imaginary axis. This is a local result for
a *given* genuine regular inverse, not yet the full two-source pencil.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

def frozen (A M : Op E) (z₀ z : ℂ) : Op E := 1+(z-z₀) • (A*M)
def transfer (A M : Op E) (z₀ z : ℂ) : Op E := Ring.inverse (frozen A M z₀ z)*A

@[simp] theorem frozen_origin (A M : Op E) (z₀ : ℂ) : frozen A M z₀ z₀=1 := by simp [frozen]
@[simp] theorem transfer_origin (A M : Op E) (z₀ : ℂ) : transfer A M z₀ z₀=A := by simp [transfer]

theorem frozen_analytic (A M : Op E) (z₀ z : ℂ) : AnalyticAt ℂ (frozen A M z₀) z := by
  unfold frozen;fun_prop

theorem frozen_unit_near (A M : Op E) (z₀ : ℂ) : ∀ᶠ z in 𝓝 z₀,IsUnit (frozen A M z₀ z) := by
  apply (frozen_analytic A M z₀ z₀).continuousAt.eventually
  exact Units.isOpen.mem_nhds (by simp)

theorem transfer_analytic {A M : Op E} {z₀ z : ℂ} (h : IsUnit (frozen A M z₀ z)) :
    AnalyticAt ℂ (transfer A M z₀) z := by
  have inv:AnalyticAt ℂ Ring.inverse (frozen A M z₀ z):=analyticAt_inverse h.unit
  exact (inv.comp (frozen_analytic A M z₀ z)).mul analyticAt_const

theorem frozen_equation {A M : Op E} {z₀ z : ℂ} (unit : IsUnit (frozen A M z₀ z)) (f : E) :
    transfer A M z₀ z f=A (f-(z-z₀) • M (transfer A M z₀ z f)) := by
  let q:=transfer A M z₀ z f
  have E:frozen A M z₀ z q=A f:=by
    change (frozen A M z₀ z * (Ring.inverse (frozen A M z₀ z)*A)) f=A f
    rw [←mul_assoc,Ring.mul_inverse_cancel _ unit,one_mul]
  change q=A (f-(z-z₀) • M q)
  change q+(z-z₀) • (A (M q))=A f at E
  rw [map_sub,map_smul,←E,add_sub_cancel_right]

theorem frozen_unique {A M : Op E} {z₀ z : ℂ} (unit : IsUnit (frozen A M z₀ z)) {f q : E}
    (j : q=A (f-(z-z₀) • M q)) : q=transfer A M z₀ z f := by
  have h:frozen A M z₀ z q=A f:=by
    change q+(z-z₀) • A (M q)=A f
    rw [map_sub,map_smul] at j
    exact (eq_sub_iff_add_eq.mp j)
  calc q=(Ring.inverse (frozen A M z₀ z)*frozen A M z₀ z) q:=by rw [Ring.inverse_mul_cancel _ unit];rfl
       _=transfer A M z₀ z f:=by change (Ring.inverse (frozen A M z₀ z)) (frozen A M z₀ z q)=(Ring.inverse (frozen A M z₀ z)) (A f);rw [h]

theorem analytic_regular_normal {A M : Op E} {z₀ : ℂ} {force : ℂ→E} (hf : AnalyticAt ℂ force z₀) :
    AnalyticAt ℂ (fun z=>transfer A M z₀ z (force z)) z₀ := by
  have T:=transfer_analytic (A:=A) (M:=M) (z₀:=z₀) (z:=z₀) (by simp)
  exact (T.contDiffAt.clm_apply hf.contDiffAt).analyticAt

/-- Differentiating the inverse problem yields a forced regular normal,
not an illicit differentiated horizon boundary condition. -/
theorem difference_eq {A M : Op E} {z₀ z : ℂ} (unit : IsUnit (frozen A M z₀ z)) (f : E) :
    transfer A M z₀ z f-A f= -(z-z₀) • (A (M (transfer A M z₀ z f))) := by
  have eq:=frozen_equation unit f;rw [map_sub,map_smul] at eq
  calc _=(A f-(z-z₀) • A (M (transfer A M z₀ z f)))-A f:=congrArg (fun x=>x-A f) eq
       _=_:=by rw [neg_smul];abel

/-- The coefficient multiplying the spectral displacement is bounded
on a compact slab, even when the surface gravity factor vanishes at its
left edge. No division by the principal S occurs. -/
theorem normal_scalar_rebase (r s sp : ℝ) (z₀ z u du : ℂ) :
    (r:ℂ)^2*(s:ℂ)*du+(2*(r:ℂ)*s+(r:ℂ)^2*sp+2*z*(r:ℂ)^2)*u=
    (r:ℂ)^2*(s:ℂ)*du+(2*(r:ℂ)*s+(r:ℂ)^2*sp+2*z₀*(r:ℂ)^2)*u+
      (z-z₀)*(2*(r:ℂ)^2*u) := by ring

theorem normal_shift_rebase (d s dp sp : ℝ) (z₀ z Y dY : ℂ) :
    (s:ℂ)*dY+(2*(sp:ℂ)+(s:ℂ)*(dp:ℂ)/(d:ℂ)+2*z)*Y=
    (s:ℂ)*dY+(2*(sp:ℂ)+(s:ℂ)*(dp:ℂ)/(d:ℂ)+2*z₀)*Y+(z-z₀)*(2*Y) := by ring

theorem scalar_tip_rebase (R k : ℝ) (z₀ z u : ℂ) :
    (R:ℂ)^2*((k:ℂ)+2*z)*u=(R:ℂ)^2*((k:ℂ)+2*z₀)*u+(z-z₀)*(2*(R:ℂ)^2*u) := by ring

theorem shift_tip_rebase (k : ℝ) (z₀ z Y : ℂ) :
    2*((k:ℂ)+z)*Y=2*((k:ℂ)+z₀)*Y+(z-z₀)*(2*Y) := by ring

#print axioms frozen_equation
#print axioms analytic_regular_normal
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
