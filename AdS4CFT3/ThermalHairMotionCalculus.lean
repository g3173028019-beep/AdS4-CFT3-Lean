import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-!
# Parameter variations at a moving physical radius

A first jet is specified only along the two coordinate directions at
the exterior point and along the particular moving cut of interest.
This is deliberately weaker than joint C¹ regularity in a full rectangle:
near a moving horizon the latter is not supplied by the integral
construction. The closed calculus lets one transport the entire
counterterm, rather than falsely holding its explicit cutoff factor
fixed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

structure QMoveJet (F : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (b : ℝ) : Prop where
  par : DifferentiableAt ℝ (fun s => F s (r b)) b
  rad : DifferentiableAt ℝ (F b) (r b)
  transport : HasDerivAt (fun s => F s (r s))
    (deriv (fun s => F s (r b)) b + deriv (F b) (r b) * deriv r b) b

namespace QMoveJet
variable {F G : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {b : ℝ}

theorem radial {f : ℝ → ℝ} (D : DifferentiableAt ℝ r b)
    (H : DifferentiableAt ℝ f (r b)) : QMoveJet (fun _ x => f x) r b := by
  refine ⟨differentiableAt_const _,H,?_⟩
  change HasDerivAt (f ∘ r) (deriv (fun _ : ℝ => f (r b)) b + deriv f (r b)*deriv r b) b
  rw [deriv_const,zero_add]
  exact H.hasDerivAt.comp b D.hasDerivAt

theorem param {f : ℝ → ℝ} (H : DifferentiableAt ℝ f b) :
    QMoveJet (fun s _ => f s) r b := by
  exact ⟨H,differentiableAt_const _,by simpa using H.hasDerivAt⟩

theorem const (a : ℝ) : QMoveJet (fun _ _ => a) r b := param (differentiableAt_const _)

theorem add (H : QMoveJet F r b) (K : QMoveJet G r b) :
    QMoveJet (fun s x => F s x+G s x) r b := by
  refine ⟨H.par.add K.par,H.rad.add K.rad,?_⟩
  rw [(H.par.hasDerivAt.fun_add K.par.hasDerivAt).deriv,
    (H.rad.hasDerivAt.fun_add K.rad.hasDerivAt).deriv]
  apply (H.transport.fun_add K.transport).congr_deriv; ring

theorem sub (H : QMoveJet F r b) (K : QMoveJet G r b) :
    QMoveJet (fun s x => F s x-G s x) r b := by
  refine ⟨H.par.sub K.par,H.rad.sub K.rad,?_⟩
  rw [(H.par.hasDerivAt.fun_sub K.par.hasDerivAt).deriv,
    (H.rad.hasDerivAt.fun_sub K.rad.hasDerivAt).deriv]
  apply (H.transport.fun_sub K.transport).congr_deriv; ring

theorem mul (H : QMoveJet F r b) (K : QMoveJet G r b) :
    QMoveJet (fun s x => F s x*G s x) r b := by
  refine ⟨H.par.mul K.par,H.rad.mul K.rad,?_⟩
  rw [(H.par.hasDerivAt.fun_mul K.par.hasDerivAt).deriv,
    (H.rad.hasDerivAt.fun_mul K.rad.hasDerivAt).deriv]
  apply (H.transport.fun_mul K.transport).congr_deriv; ring

theorem pow (H : QMoveJet F r b) (n : ℕ) :
    QMoveJet (fun s x => (F s x)^n) r b := by
  induction n with
  | zero => simpa using (const (r:=r) (b:=b) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul H

theorem div_const (H : QMoveJet F r b) (a : ℝ) :
    QMoveJet (fun s x => F s x/a) r b := by
  simpa only [div_eq_mul_inv] using H.mul (const a⁻¹)

/-- If the radius moves by fixed fractional rate and the dilation density
vanishes, the two cutoff gauges agree on the limiting variation. -/
theorem cutoff_motion_limit {ι : Type*} {l : Filter ι}
    {ρ : ι → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {b d J : ℝ}
    (Jets : ∀ᶠ i in l, QMoveJet F (ρ i) b)
    (Rate : ∀ᶠ i in l, deriv (ρ i) b = ρ i b*d)
    (Dir : Tendsto (fun i => deriv (fun s => F s (ρ i b)) b) l (𝓝 J))
    (Dil : Tendsto (fun i => ρ i b*deriv (F b) (ρ i b)) l (𝓝 0)) :
    Tendsto (fun i => deriv (fun s => F s (ρ i s)) b) l (𝓝 J) := by
  apply (show Tendsto (fun i => deriv (fun s => F s (ρ i b)) b+
      (ρ i b*deriv (F b) (ρ i b))*d) l (𝓝 J) by simpa using Dir.add (Dil.mul_const d)).congr'
  filter_upwards [Jets,Rate] with i H R
  rw [H.transport.deriv,R]; ring
end QMoveJet

#print axioms QMoveJet.cutoff_motion_limit
end
end AdS4CFT3.Scalar.Thermal
