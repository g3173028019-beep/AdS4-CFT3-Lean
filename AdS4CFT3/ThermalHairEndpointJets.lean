import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-!
# First jets at a cutoff boundary

A pointwise UV limit alone does not imply convergence of its parameter
variation. This calculus carries the two limits as separate facts. It
only concerns the one family parameter one actually differentiates,
rather than claiming a two-parameter C² extension across the conformal
boundary. It will be applied to the finite part in the BF subtraction.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- `F u s` has, at the UV end u→0+, value and s-tangent matching `f s`
at s=b. Differentiability at finite cutoff is only required eventually:
the logarithm in the local counterterm can have a pole at finite radius. -/
structure QUVJet (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (b : ℝ) : Prop where
  value : Tendsto (fun u => F u b) (𝓝[>]0) (𝓝 (f b))
  cutDiff : ∀ᶠ u : ℝ in 𝓝[>]0, DifferentiableAt ℝ (F u) b
  diff : DifferentiableAt ℝ f b
  tangent : Tendsto (fun u => deriv (F u) b) (𝓝[>]0) (𝓝 (deriv f b))

namespace QUVJet
variable {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {b : ℝ}

theorem param {f : ℝ → ℝ} (D : DifferentiableAt ℝ f b) :
    QUVJet (fun _ => f) f b :=
  ⟨tendsto_const_nhds,Eventually.of_forall (fun _ => D),D,tendsto_const_nhds⟩

theorem scalar (a b : ℝ) : QUVJet (fun _ _ => a) (fun _ => a) b :=
  param (differentiableAt_const a)

/-- A coefficient with only a radial limit. It need not be
differentiable in the radial direction or uniformly bounded elsewhere. -/
theorem radial {p : ℝ → ℝ} {p₀ : ℝ} (h : Tendsto p (𝓝[>]0) (𝓝 p₀)) :
    QUVJet (fun u _ => p u) (fun _ => p₀) b := by
  refine ⟨h,Eventually.of_forall (fun _ => differentiableAt_const _),
    differentiableAt_const _,?_⟩
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>]0) (𝓝 0))

theorem add (h : QUVJet F f b) (k : QUVJet G g b) :
    QUVJet (fun u s => F u s + G u s) (fun s => f s + g s) b := by
  refine ⟨h.value.add k.value,(h.cutDiff.and k.cutDiff).mono (fun _ ⟨a,c⟩ => a.add c),
    h.diff.add k.diff,?_⟩
  rw [(h.diff.hasDerivAt.fun_add k.diff.hasDerivAt).deriv]
  apply (h.tangent.add k.tangent).congr'
  filter_upwards [h.cutDiff,k.cutDiff] with u A C
  exact (A.hasDerivAt.fun_add C.hasDerivAt).deriv.symm

theorem sub (h : QUVJet F f b) (k : QUVJet G g b) :
    QUVJet (fun u s => F u s - G u s) (fun s => f s - g s) b := by
  refine ⟨h.value.sub k.value,(h.cutDiff.and k.cutDiff).mono (fun _ ⟨a,c⟩ => a.sub c),
    h.diff.sub k.diff,?_⟩
  rw [(h.diff.hasDerivAt.fun_sub k.diff.hasDerivAt).deriv]
  apply (h.tangent.sub k.tangent).congr'
  filter_upwards [h.cutDiff,k.cutDiff] with u A C
  exact (A.hasDerivAt.fun_sub C.hasDerivAt).deriv.symm

theorem mul (h : QUVJet F f b) (k : QUVJet G g b) :
    QUVJet (fun u s => F u s * G u s) (fun s => f s * g s) b := by
  refine ⟨h.value.mul k.value,(h.cutDiff.and k.cutDiff).mono (fun _ ⟨a,c⟩ => a.mul c),
    h.diff.mul k.diff,?_⟩
  rw [(h.diff.hasDerivAt.fun_mul k.diff.hasDerivAt).deriv]
  apply ((h.tangent.mul k.value).add (h.value.mul k.tangent)).congr'
  filter_upwards [h.cutDiff,k.cutDiff] with u A C
  exact (A.hasDerivAt.fun_mul C.hasDerivAt).deriv.symm

theorem pow (h : QUVJet F f b) (n : ℕ) :
    QUVJet (fun u s => (F u s)^n) (fun s => (f s)^n) b := by
  induction n with
  | zero => simpa using scalar 1 b
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem mul_const (h : QUVJet F f b) (a : ℝ) :
    QUVJet (fun u s => F u s * a) (fun s => f s * a) b :=
  h.mul (scalar a b)

theorem const_mul (h : QUVJet F f b) (a : ℝ) :
    QUVJet (fun u s => a * F u s) (fun s => a * f s) b :=
  (scalar a b).mul h

theorem div_const (h : QUVJet F f b) (a : ℝ) :
    QUVJet (fun u s => F u s / a) (fun s => f s / a) b := by
  simpa only [div_eq_mul_inv] using h.mul_const a⁻¹

/-- Cutoffs only need to agree for small positive u and parameter values
near b. The radius at which the germ agrees may depend on u. -/
theorem congr {F' : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} (h : QUVJet F f b)
    (H : ∀ᶠ u : ℝ in 𝓝[>]0, F' u =ᶠ[𝓝 b] F u)
    (K : f' =ᶠ[𝓝 b] f) : QUVJet F' f' b := by
  refine ⟨?_,?_,h.diff.congr_of_eventuallyEq K,?_⟩
  · rw [K.self_of_nhds]; exact h.value.congr' (H.mono fun _ E => E.self_of_nhds.symm)
  · filter_upwards [H,h.cutDiff] with u E D using D.congr_of_eventuallyEq E
  · rw [K.deriv_eq]; exact h.tangent.congr' (H.mono fun _ E => E.deriv_eq.symm)

/-- The UV limit of a parameter derivative can be substituted in the
reverse direction when the regulator was constructed in this calculus. -/
theorem identifies {J : ℝ} (h : QUVJet F f b)
    (H : Tendsto (fun u => deriv (F u) b) (𝓝[>]0) (𝓝 J)) : deriv f b = J :=
  tendsto_nhds_unique h.tangent H
end QUVJet

/-- An `s`-dependent shift of the logarithm gives an *opposite* scalar
energy renormalization in the two cutoff conventions. We only assume
the cutoff-independent derivative of the scale itself. The common
unshifted divergence is allowed to be arbitrarily large. -/
theorem qUVInverseLogShift
    {L A K : ℝ → ℝ} {θ : ℝ → ℝ} {b z : ℝ}
    (D : DifferentiableAt ℝ θ b)
    (Large : Tendsto L (𝓝[>]0) atTop)
    (Ratio : Tendsto (fun u => A u / (L u + θ b)) (𝓝[>]0) (𝓝 1))
    (Value : Tendsto (fun u => (K u-1/(2*(L u+θ b)))*(A u)^2)
      (𝓝[>]0) (𝓝 ((θ b-z)/2))) :
    QUVJet (fun u s => (K u-1/(2*(L u+θ s)))*(A u)^2)
      (fun s => (θ s-z)/2) b := by
  have N : ∀ᶠ u : ℝ in 𝓝[>]0, L u+θ b ≠ 0 := by
    filter_upwards [Large.eventually (eventually_gt_atTop (-θ b))] with u P
    linarith
  have cut (u : ℝ) (H : L u + θ b ≠ 0) :
      HasDerivAt (fun s => (K u-1/(2*(L u+θ s)))*(A u)^2)
        (((A u)/(L u+θ b))^2*deriv θ b/2) b := by
    have h := (hasDerivAt_const b (1:ℝ)).fun_div
      ((D.hasDerivAt.const_add (L u)).const_mul 2) (mul_ne_zero (by norm_num) H)
    apply ((h.const_sub (K u)).mul_const ((A u)^2)).congr_deriv
    field_simp [H] <;> ring
  have d := (D.hasDerivAt.sub_const z).div_const 2
  refine ⟨Value,N.mono (fun u h => (cut u h).differentiableAt),d.differentiableAt,?_⟩
  rw [d.deriv]
  have J := (((Ratio.pow 2).mul_const (deriv θ b)).div_const 2)
  apply (show Tendsto (fun u => (A u/(L u+θ b))^2*deriv θ b/2)
    (𝓝[>]0) (𝓝 (deriv θ b/2)) by simpa using J).congr'
  filter_upwards [N] with u n using (cut u n).deriv.symm

#print axioms qUVInverseLogShift
end
end AdS4CFT3.Scalar.Thermal
