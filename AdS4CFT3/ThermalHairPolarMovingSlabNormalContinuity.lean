import AdS4CFT3.ThermalHairPolarMovingSlabMellinRebase
import AdS4CFT3.ThermalHairPolarPerturbedMellinJointContinuity

/-! # Joint norm continuity of the true moving physical normal inverses

Absolute-radius slabs have different underlying spaces
for different horizons. Conjugate the actual original
KG or metric normal inverse by the exact physical
translation. The true operator fixed point survives and
its lifted Euler part is exactly the fixed moving-distance
Mellin inverse. There is consequently no need to postulate
an independent regular inverse on the moving family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {R a:ℝ}

theorem rebaseSlabOperator_sub (U V:Op (SlabPath R (R+a))):
    rebaseSlabOperator R a (U-V)=rebaseSlabOperator R a U-rebaseSlabOperator R a V:=by
  ext f x
  rfl

theorem rebaseSlabOperator_mul (U V:Op (SlabPath R (R+a))):
    rebaseSlabOperator R a (U*V)=rebaseSlabOperator R a U*rebaseSlabOperator R a V:=by
  ext f x
  change movingSlabPullback R a (U (V (movingSlabPushforward R a f))) x=
    movingSlabPullback R a (U (movingSlabPushforward R a (movingSlabPullback R a (V (movingSlabPushforward R a f))))) x
  rw [movingSlabPushforward_pullback]

theorem rebaseSlabOperator_multiplyPath (f:SlabPath R (R+a)):
    rebaseSlabOperator R a (multiplyPath f)=multiplyPath (movingSlabPullback R a f):=by
  ext g x
  change movingSlabPullback R a (f*movingSlabPushforward R a g) x=
    movingSlabPullback R a f x*g x
  change movingSlabPullback R a f x*movingSlabPullback R a (movingSlabPushforward R a g) x=_
  rw [movingSlabPullback_pushforward]

theorem rebased_actual_perturbedMellin_equation (a0:0<a)
    {N:NormalData R (R+a)} {z:ℂ} (D:SimpleReduction N z) (cp:0<D.index.re)
    (half:‖D.variation‖≤D.index.re/2):
    let U:=rebaseSlabOperator R a (perturbedMellin D cp)
    let A:=mellinInverse a0.le D.index cp
    let C:=multiplyPath (movingSlabPullback R a D.scale)
    let V:=multiplyPath (movingSlabPullback R a D.variation)
    U=A*C-A*V*U:=by
  have H:=congrArg (rebaseSlabOperator R a) (perturbedMellin_exact_operator_equation D cp half)
  change rebaseSlabOperator R a (perturbedMellin D cp)=rebaseSlabOperator R a
    (mellinInverse N.interval.le D.index cp * multiplyPath D.scale-
      mellinInverse N.interval.le D.index cp * multiplyPath D.variation * perturbedMellin D cp) at H
  simp only [rebaseSlabOperator_sub,rebaseSlabOperator_mul,rebaseSlabOperator_mellin R a a0,rebaseSlabOperator_multiplyPath] at H
  exact H

theorem actual_moving_perturbedMellin_joint_continuity
    {X:Type*} [TopologicalSpace X] {x0:X} (a0:0<a)
    (R:X→ℝ) (z:X→ℂ) (N:∀x,NormalData (R x) (R x+a))
    (D:∀x,SimpleReduction (N x) (z x))
    (cp:∀x,0<(D x).index.re)
    (half:∀ᶠ x in 𝓝 x0,‖(D x).variation‖≤(D x).index.re/2)
    (idx:ContinuousAt (fun x=>(D x).index) x0)
    (scale:ContinuousAt (fun x=>movingSlabPullback (R x) a (D x).scale) x0)
    (var:ContinuousAt (fun x=>movingSlabPullback (R x) a (D x).variation) x0):
    ContinuousAt (fun x=>rebaseSlabOperator (R x) a (perturbedMellin (D x) (cp x))) x0:=by
  let A:=fun x=>mellinInverse a0.le (D x).index (cp x)
  let C:=fun x=>multiplyPath (movingSlabPullback (R x) a (D x).scale)
  let V:=fun x=>multiplyPath (movingSlabPullback (R x) a (D x).variation)
  let U:=fun x=>rebaseSlabOperator (R x) a (perturbedMellin (D x) (cp x))
  have E:∀ᶠ x in 𝓝 x0,U x=A x*C x-A x*V x*U x:=half.mono fun x h=>
    rebased_actual_perturbedMellin_equation a0 (D x) (cp x) h
  have ae:Tendsto A (𝓝 x0) (𝓝 (A x0)):=mellin_inverse_joint_exponent_tendsto a0 cp (cp x0) idx.tendsto
  have ce:ContinuousAt C x0:=multiplyPath_joint_continuous.continuousAt.comp scale
  have ve:ContinuousAt V x0:=multiplyPath_joint_continuous.continuousAt.comp var
  let update:=fun x w=>A x*C x-A x*V x*w
  have contract:∀ᶠ x in 𝓝 x0,LipschitzWith (1/2:NNReal) (update x):=by
    filter_upwards [half] with x hx
    have al:‖A x‖≤((D x).index.re)⁻¹:=mellinInverse_norm _ _ _
    have vl:‖V x‖≤(D x).index.re/2:=(sup_multiplication_bound _).trans (by rwa [movingSlabPullback_norm])
    have ll:‖A x*V x‖≤1/2:=by
      refine (norm_mul_le _ _).trans ((mul_le_mul al vl (norm_nonneg _) (inv_nonneg.mpr (cp x).le)).trans_eq ?_)
      field_simp [(cp x).ne']
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(A x*C x-A x*V x*u)-(A x*C x-A x*V x*v)‖≤_
    rw [show (A x*C x-A x*V x*u)-(A x*C x-A x*V x*v)=-(A x*V x)*(u-v) by noncomm_ring]
    calc
      _ ≤ ‖-(A x*V x)‖*‖u-v‖ := norm_mul_le _ _
      _ ≤ (1/2:ℝ)*‖u-v‖ := by rw [norm_neg];exact mul_le_mul_of_nonneg_right ll (norm_nonneg _)
      _= _ := by norm_num
  have base:=E.self_of_nhds
  have K:Tendsto (fun x=>update x (U x0)) (𝓝 x0) (𝓝 (U x0)):=by
    change Tendsto (fun x=>A x*C x-A x*V x*U x0) (𝓝 x0) (𝓝 (U x0))
    have H:Tendsto (fun x=>A x*C x-A x*V x*U x0) (𝓝 x0) (𝓝 (A x0*C x0-A x0*V x0*U x0)):=
      (ae.mul ce.tendsto).sub ((ae.mul ve.tendsto).mul_const (U x0))
    rwa [←base] at H
  change Tendsto U (𝓝 x0) (𝓝 (U x0))
  exact joint_uniform_fixedpoint_tendsto (q:=(1/2:NNReal)) (by norm_num) contract (E.mono fun _ e=>e.symm) K

#print axioms actual_moving_perturbedMellin_joint_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
