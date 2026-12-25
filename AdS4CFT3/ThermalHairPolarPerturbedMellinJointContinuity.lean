import AdS4CFT3.ThermalHairPolarMellinJointExponentContinuity
import AdS4CFT3.ThermalHairPolarMellinRebase
import AdS4CFT3.ThermalHairPolarJointAffineSeedContinuity

/-! # Joint norm continuity of the actual variable-coefficient normal inverse

On a common moving-distance slab the genuine regular
normal row is reduced to the Euler row by the actual
scale and variation paths. The existing true bounded
inverse construction obeys an exact operator fixed-point
identity, including the indicial endpoint. Combine
continuous Mellin exponent, continuous physical scale
and variation in sup norm, and the same half-contraction
bound to obtain joint norm continuity of the actual
normal inverse, with both background and frequency
allowed to vary.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Complex
open scoped Topology

variable {R b:ℝ}

theorem multiplyPath_sub_identity (p q:SlabPath R b):
    multiplyPath p-multiplyPath q=multiplyPath (p-q):=by
  ext f x
  change p x*f x-q x*f x=(p x-q x)*f x
  ring

theorem multiplyPath_joint_continuous : Continuous (multiplyPath (R:=R) (b:=b)):=by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε ep
  refine ⟨ε,ep,?_⟩
  intro q h
  rw [dist_eq_norm] at h
  rw [dist_eq_norm,multiplyPath_sub_identity]
  exact (sup_multiplication_bound (q-p)).trans_lt h

theorem perturbedMellin_exact_operator_equation {N:NormalData R b} {z:ℂ} (D:SimpleReduction N z)
    (re:0<D.index.re) (half:‖D.variation‖≤D.index.re/2):
    let A:=mellinInverse N.interval.le D.index re
    let U:=perturbedMellin D re
    U=A.comp (multiplyPath D.scale)-(A.comp (multiplyPath D.variation)).comp U:=by
  dsimp only
  let A:=mellinInverse N.interval.le D.index re
  let U:=perturbedMellin D re
  have S:Represents N z U:=(D.reference_inverse re half).1
  ext f x
  have H:RegularRow N z f (U f):=(S _ _).mpr rfl
  have E:U f=A (D.scale*f-D.variation*(U f)):=
    (euler_inverse_represents N.interval D.index re _ _).mp ((D.is_euler _ _).mp H)
  rw [map_sub] at E
  exact congrArg (fun p:SlabPath R b=>p x) E

theorem actual_perturbedMellin_joint_norm_continuity
    {X:Type*} [TopologicalSpace X] {p0:X}
    (N:X→NormalData R b) (z:X→ℂ) (D:∀x,SimpleReduction (N x) (z x))
    (ap:∀x,0<(D x).index.re)
    (half:∀ᶠ x in 𝓝 p0,‖(D x).variation‖≤(D x).index.re/2)
    (idx:ContinuousAt (fun x=>(D x).index) p0)
    (scale:ContinuousAt (fun x=>(D x).scale) p0)
    (var:ContinuousAt (fun x=>(D x).variation) p0):
    ContinuousAt (fun x=>perturbedMellin (D x) (ap x)) p0:=by
  let A:=fun x=>mellinInverse (N x).interval.le (D x).index (ap x)
  let C:=fun x=>multiplyPath (D x).scale
  let V:=fun x=>multiplyPath (D x).variation
  let U:=fun x=>perturbedMellin (D x) (ap x)
  have Eq:∀ᶠ x in 𝓝 p0,U x=A x*C x-(A x*V x)*U x:=half.mono fun x h=>
    perturbedMellin_exact_operator_equation (D x) (ap x) h
  have ae:Tendsto A (𝓝 p0) (𝓝 (A p0)):=mellin_inverse_joint_exponent_tendsto (N p0).interval ap (ap p0) idx.tendsto
  have ce:ContinuousAt C p0:=multiplyPath_joint_continuous.continuousAt.comp scale
  have ve:ContinuousAt V p0:=multiplyPath_joint_continuous.continuousAt.comp var
  let update:=fun x w=>A x*C x-(A x*V x)*w
  have contract:∀ᶠ x in 𝓝 p0,LipschitzWith (1/2:NNReal) (update x):=by
    filter_upwards [half] with x hx
    have al:‖A x‖≤((D x).index.re)⁻¹:=mellinInverse_norm _ _ _
    have vl:‖V x‖≤(D x).index.re/2:=(sup_multiplication_bound _).trans hx
    have ll:‖A x*V x‖≤1/2:=by
      refine (norm_mul_le _ _).trans ((mul_le_mul al vl (norm_nonneg _) (inv_nonneg.mpr (ap x).le)).trans_eq ?_)
      field_simp [(ap x).ne']
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(A x*C x-(A x*V x)*u)-(A x*C x-(A x*V x)*v)‖≤_
    rw [show (A x*C x-(A x*V x)*u)-(A x*C x-(A x*V x)*v)=-(A x*V x)*(u-v) by noncomm_ring]
    calc
      _ ≤ ‖-(A x*V x)‖ * ‖u-v‖ := norm_mul_le _ _
      _ ≤ (1/2:ℝ) * ‖u-v‖ := by rw [norm_neg]; exact mul_le_mul_of_nonneg_right ll (norm_nonneg _)
      _ = _ := by norm_num
  have base:=Eq.self_of_nhds
  have K:Tendsto (fun x=>update x (U p0)) (𝓝 p0) (𝓝 (U p0)):=by
    change Tendsto (fun x=>A x*C x-(A x*V x)*U p0) (𝓝 p0) (𝓝 (U p0))
    have H: Tendsto (fun x=>A x*C x-(A x*V x)*U p0) (𝓝 p0) (𝓝 (A p0*C p0-(A p0*V p0)*U p0)) :=
      (ae.mul ce.tendsto).sub ((ae.mul ve.tendsto).mul_const (U p0))
    rwa [←base] at H
  change Tendsto U (𝓝 p0) (𝓝 (U p0))
  exact joint_uniform_fixedpoint_tendsto (q:=(1/2:NNReal)) (by norm_num) contract
    (Eq.mono fun _ e=>e.symm) K

#print axioms actual_perturbedMellin_joint_norm_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency

