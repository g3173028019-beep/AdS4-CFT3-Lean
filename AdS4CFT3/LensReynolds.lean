import AdS4CFT3.SpherePolynomialDensity
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic

/-! Contractive Reynolds averaging from continuous functions upstairs to
continuous functions on the actual finite lens quotient. The continuous map
has an explicit right inverse (pullback) and preserves uniform density. -/
noncomputable section
namespace AdS4CFT3.LensReynolds
open Gravity SpherePolynomialDensity
open scoped BigOperators

local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))

/-- A named finite structure keeps expectation notation stable across modules. -/
@[instance_reducible] noncomputable def hopfFinite (k : ℕ) [NeZero k] : Fintype (HopfGroup k) :=
  Fintype.ofEquiv (Multiplicative (ZMod k)) (ABJM.cyclicResidualEquiv k).toEquiv
local instance (k : ℕ) [NeZero k] : Fintype (HopfGroup k) := hopfFinite k
local instance (k : ℕ) : ContinuousConstSMul (HopfGroup k) SevenSphere :=
  ⟨fun g => (isometry_iff_dist_eq.mpr (LensCover.hopf_preserves_distance k g)).continuous⟩

variable (k : ℕ) [NeZero k]

def orbitMean (f : SevenSphere → ℂ) (s : SevenSphere) : ℂ := 𝔼 g : HopfGroup k, f (g • s)

theorem mean_invariant (f : SevenSphere → ℂ) (h : HopfGroup k) (s : SevenSphere) :
    orbitMean k f (h • s) = orbitMean k f s := by
  unfold orbitMean
  exact Fintype.expect_equiv (Equiv.mulRight h) _ _ (fun g => congrArg f (mul_smul g h s).symm)

def averaged (f : C(SevenSphere,ℂ)) : C(Lens k,ℂ) where
  toFun := Quotient.lift (orbitMean k f) (by rintro x y ⟨g,hh⟩;rw [←hh];exact mean_invariant k f g y)
  continuous_toFun := continuous_quot_lift _ (by
    unfold orbitMean Finset.expect
    exact (continuous_finsetSum _ (fun g _ => f.continuous.comp (continuous_const_smul g))).const_smul _)

theorem averaged_at (f : C(SevenSphere,ℂ)) (s : SevenSphere) :
    averaged k f (LensCover.projection k s) = 𝔼 g : HopfGroup k, f (g • s) := rfl

def averageLinear : C(SevenSphere,ℂ) →ₗ[ℂ] C(Lens k,ℂ) where
  toFun := averaged k
  map_add' f h := by
    ext z;induction z using Quotient.inductionOn with
    | _ s => exact Finset.expect_add_distrib _ (fun g : HopfGroup k => f (g • s)) (fun g => h (g • s))
  map_smul' r f := by
    ext z;induction z using Quotient.inductionOn with
    | _ s => exact (Finset.smul_expect r Finset.univ (fun g : HopfGroup k => f (g • s))).symm

theorem contraction (f : C(SevenSphere,ℂ)) : ‖averaged k f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro z;induction z using Quotient.inductionOn with
  | _ s =>
    change ‖𝔼 g : HopfGroup k, f (g • s)‖ ≤ ‖f‖
    exact (RCLike.norm_expect_le (K:=ℂ)).trans (Finset.expect_le Finset.univ_nonempty
      (fun g _ => f.norm_coe_le_norm (g • s)))

def average : C(SevenSphere,ℂ) →L[ℂ] C(Lens k,ℂ) :=
  (averageLinear k).mkContinuous 1 (fun f => by rw [one_mul];exact contraction k f)

def pullback (f : C(Lens k,ℂ)) : C(SevenSphere,ℂ) :=
  f.comp ⟨LensCover.projection k,continuous_quotient_mk'⟩

theorem pullback_right_inverse (f : C(Lens k,ℂ)) : average k (pullback k f) = f := by
  ext z;induction z using Quotient.inductionOn with
  | _ s =>
    change (𝔼 g : HopfGroup k, f (LensCover.projection k (g • s))) = f (LensCover.projection k s)
    have he (g : HopfGroup k) : LensCover.projection k (g • s) = LensCover.projection k s := Quotient.sound ⟨g,rfl⟩
    simp_rw [he];exact Fintype.expect_const _

def avgPoly : ABJM.MixedPolynomial →ₗ[ℂ] C(Lens k,ℂ) := (average k).toLinearMap.comp spherePoly.toLinearMap

theorem dense_averaged_polys : DenseRange (avgPoly k) := by
  have hs : Function.Surjective (average k) := fun f => ⟨pullback k f,pullback_right_inverse k f⟩
  exact hs.denseRange.comp dense_sphere_polynomials (average k).continuous

end AdS4CFT3.LensReynolds
