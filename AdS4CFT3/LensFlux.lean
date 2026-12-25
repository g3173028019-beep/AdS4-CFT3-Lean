import AdS4CFT3.LensArea
import AdS4CFT3.ClassicalSolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Alternating.Curry

/-! # Oriented flux, not unsigned area, descends through the Hopf quotient
The angular seven-form is the contraction of the Euclidean eight-volume by
the outward unit normal. Its invariance needs an orientation sign, which
does not follow from equality of absolute volumes: each unit phase has
real determinant +1. On connected sheet overlaps lifts differ by a single
constant deck transformation; differentiating that identity gives agreement
of the seven-form on every choice of tangent test vectors.
-/
noncomputable section
namespace AdS4CFT3.LensFlux
open Gravity LensArea LensCover Set Filter Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
local instance (k : ℕ) : ContinuousConstSMul (HopfGroup k) SevenSphere :=
  ⟨fun g => (isometry_iff_dist_eq.mpr (hopf_preserves_distance k g)).continuous⟩

theorem dim_eight : Module.finrank ℝ Transverse = 8 := by
  rw [finrank_real_of_complex Transverse]; simp [Transverse]

/-- Orthonormal coordinates and a fixed orientation in the actual ℂ⁴ of
the ABJM residual action. -/
def ambientBasis : OrthonormalBasis (Fin 8) ℝ Transverse :=
  (stdOrthonormalBasis ℝ Transverse).reindex (finCongr dim_eight)

def phaseLin (g : Circle) : Transverse →ₗ[ℝ] Transverse := (phaseIso g).toLinearEquiv.toLinearMap

theorem phaseLin_mul (g h : Circle) : phaseLin (g*h) = (phaseLin g).comp (phaseLin h) := by
  apply LinearMap.ext; intro x
  change ((g : ℂ)*(h : ℂ)) • x = (g : ℂ) • ((h : ℂ) • x)
  rw [mul_smul]

/-- The ±1 ambiguity for an arbitrary real isometry disappears for a phase:
take a square root on the circle before taking the ℝ-linear determinant. -/
theorem phase_det_positive (g : Circle) : (phaseLin g).det=1 := by
  have hpm (z : Circle) : (phaseLin z).det=1 ∨ (phaseLin z).det = -1 := by
    have h := ambientBasis.det_to_matrix_orthonormalBasis_real (ambientBasis.map (phaseIso z))
    have hb : ambientBasis.toBasis.det ((ambientBasis.map (phaseIso z)) : Fin 8 → Transverse) =
        (phaseLin z).det := by
      change ambientBasis.toBasis.det (phaseLin z ∘ (ambientBasis.toBasis : Fin 8 → Transverse))=_
      rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one]
    rwa [hb] at h
  obtain ⟨t,rfl⟩ := Circle.exp_surjective g
  have hs : Circle.exp t = Circle.exp (t/2) * Circle.exp (t/2) := by
    rw [← Circle.exp_add]; congr 1; ring
  rw [hs,phaseLin_mul,LinearMap.det_comp]
  rcases hpm (Circle.exp (t/2)) with h|h <;> rw [h] <;> norm_num

/-- Evaluation on tangent tuples is the standard normalized angular form.
The formula also makes sense on all ambient vectors, removing normal parts automatically. -/
def angular (p : SevenSphere) : Transverse [⋀^Fin 7]→ₗ[ℝ] ℝ :=
  ambientBasis.toBasis.det.curryLeft p.val

theorem angular_invariant (k : ℕ) (g : HopfGroup k) (p : SevenSphere) (v : Fin 7 → Transverse) :
    angular (g • p) (fun j => phaseLin g.val (v j)) = angular p v := by
  let w : Fin 8 → Transverse := Matrix.vecCons p.val v
  have h : Matrix.vecCons (g • p).val (fun j => phaseLin g.val (v j)) = phaseLin g.val ∘ w := by
    funext i; cases i using Fin.cases <;> rfl
  simp only [angular,AlternatingMap.curryLeft_apply_apply]
  rw [h,Module.Basis.det_comp,phase_det_positive,one_mul]

theorem same_lifts_one_deck {A : Type*} [TopologicalSpace A] (k : ℕ) [NeZero k]
    {U : Set A} (hU : IsPreconnected U) {p q : A → SevenSphere} (hp : ContinuousOn p U)
    (hq : ContinuousOn q U) (h : U.EqOn (projection k ∘ q) (projection k ∘ p)) {a : A} (ha : a ∈ U) :
    ∃ g : HopfGroup k, U.EqOn q (fun z => g • p z) := by
  have hae : projection k (q a)= projection k (p a) := h ha
  obtain ⟨g,hg⟩ := (lens_quotient_cover k).apply_eq_iff_mem_orbit.mp hae
  refine ⟨g,(lens_cover k).eqOn_of_comp_eqOn hU hq ((continuous_const_smul g).comp_continuousOn hp) ?_ ha hg.symm⟩
  intro u hu
  change projection k (q u) = projection k (g • p u)
  have hb : projection k (g • p u) = projection k (p u) := Quotient.sound ⟨g,rfl⟩
  exact (h hu).trans hb.symm

/-- Pullback evaluation of −f times the outward radius-R volume on seven
arbitrary plot tangents. R⁷ accounts for the scaling from the unit sphere. -/
def magneticPlot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R f : ℝ) (p : V → SevenSphere) (a : V) (v : Fin 7 → V) : ℝ :=
  (-f)*R^7 * angular (p a) (fun j => fderiv ℝ (fun z => (p z).val) a (v j))

/-- Independence of the local lift, not just a pointwise equality of
densities. The open connected sheet overlap is assumed; the relation
between derivatives of its lifts is proved from covering uniqueness. -/
theorem local_magnetic_descent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) [NeZero k] (R f : ℝ) {U : Set V} (hU : IsOpen U) (hc : IsPreconnected U)
    {p q : V → SevenSphere} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (h : U.EqOn (projection k ∘ q) (projection k ∘ p)) {a : V} (ha : a ∈ U)
    (hd : DifferentiableAt ℝ (fun z => (p z).val) a) (v : Fin 7 → V) :
    magneticPlot R f q a v = magneticPlot R f p a v := by
  obtain ⟨g,hg⟩ := same_lifts_one_deck k hc hp hq h ha
  let F := (phaseIso g.val).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (fun z => (q z).val) =ᶠ[nhds a] (F ∘ fun z => (p z).val) := by
    filter_upwards [hU.mem_nhds ha] with z hz using congrArg Subtype.val (hg hz)
  have hj : fderiv ℝ (fun z => (q z).val) a = F.comp (fderiv ℝ (fun z => (p z).val) a) := by
    rw [he.fderiv_eq,fderiv_comp _ F.differentiableAt hd,F.fderiv]
  rw [magneticPlot,magneticPlot,hj,hg ha]
  exact congrArg ((-f)*R^7*·) (angular_invariant k g (p a) _)

end AdS4CFT3.LensFlux
