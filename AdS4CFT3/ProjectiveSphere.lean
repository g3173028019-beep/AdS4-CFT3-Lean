import AdS4CFT3.ProjectiveRealForm
import AdS4CFT3.SphereHilbertCasimir
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
/-! Uniform density and the actual round L² pairing of all biforms in
every complex dimension, including the D4 spatial S⁵ Hopf frame bundle. -/
noncomputable section
namespace AdS4CFT3.ProjectiveSphere
open ProjectiveBiform ProjectiveBochner ProjectiveRealForm SphereInvariance EuclideanRotations UniformRotation SphereHilbertCasimir MeasureTheory MvPolynomial
open scoped BigOperators
variable (n:ℕ)
abbrev Sphere := S (ToricLift.E n)
abbrev angularMeasure:Measure (Sphere n):=(volume:Measure (ToricLift.E n)).toSphere
def coord (i : Fin (n+1)) : C((Sphere n),ℂ) :=
  ⟨fun x => x.val i, (PiLp.proj (𝕜:=ℂ) 2 _ i).continuous.comp continuous_subtypeVal⟩

def generators : (MixedIndex n) → C((Sphere n),ℂ) := Sum.elim (coord n) (fun i => star ((coord n) i))

def spherePoly : (MixedPolynomial n) →ₐ[ℂ] C((Sphere n),ℂ) := aeval (generators n)

theorem spherePoly_apply (p : (MixedPolynomial n)) (s : (Sphere n)) :
    (spherePoly n) p s = (mixedEval n) (fun i => s.val i) p := by
  let E := ContinuousMap.evalAlgHom ℂ ℂ s
  change E ((aeval (generators n)) p) = _
  rw [comp_aeval_apply]
  change aeval (E ∘ (generators n)) p = aeval (Sum.elim (fun i => s.val i) (fun i => star (s.val i))) p
  apply congrArg (fun f : (MixedIndex n) → ℂ => aeval f p)
  funext i;cases i <;> rfl

theorem star_polynomial (p : (MixedPolynomial n)) : star ((spherePoly n) p) ∈ (spherePoly n).range := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (star a),?_⟩;ext s;simp
  | add p q hp hq => rw [map_add,star_add];exact (spherePoly n).range.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,star_mul];apply (spherePoly n).range.mul_mem _ hp
    cases i with
    | inl j => exact ⟨X (.inr j),by ext s;simp [(spherePoly_apply n),mixedEval]⟩
    | inr j => exact ⟨X (.inl j),by ext s;simp [(spherePoly_apply n),mixedEval]⟩

def polynomialAlgebra : StarSubalgebra ℂ C((Sphere n),ℂ) where
  toSubalgebra := (spherePoly n).range
  star_mem' := by rintro f ⟨p,rfl⟩;exact (star_polynomial n) p

theorem polynomial_separates : (polynomialAlgebra n).SeparatesPoints := by
  intro x y h
  have hi : ∃ i : Fin (n+1), x.val i ≠ y.val i := by
    by_contra! he; exact h (Subtype.ext (PiLp.ext he))
  obtain ⟨i,hi⟩ := hi
  refine ⟨_, ⟨(coord n) i, ⟨X (.inl i),aeval_X (generators n) _⟩,rfl⟩,hi⟩

/-- In particular every continuous complex-valued angular function can be
uniformly approximated by a single mixed polynomial. -/
theorem dense_sphere_polynomials : DenseRange (spherePoly n) := by
  rw [DenseRange, dense_iff_closure_eq]
  change closure ((polynomialAlgebra n) : Set C((Sphere n),ℂ)) = Set.univ
  rw [←StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (polynomial_separates n)]
  rfl

def pack (x : V (RealAxes n)) : (ToricLift.E n) := WithLp.toLp 2 (fun j => (⟨x (false,j),x (true,j)⟩:ℂ))
def unpack (x : (ToricLift.E n)) : V (RealAxes n) := WithLp.toLp 2 (fun j => if j.1 then (x j.2).im else (x j.2).re)

def coordinateIso : V (RealAxes n) ≃ₗᵢ[ℝ] (ToricLift.E n) where
  toLinearEquiv := {
    toFun := (pack n)
    invFun := (unpack n)
    left_inv := fun x => PiLp.ext (by rintro ⟨b,i⟩;cases b <;> rfl)
    right_inv := fun x => PiLp.ext (fun _ => rfl)
    map_add' := fun x y => PiLp.ext (fun i => by apply Complex.ext <;> rfl)
    map_smul' := fun t x => PiLp.ext (fun i => by apply Complex.ext <;> simp [pack,Complex.real_smul]) }
  norm_map' := by
    intro x;apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool]
    simp [pack,Complex.sq_norm,Complex.normSq_apply,←pow_two,Finset.sum_add_distrib,add_comm]

theorem same_real_model (p : (MixedPolynomial n)) (s : S (V (RealAxes n))) :
    realPoly ((mixedLift n) p) s = (spherePoly n) p (onSphere (coordinateIso n) s) := by
  let E := ContinuousMap.evalAlgHom ℂ ℂ s
  rw [(spherePoly_apply n),←(eval_mixedLift_realCoords n)]
  change E (aeval xCoord ((mixedLift n) p)) = MvPolynomial.aeval _ ((mixedLift n) p)
  rw [comp_aeval_apply]
  apply congrArg (fun g : (RealAxes n) → ℂ => aeval g ((mixedLift n) p))
  funext ⟨b,i⟩;cases b <;> rfl

theorem same_sphere_pair (p q : (MixedPolynomial n)) :
    cPair (angularMeasure n) ((spherePoly n) p) ((spherePoly n) q) = pair ((mixedLift n) p) ((mixedLift n) q) := by
  change _ = cPair (SphereHilbertCasimir.angular (RealAxes n)) (realPoly ((mixedLift n) p)) (realPoly ((mixedLift n) q))
  rw [cPair_integral,cPair_integral]
  simp_rw [(same_real_model n)]
  exact ((angular_preserving (coordinateIso n)).integral_comp (onSphere (coordinateIso n)).measurableEmbedding
    (fun x => inner ℂ ((spherePoly n) p x) ((spherePoly n) q x))).symm

theorem transverse_ray (x : (ToricLift.E n)) :
    ∃ (r : ℂ) (s : (Sphere n)), x = r • s.val := by
  by_cases hx : x = 0
  · let b := EuclideanSpace.basisFun (Fin (n+1)) ℂ
    refine ⟨0,⟨b 0, Metric.mem_sphere.mpr ?_⟩,by simp [hx]⟩
    rw [dist_zero_right, b.norm_eq_one]
  · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    refine ⟨(‖x‖ : ℂ),⟨(‖x‖⁻¹ : ℂ) • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩,?_⟩
    simp [smul_smul, hn]

theorem sphere_radius_one : (spherePoly n) (mixedRadius n) = 1 := by
  apply ContinuousMap.ext;intro s
  change (spherePoly n) (mixedRadius n) s = (1:ℂ)
  rw [(spherePoly_apply n)]
  simp only [mixedEval,mixedRadius,map_sum,map_mul,eval_X,Sum.elim_inl,Sum.elim_inr]
  have h := EuclideanSpace.norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at h
  have he (z : ℂ) : z*star z = ((‖z‖^2:ℝ):ℂ) := by rw [Complex.sq_norm]; exact Complex.mul_conj z
  simp only [he,←Complex.ofReal_sum,h.symm,Complex.ofReal_one]


end AdS4CFT3.ProjectiveSphere
#print axioms AdS4CFT3.ProjectiveSphere.same_sphere_pair
#print axioms AdS4CFT3.ProjectiveSphere.dense_sphere_polynomials

