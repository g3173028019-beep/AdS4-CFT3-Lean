import AdS4CFT3.LensHarmonicModes
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial

/-! Upstairs Stone–Weierstrass approximation in the actual unit sphere S⁷,
using both holomorphic and antiholomorphic coordinates (holomorphic alone
would be insufficient). -/
noncomputable section
namespace AdS4CFT3.SpherePolynomialDensity
open ABJM Gravity MvPolynomial

def coord (i : Fin 4) : C(SevenSphere,ℂ) :=
  ⟨fun x => x.val i, (PiLp.proj (𝕜:=ℂ) 2 _ i).continuous.comp continuous_subtypeVal⟩

def generators : MixedIndex → C(SevenSphere,ℂ) := Sum.elim coord (fun i => star (coord i))

def spherePoly : MixedPolynomial →ₐ[ℂ] C(SevenSphere,ℂ) := aeval generators

theorem spherePoly_apply (p : MixedPolynomial) (s : SevenSphere) :
    spherePoly p s = mixedEval (fun i => s.val i) p := by
  let E := ContinuousMap.evalAlgHom ℂ ℂ s
  change E ((aeval generators) p) = _
  rw [comp_aeval_apply]
  change aeval (E ∘ generators) p = aeval (Sum.elim (fun i => s.val i) (fun i => star (s.val i))) p
  apply congrArg (fun f : MixedIndex → ℂ => aeval f p)
  funext i;cases i <;> rfl

theorem star_polynomial (p : MixedPolynomial) : star (spherePoly p) ∈ spherePoly.range := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (star a),?_⟩;ext s;simp
  | add p q hp hq => rw [map_add,star_add];exact spherePoly.range.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,star_mul];apply spherePoly.range.mul_mem _ hp
    cases i with
    | inl j => exact ⟨X (.inr j),by ext s;simp [spherePoly_apply,mixedEval]⟩
    | inr j => exact ⟨X (.inl j),by ext s;simp [spherePoly_apply,mixedEval]⟩

def polynomialAlgebra : StarSubalgebra ℂ C(SevenSphere,ℂ) where
  toSubalgebra := spherePoly.range
  star_mem' := by rintro f ⟨p,rfl⟩;exact star_polynomial p

theorem polynomial_separates : polynomialAlgebra.SeparatesPoints := by
  intro x y h
  have hi : ∃ i : Fin 4, x.val i ≠ y.val i := by
    by_contra! he; exact h (Subtype.ext (PiLp.ext he))
  obtain ⟨i,hi⟩ := hi
  refine ⟨_, ⟨coord i, ⟨X (.inl i),aeval_X generators _⟩,rfl⟩,hi⟩

/-- In particular every continuous complex-valued angular function can be
uniformly approximated by a single mixed polynomial. -/
theorem dense_sphere_polynomials : DenseRange spherePoly := by
  rw [DenseRange, dense_iff_closure_eq]
  change closure (polynomialAlgebra : Set C(SevenSphere,ℂ)) = Set.univ
  rw [←StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ polynomial_separates]
  rfl

end AdS4CFT3.SpherePolynomialDensity
