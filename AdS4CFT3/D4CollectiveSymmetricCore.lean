import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # Symmetric-square normal constraint: explicit contracting homotopy

Two vector excitations in the different external-spin columns transform
as `ker(f) ⊗ ker(f)`, after subtracting the Berry determinant twist.
Their symmetric component is not just the square of the single-vector
degeneracy: the *same* f acts in both slots at each point. Here we solve
the symmetric normal constraint in homogeneous coordinates. For positive
polynomial degree d, contraction Sym² ℂ⁴ ⊗ Sᵈ → ℂ⁴ ⊗ Sᵈ⁺¹ is onto via
a concrete symmetrized-gradient minus Hessian operator. At d=0 this
ceases to be onto and instead has zero kernel. No division by d is
used in that exceptional case.
-/

noncomputable section
namespace AdS4CFT3.D4CollectiveSymmetricCore
open MvPolynomial
abbrev F := Fin 4
abbrev P := MvPolynomial F ℂ
abbrev H (n : ℕ) := homogeneousSubmodule F ℂ n

/-- Ten upper-triangular entries; these are amplitudes, not a count of
formal states. No off-diagonal normalization is absorbed. -/
def unpack {A : Type*} (u : Fin 10 → A) : F → F → A :=
  ![![u 0,u 1,u 2,u 3],![u 1,u 4,u 5,u 6],
    ![u 2,u 5,u 7,u 8],![u 3,u 6,u 8,u 9]]

def pack {A : Type*} (t : F → F → A) : Fin 10 → A :=
  ![t 0 0,t 0 1,t 0 2,t 0 3,t 1 1,t 1 2,t 1 3,t 2 2,t 2 3,t 3 3]

theorem symmetric {A : Type*} (u : Fin 10 → A) (i j : F) :
    unpack u i j = unpack u j i := by fin_cases i <;> fin_cases j <;> rfl

theorem independent {A : Type*} (u : Fin 10 → A) : pack (unpack u) = u := by
  funext i; fin_cases i <;> rfl

theorem reconstruct {A : Type*} (t : F → F → A) (h : ∀ i j, t i j = t j i) :
    unpack (pack t) = t := by
  funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact h _ _

theorem map_unpack {A B : Type*} (φ : A → B) (u : Fin 10 → A) (i j : F) :
    φ (unpack u i j) = unpack (fun k => φ (u k)) i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem map₂_unpack {A B C : Type*} (φ : A → B → C)
    (u : Fin 10 → A) (v : Fin 10 → B) (i j : F) :
    φ (unpack u i j) (unpack v i j) = unpack (fun k => φ (u k) (v k)) i j := by
  fin_cases i <;> fin_cases j <;> rfl

def dotX (a : F → P) : P := ∑ i, X i * a i

theorem dot_add (a b : F → P) :
    dotX (fun i => a i+b i) = dotX a + dotX b := by
  simp [dotX, mul_add, Finset.sum_add_distrib]

theorem dot_sub (a b : F → P) :
    dotX (fun i => a i-b i) = dotX a - dotX b := by
  simp [dotX, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul (s : ℂ) (a : F → P) :
    dotX (fun i => s • a i) = s • dotX a := by
  simp [dotX, mul_smul_comm, Finset.smul_sum]

theorem dot_hom {d : ℕ} {a : F → P} (ha : ∀ i, (a i).IsHomogeneous d) :
    (dotX a).IsHomogeneous (d+1) := by
  apply (homogeneousSubmodule F ℂ (d+1)).sum_mem
  intro i _
  rw [mul_comm]
  exact (ha i).mul (isHomogeneous_X ℂ i)

theorem euler {d : ℕ} {p : P} (h : p.IsHomogeneous d) :
    dotX (fun i => pderiv i p) = (d:ℂ) • p := by
  rw [dotX, h.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

theorem gradient_dot (a : F → P) (j : F) :
    pderiv j (dotX a) = a j + dotX (fun i => pderiv j (a i)) := by
  classical
  simp [dotX, map_sum, pderiv_mul, pderiv_X, Pi.single_apply, ite_mul,
    Finset.sum_add_distrib, add_comm]

def corrected (d : ℕ) (a : F → P) (i j : F) : P :=
  ((d:ℂ)+1) • (pderiv i (a j) + pderiv j (a i)) -
    pderiv i (pderiv j (dotX a))

theorem corrected_symm (d : ℕ) (a : F → P) (i j : F) :
    corrected d a i j = corrected d a j i := by
  rw [corrected, corrected, add_comm (pderiv i (a j)), pderiv_comm i j]

theorem corrected_hom (d : ℕ) (a : F → P) (ha : ∀ i, (a i).IsHomogeneous (d+1)) (i j : F) :
    (corrected d a i j).IsHomogeneous d := by
  have h1 : (pderiv i (a j)).IsHomogeneous d := by simpa using (ha j).pderiv (i:=i)
  have h2 : (pderiv j (a i)).IsHomogeneous d := by simpa using (ha i).pderiv (i:=j)
  have h3 : (pderiv j (dotX a)).IsHomogeneous (d+1) := by
    simpa using (dot_hom ha).pderiv (i:=j)
  have h4 : (pderiv i (pderiv j (dotX a))).IsHomogeneous d := by
    simpa using h3.pderiv (i:=i)
  exact (homogeneousSubmodule F ℂ d).sub_mem
    ((homogeneousSubmodule F ℂ d).smul_mem _ (h1.add h2)) h4

theorem homotopy (d : ℕ) (a : F → P) (ha : ∀ i, (a i).IsHomogeneous (d+1)) (j : F) :
    dotX (fun i => corrected d a i j) = ((d:ℂ)*((d:ℂ)+1)) • a j := by
  have h : (pderiv j (dotX a)).IsHomogeneous (d+1) := by
    simpa using (dot_hom ha).pderiv (i:=j)
  simp only [corrected, dot_sub, dot_smul, dot_add]
  rw [euler (ha j), euler h, gradient_dot]
  push_cast
  module

/-- Tensor contraction evaluated on a fixed degree. -/
def contraction (d : ℕ) : (Fin 10 → H d) →ₗ[ℂ] (F → H (d+1)) where
  toFun u j := ⟨dotX (fun i => (unpack u i j).1), dot_hom fun i => (unpack u i j).2⟩
  map_add' a b := by
    funext j; apply Subtype.ext
    change dotX (fun i => (unpack (fun k=>a k+b k) i j).1) = _
    simp_rw [← map₂_unpack (·+·)]
    exact dot_add _ _
  map_smul' c a := by
    funext j; apply Subtype.ext
    change dotX (fun i => (unpack (fun k=>c • a k) i j).1) = _
    simp_rw [← map_unpack (c • ·)]
    exact dot_smul _ _

def lift (d : ℕ) (a : F → H (d+1)) : Fin 10 → H d :=
  pack fun i j => ⟨corrected d (fun l=>(a l).1) i j, corrected_hom d _ (fun l=>(a l).2) i j⟩

theorem reconstruct_lift (d : ℕ) (a : F → H (d+1)) (i j : F) :
    (unpack (lift d a) i j).1 = corrected d (fun l=>(a l).1) i j := by
  let t : F → F → H d := fun k l => ⟨corrected d (fun q=>(a q).1) k l, corrected_hom d _ (fun q=>(a q).2) k l⟩
  have h (k l : F) : t k l = t l k := Subtype.ext (corrected_symm d (fun q => (a q).1) k l)
  exact congrArg Subtype.val (congrFun (congrFun (reconstruct t h) i) j)

theorem scaled_inverse (d : ℕ) (a : F → H (d+1)) :
    contraction d (lift d a) = ((d:ℂ)*((d:ℂ)+1)) • a := by
  funext j; apply Subtype.ext
  change dotX (fun i => (unpack (lift d a) i j).1) = _
  simp only [reconstruct_lift]
  exact homotopy d _ (fun l => (a l).2) j

theorem onto {d : ℕ} (hd : 0 < d) : Function.Surjective (contraction d) := by
  intro a
  have nonzero : (d:ℂ)*((d:ℂ)+1) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast hd.ne'
    · exact_mod_cast Nat.succ_ne_zero d
  refine ⟨((d:ℂ)*((d:ℂ)+1))⁻¹ • lift d a, ?_⟩
  rw [map_smul, scaled_inverse, inv_smul_smul₀ nonzero]

/-- Constants cannot be horizontal over *every* hyperplane. This
exception is why the right inverse must not be divided by d at d=0. -/
theorem zero_deriv (a : H 0) (j : F) : pderiv j a.1 = 0 := by
  have h := a.2
  change a.1.IsHomogeneous 0 at h
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h,pderiv_C]

theorem degree_zero : LinearMap.ker (contraction 0) = ⊥ := by
  apply eq_bot_iff.mpr
  intro b hb
  change b = 0
  have hx : ∀ i j, unpack b i j = 0 := by
    intro i j
    have e : dotX (fun t => (unpack b t j).1) = 0 :=
      congrArg (fun a : F → H 1 => (a j).1) hb
    have q := gradient_dot (fun t => (unpack b t j).1) i
    rw [e, map_zero] at q
    simp only [zero_deriv, dotX, mul_zero, Finset.sum_const_zero, add_zero] at q
    exact Subtype.ext q.symm
  have h : unpack b = (fun _ _ => 0) := funext fun i => funext (hx i)
  rw [← independent b, h]
  funext k
  fin_cases k <;> rfl

end AdS4CFT3.D4CollectiveSymmetricCore
#print axioms AdS4CFT3.D4CollectiveSymmetricCore.onto
#print axioms AdS4CFT3.D4CollectiveSymmetricCore.degree_zero
