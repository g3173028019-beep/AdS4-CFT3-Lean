import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
/-! # Detecting labeled operators on the finite-brane orbit
The free locus in position space detects every polynomial coefficient.
One explicit polynomial test also separates each distinct labeling of
a regular position. At a wall it instead selects all permutations of
the coincident labels, as it must; the conclusion is not continued
through a vanishing Vandermonde denominator. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
abbrev Position (N:ℕ):=Fin N→ℂ
abbrev State (N:ℕ):=MvPolynomial (Fin N) ℂ
abbrev Group (N:ℕ):=Equiv.Perm (Fin N)
variable {N:ℕ}

/-- Using both orientations avoids imposing a color ordering. -/
def discriminant (N:ℕ):State N:=
  ∏i:Fin N,∏j∈univ.erase i,(X i-X j:State N)

theorem discriminant_nonzero (N:ℕ):discriminant N≠0:=by
  unfold discriminant;apply Finset.prod_ne_zero_iff.mpr;intro i _
  apply Finset.prod_ne_zero_iff.mpr;intro j hj
  exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne (mem_erase.mp hj).1.symm)

theorem discriminant_detects (x:Position N):
    MvPolynomial.eval x (discriminant N)≠0 ↔ Function.Injective x:=by
  simp only [discriminant,map_prod,map_sub,MvPolynomial.eval_X,Finset.prod_ne_zero_iff]
  constructor
  · intro h i j eq
    by_contra ne
    exact h i (mem_univ _) j (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩) (sub_eq_zero.mpr eq)
  · intro h i _ j hj
    exact sub_ne_zero.mpr (h.ne (mem_erase.mp hj).1.symm)

theorem regular_points_determine (f:State N)
    (vanish:∀x:Position N,Function.Injective x→MvPolynomial.eval x f=0):f=0:=by
  have e:discriminant N*f=0:=by
    apply MvPolynomial.funext;intro x
    rw [map_mul,map_zero]
    by_cases regular:Function.Injective x
    · rw [vanish x regular,mul_zero]
    · rw [not_ne_iff.mp (fun nz=>regular ((discriminant_detects x).mp nz)),zero_mul]
  exact (mul_eq_zero.mp e).resolve_left (discriminant_nonzero N)

def levels (x:Position N):Finset ℂ:=univ.image x
theorem belongs_to_levels (x:Position N)(i:Fin N):x i∈levels x:=mem_image.mpr ⟨i,mem_univ _,rfl⟩

/-- Interpolates the position values, not the labels. If levels coincide
the identical factors must not occur in the denominator. -/
def colorWindow (x:Position N)(i:Fin N)(z:ℂ):State N:=
  ∏t∈(levels x).erase z,C (z-t)⁻¹*(X i-C t)
def orbitWindow (x u:Position N):State N:=∏i:Fin N,colorWindow x i (u i)

theorem window_on_node (x u:Position N)(i:Fin N)(hu:u i∈levels x)(z:ℂ):
    MvPolynomial.eval u (colorWindow x i z)=if u i=z then 1 else 0:=by
  rw [colorWindow,map_prod]
  split_ifs with h
  · apply Finset.prod_eq_one;intro t ht
    simp only [map_mul,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,h]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (mem_erase.mp ht).1.symm)
  · apply Finset.prod_eq_zero (mem_erase.mpr ⟨h,hu⟩);simp

theorem select_orbit (x u v:Position N)(hu:∀i,u i∈levels x):
    MvPolynomial.eval u (orbitWindow x v)=if u=v then 1 else 0:=by
  rw [orbitWindow,map_prod]
  by_cases same:u=v
  · subst v;simp [window_on_node x u _ (hu _) _]
  · rw [if_neg same]
    obtain ⟨i,hi⟩:∃i,u i≠v i:=by by_contra! con;exact same (funext con)
    apply Finset.prod_eq_zero (mem_univ i)
    rw [window_on_node x u _ (hu _) _,if_neg hi]

theorem labeled_orbit_delta (x:Position N)(regular:Function.Injective x)(g h:Group N):
    MvPolynomial.eval (x∘h) (orbitWindow x (x∘g))=if h=g then 1 else 0:=by
  rw [select_orbit x (x∘h) (x∘g) (fun i=>belongs_to_levels x (h i))]
  have eq:x∘h=x∘g ↔ h=g:=by
    constructor
    · intro same;apply Equiv.ext;intro i;exact regular (congrFun same i)
    · rintro rfl;rfl
  simp only [eq]

#print axioms regular_points_determine
#print axioms labeled_orbit_delta
end AdS4CFT3.M2CherednikPBW
