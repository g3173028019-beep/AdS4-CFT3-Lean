import AdS4CFT3.RankOneBFHaar
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The lowest C_{μab} wave: actual three-index exterior Hopf character

The real Cartesian three-form coefficients complexify as the exterior
cube of 4_{+1}⊕4̄_{−1}. Use strictly ordered triples with the determinant
evaluation itself (not a proposed degeneracy). Pullback by the unit Hopf
rotation on the three arguments multiplies each exterior basis tensor
by its weight. The finite deck average leaves 56 complex modes for k=1,
8 for k=3, and zero for every other quotient, including k=2,4.
The energy is 7/2; this removes the entire vector at the first massive
level of S⁷/ℤ₂ without removing it on S⁷/ℤ₃. This is for the C_{μab}
tower, not the isometry vectors from mixing gravity with C_{μνα}. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFormLensExterior
open RankOneBF (T ch rootMean)
open scoped BigOperators ComplexConjugate
abbrev Slot:=Fin 8
abbrev Triple:=Slot×Slot×Slot
abbrev Vec:=Slot→ℂ
def ordered (t:Triple):Prop:=t.1<t.2.1 ∧t.2.1<t.2.2
instance (t:Triple):Decidable (ordered t):=inferInstanceAs (Decidable (_∧_))
def keys:Finset Triple:=Finset.univ.filter ordered
def individual (i:Slot):ℤ:=if i.val<4 then 1 else -1
def weight (t:Triple):ℤ:=individual t.1+individual t.2.1+individual t.2.2
def fiber (q:ℤ):Finset Triple:=keys.filter (fun t=>weight t=q)
set_option maxRecDepth 6000 in
theorem counts : (fiber 3).card=4 ∧(fiber 1).card=24 ∧(fiber (-1)).card=24 ∧(fiber (-3)).card=4 :=by decide
theorem supported (t:Triple):weight t=3 ∨weight t=1 ∨weight t= -1 ∨weight t= -3:=by
  simp only [weight,individual];split_ifs <;>decide
def basis (t:Triple) (x y v:Vec):ℂ:=
    x t.1*(y t.2.1*v t.2.2-y t.2.2*v t.2.1)
  - x t.2.1*(y t.1*v t.2.2-y t.2.2*v t.1)
  + x t.2.2*(y t.1*v t.2.1-y t.2.1*v t.1)
theorem antisym₁ (t:Triple) (x y v:Vec):basis t y x v= -basis t x y v:=by unfold basis;ring
theorem antisym₂ (t:Triple) (x y v:Vec):basis t x v y= -basis t x y v:=by unfold basis;ring
def action (z:ℂ) (x:Vec):Vec:=fun i=>z^(individual i)*x i
theorem pullback (z:ℂ) (Z:z≠0) (t:Triple) (x y v:Vec):
    basis t (action z x) (action z y) (action z v)=z^(weight t)*basis t x y v := by
  simp only [basis,action,weight,zpow_add₀ Z];ring
/-- These are the actual complex-linear and conjugate-linear Cartesian
coordinate forms on ℂ⁴. In particular the dimension-eight complexified
tangent calculation does not replace the physical seven-sphere by S¹⁵. -/
abbrev Physical:=Fin 4→ℂ
def index (i:Slot):Fin 4:=⟨i.val%4,Nat.mod_lt _ (by decide)⟩
def coords (x:Physical):Vec:=fun i=>if i.val<4 then x (index i) else star (x (index i))
def rotate (z:ℂ) (x:Physical):Physical:=fun j=>z*x j
theorem coords_rotate (z:ℂ) (Z:star z=z⁻¹) (x:Physical):coords (rotate z x)=action z (coords x):=by
  funext j;by_cases h:j.val<4 <;>simp [coords,rotate,action,individual,h,Z,mul_comm]
def wave (t:Triple) (x u v:Physical):ℂ:=basis t (coords x) (coords u) (coords v)
theorem transforms (z:ℂ) (Z:z≠0) (U:star z=z⁻¹) (t:Triple) (x u v:Physical):
    wave t (rotate z x) (rotate z u) (rotate z v)=z^(weight t)*wave t x u v:=by
  simp only [wave,coords_rotate z U,pullback z Z]
def average (k:ℕ) (t:Triple) (x u v:Physical):ℂ:=
  (k:ℂ)⁻¹*∑j∈Finset.range k,(RankOneBF.unitRoot k^(weight t))^j*wave t x u v
theorem coefficient (k:ℕ) [NeZero k] (t:Triple) (x u v:Physical):
    average k t x u v=if (k:ℤ)∣weight t then wave t x u v else 0:=by
  rw [average,←Finset.sum_mul,←mul_assoc,RankOneBF.unit_filter];split_ifs <;>simp
def allowed (k:ℕ):Finset Triple:=keys.filter (fun t=>(k:ℤ)∣weight t)
theorem full:keys.card=56:=by decide
theorem divide_one (k:ℕ):(k:ℤ)∣(1:ℤ) ↔k=1:=by exact_mod_cast Nat.dvd_one
theorem divide_three (k:ℕ):(k:ℤ)∣(3:ℤ) ↔k=1 ∨k=3:=by
  have H:k∣3 ↔k=1 ∨k=3:=Nat.dvd_prime (by decide)
  exact_mod_cast H
theorem only_three (k:ℕ) (N:k≠1) (t:Triple):
    ((k:ℤ)∣weight t) ↔k=3 ∧(weight t=3 ∨weight t= -3) := by
  rcases supported t with h|h|h|h <;>rw [h] <;>
    simp [Int.dvd_neg,divide_one,divide_three,N]
theorem quotient (k:ℕ):(allowed k).card=if k=1 then 56 else if k=3 then 8 else 0:=by
  by_cases K:k=1
  · subst k;simp [allowed,full]
  by_cases T:k=3
  · subst k;decide
  · have z:allowed k=∅:=by
      ext t;simp [allowed,only_three k K,T]
    simp [z,K,T]
abbrev Sector (k:ℕ):= {t:Triple // t∈allowed k}→ℂ
theorem independent_coefficients (k:ℕ):
    Module.finrank ℂ (Sector k)=if k=1 then 56 else if k=3 then 8 else 0 :=by
  simpa [Sector,Module.finrank_pi_fintype] using quotient k
theorem polarizations (k:ℕ):3*Module.finrank ℂ (Sector k)=if k=1 then 168 else if k=3 then 24 else 0:=by
  rw [independent_coefficients];split_ifs <;>decide
end AdS4CFT3.D4FluxTwoFormLensExterior
#print axioms AdS4CFT3.D4FluxTwoFormLensExterior.transforms
#print axioms AdS4CFT3.D4FluxTwoFormLensExterior.independent_coefficients
