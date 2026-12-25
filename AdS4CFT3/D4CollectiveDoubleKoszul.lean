import AdS4CFT3.D4CollectiveSymmetricCore

/-! # Double Koszul descent for the *symmetric bivector* Goldstini

A dualized bivector transverse to the hyperplane normal f is a two-form
α with f∧α=0. In the mixed (1,1) occupation there are two such slots
with pair-exchange symmetry. Taking arbitrary primitives slot by slot
is not justified: differentiating the first closedness equation also
differentiates the coordinate normal in the second slot. We identify
the cross term with the algebraic Bianchi sum and prove it vanishes
from the simultaneous normal constraint and exchange symmetry. The
result is a symmetric potential of degree two less, with a fully
explicit double divergence and numerical homotopy factor. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveDoubleKoszul
open MvPolynomial
open D4CollectiveSymmetricCore (F P H)

def divergence (v : F → P) : P := ∑ i, pderiv i (v i)
def x (i : F) : P := X i

theorem div_add (u v : F → P) :
    divergence (fun i => u i+v i) = divergence u + divergence v := by
  simp [divergence, map_add, Finset.sum_add_distrib]

theorem div_sub (u v : F → P) :
    divergence (fun i => u i-v i) = divergence u - divergence v := by
  simp [divergence, map_sub, Finset.sum_sub_distrib]

theorem div_coordinate (j : F) (v : F → P) :
    divergence (fun i => x j * v i) = v j + x j * divergence v := by
  classical
  simp [divergence,x,pderiv_mul,pderiv_X,Pi.single_apply,ite_mul,
    Finset.sum_add_distrib, Finset.mul_sum, eq_comm, add_comm]

theorem div_radial (p : P) {n : ℕ} (hp : p.IsHomogeneous n) :
    divergence (fun i => x i*p) = ((n:P)+4) * p := by
  simp only [divergence,x,pderiv_mul,pderiv_X_self,one_mul,Finset.sum_add_distrib,
    hp.sum_X_mul_pderiv,Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem div_zero {v : F → P} (h : ∀ i, v i = 0) : divergence v = 0 := by
  simp only [divergence,h,map_zero,Finset.sum_const_zero]

theorem div_hom {n : ℕ} {u : F → P} (h : ∀ i, (u i).IsHomogeneous n) :
    (divergence u).IsHomogeneous (n-1) := by
  apply (homogeneousSubmodule F ℂ (n-1)).sum_mem
  intro i _
  exact (h i).pderiv

abbrev One := F → P
abbrev Two := F → F → P
abbrev Four := F → F → F → F → P

def closed1 (a : One) : Prop := ∀ i j, x i * a j - x j * a i = 0
def closed2 (a : Two) : Prop :=
  ∀ i j k, x i * a j k - x j * a i k + x k * a i j = 0

/-- In four ambient dimensions the Koszul primitive for a closed
one-form has denominator n+3; the two-form denominator is n+2. -/
theorem one_exact {n : ℕ} {a : One} (h : ∀ j, (a j).IsHomogeneous n)
    (c : closed1 a) (j : F) : ((n:P)+3) * a j = x j * divergence a := by
  have e := div_zero (fun i => c i j)
  rw [div_sub,div_radial (a j) (h j), div_coordinate] at e
  linear_combination e

theorem two_exact {n : ℕ} {a : Two} (h : ∀ i j, (a i j).IsHomogeneous n)
    (alt : ∀ i j, a i j = -a j i) (c : closed2 a) (j k : F) :
    ((n:P)+2) * a j k =
      x j * divergence (fun i=>a i k) - x k * divergence (fun i=>a i j) := by
  have e := div_zero (fun i => c i j k)
  rw [div_add,div_sub,div_radial (a j k) (h j k),div_coordinate,div_coordinate,
    alt k j] at e
  linear_combination e

structure Horizontal (n : ℕ) (r : Four) : Prop where
  homogeneous : ∀ i j k l, (r i j k l).IsHomogeneous n
  alternating : ∀ i j k l, r i j k l = -r j i k l
  exchange : ∀ i j k l, r i j k l = r k l i j
  closed : ∀ k l, closed2 (fun i j=>r i j k l)

theorem Horizontal.rightAlt {n : ℕ} {r : Four} (h : Horizontal n r) (i j k l : F) :
    r i j k l = -r i j l k := by
  rw [h.exchange i j k l, h.alternating k l i j,h.exchange l k i j]

theorem Horizontal.rightClosed {n : ℕ} {r : Four} (h : Horizontal n r) (i j : F) :
    closed2 (r i j) := by
  intro k l m
  rw [h.exchange i j l m, h.exchange i j k m, h.exchange i j k l]
  exact h.closed i j k l m

/-- Normally the Bianchi trace is a nontrivial fourth exterior component
of Sym²Λ² in four dimensions. Here it vanishes because each moving
hyperplane has complex dimension three. The algebraic cancellation
works on every affine cone direction without division by a coordinate. -/
theorem Horizontal.bianchi {n : ℕ} {r : Four} (h : Horizontal n r) (i j k l : F) :
    r i j k l - r i k j l + r i l j k = 0 := by
  have a := h.rightClosed i j i k l
  have b := h.rightClosed i k i j l
  have c := h.rightClosed i l i j k
  rw [h.exchange i k i j] at b
  rw [h.exchange i l i k,h.exchange i l i j] at c
  have e : x i * (r i j k l - r i k j l + r i l j k) = 0 := by
    linear_combination a-b+c
  exact (mul_eq_zero.mp e).resolve_left (X_ne_zero i)

/-- Divergence in the first block. -/
def first (r : Four) (j k l : F) : P := divergence fun i => r i j k l

def potential (r : Four) (j l : F) : P := divergence fun k => first r j k l

theorem first_hom {n : ℕ} {r : Four} (h : Horizontal n r) (j k l : F) :
    (first r j k l).IsHomogeneous (n-1) := div_hom fun i => h.homogeneous i j k l

theorem potential_hom {n : ℕ} {r : Four} (h : Horizontal n r) (j l : F) :
    (potential r j l).IsHomogeneous (n-2) := by
  have e := div_hom (fun k => first_hom h j k l)
  exact e

theorem first_alt {n : ℕ} {r : Four} (h : Horizontal n r) (j k l : F) :
    first r j k l = -first r j l k := by
  simp only [first,divergence,← Finset.sum_neg_distrib,← map_neg]
  apply Finset.sum_congr rfl; intro i _
  rw [h.rightAlt i j k l]

/-- This is the cross-derivative obstruction to iterating the homotopy;
it cannot be dropped on general double forms. -/
theorem first_stays_closed {n : ℕ} {r : Four} (h : Horizontal n r) (j : F) :
    closed2 (first r j) := by
  intro k l m
  have e := div_zero (fun i=>h.rightClosed i j k l m)
  rw [div_add,div_sub,div_coordinate,div_coordinate,div_coordinate,
    h.alternating k j l m,h.alternating l j k m,h.alternating m j k l] at e
  unfold first
  linear_combination e + h.bianchi j k l m

theorem potential_symmetric {n : ℕ} {r : Four} (h : Horizontal n r) (j l : F) :
    potential r j l = potential r l j := by
  simp only [potential,first,divergence,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  rw [h.exchange i j k l,pderiv_comm k i]

def doubleWedge (s : Two) (i j k l : F) : P :=
  x i*(x k*s j l - x l*s j k) - x j*(x k*s i l-x l*s i k)

theorem double_reconstruct {n : ℕ} {r : Four} (h : Horizontal n r) (i j k l : F) :
    (((n:P)+2)*((n-1:ℕ)+2:P)) * r i j k l =
      doubleWedge (potential r) i j k l := by
  have a := two_exact (fun u v=>h.homogeneous u v k l)
    (fun u v=>h.alternating u v k l) (h.closed k l) i j
  have b := two_exact (first_hom h j) (first_alt h j) (first_stays_closed h j) k l
  have c := two_exact (first_hom h i) (first_alt h i) (first_stays_closed h i) k l
  change ((n:P)+2) * r i j k l = x i * first r j k l - x j * first r i k l at a
  change (((n-1:ℕ):P)+2) * first r j k l = x k * potential r j l - x l * potential r j k at b
  change (((n-1:ℕ):P)+2) * first r i k l = x k * potential r i l - x l * potential r i k at c
  unfold doubleWedge
  linear_combination (((n-1:ℕ):P)+2) * a + x i * b - x j * c

end AdS4CFT3.D4CollectiveDoubleKoszul
#print axioms AdS4CFT3.D4CollectiveDoubleKoszul.Horizontal.bianchi
#print axioms AdS4CFT3.D4CollectiveDoubleKoszul.double_reconstruct
