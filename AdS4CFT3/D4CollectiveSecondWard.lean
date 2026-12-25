import AdS4CFT3.D4CollectiveBoundarySymbols

/-! # The double Ward symbol and its normalized homogeneous primitive

Two scalar-to-fermion replacements contribute a mixed second flavor
derivative with one antisymmetric polarization in each Ward operation.
Independently symmetrizing or antisymmetrizing the marked fermion
flavors selects its external-spin singlet/triplet part. The statement
here is about the pure two-insertion projection, not the full action of
the supercharge on a fermion, which can generate other operators.
The mixed cross term is essential: the singlet and triplet homotopy
constants differ by two, even at degree zero. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSecondWard
open MvPolynomial
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (Two Four divergence x first potential doubleWedge)
open D4CollectiveDoubleKoszul (div_radial div_coordinate div_sub div_add)
open D4CollectiveCurvatureSpace (x_hom)

def leftClosed (s : Two) : Prop := ∀ j,divergence (fun i=>s i j)=0
def rightClosed (s : Two) : Prop := ∀ i,divergence (s i)=0

def inner (s : Two) (j k l : F) := x k*s j l-x l*s j k

theorem div_inner {s : Two} (h : leftClosed s) (k l : F) :
    divergence (fun i=>inner s i k l)=s k l-s l k := by
  simp only [inner,div_sub,div_coordinate,h l,h k,mul_zero,add_zero]

theorem div_inner_other {d : ℕ} {s : Two} (hs : ∀ i j,(s i j).IsHomogeneous d)
    (h : rightClosed s) (i l : F) :
    divergence (fun k=>inner s i k l)=((d:P)+3)*s i l := by
  simp only [inner,div_sub,div_radial _ (hs i l),div_coordinate,h i,mul_zero,add_zero]
  ring

theorem first_wedge {d : ℕ} {s : Two} (hs : ∀ i j,(s i j).IsHomogeneous d)
    (h : leftClosed s) (j k l : F) :
    first (doubleWedge s) j k l=((d:P)+4)*inner s j k l-x j*(s k l-s l k) := by
  have sh : (inner s j k l).IsHomogeneous (d+1) :=
    (H (d+1)).sub_mem (x_hom (hs j l) k) (x_hom (hs j k) l)
  change divergence (fun i=>x i*inner s j k l-x j*inner s i k l)=_
  rw [div_sub,div_radial _ sh,div_coordinate,div_inner h]
  push_cast; ring

theorem div_multiple (c : ℂ) (v : F→P) :
    divergence (fun i=>C c*v i)=C c*divergence v := by
  simp [divergence,pderiv_C_mul,Finset.mul_sum]

theorem euler_double {d : ℕ} {s : Two} (hs : ∀ i j,(s i j).IsHomogeneous d)
    (L : leftClosed s) (R : rightClosed s) (i j : F) :
    potential (doubleWedge s) i j=((d:P)+4)*((d:P)+3)*s i j -(s i j-s j i) := by
  have c : C ((d:ℂ)+4)=((d:P)+4) := by simp only [map_add,map_natCast,map_ofNat]
  simp only [potential,first_wedge hs L,div_sub,← c,div_multiple,div_inner_other hs R,
    div_coordinate,L j,R j]
  ring_nf

theorem symmetric_recovery {d : ℕ} {s : Two} (hs : ∀ i j,(s i j).IsHomogeneous d)
    (L : leftClosed s) (sy : ∀ i j,s i j=s j i) (i j : F) :
    potential (doubleWedge s) i j=((d:P)+4)*((d:P)+3)*s i j := by
  have R : rightClosed s := by
    intro i; change divergence (fun j=>s i j)=0
    simpa only [show (fun j=>s i j)=(fun j=>s j i) from funext (sy i)] using L i
  rw [euler_double hs L R,sy j i,sub_self,sub_zero]

theorem skew_recovery {d : ℕ} {s : Two} (hs : ∀ i j,(s i j).IsHomogeneous d)
    (L : leftClosed s) (sy : ∀ i j,s i j= -s j i) (i j : F) :
    potential (doubleWedge s) i j=((d:P)+5)*((d:P)+2)*s i j := by
  have R : rightClosed s := by
    intro i
    change divergence (fun j=>s i j)=0
    rw [show (fun j=>s i j)=(fun j=> -s j i) from funext (sy i)]
    simp only [divergence,map_neg,Finset.sum_neg_distrib]
    change -divergence (fun j=>s j i)=0
    rw [L,neg_zero]
  rw [euler_double hs L R,sy j i]; ring

/-- Finite two-Ward inputs need no choice of angular coordinates.
The derivative indices k,l are summed, the surviving marked flavor
indices i,j are retained. -/
def raw (p : Four) (i j : F) := divergence (fun l=>divergence (fun k=>p k i l j))

theorem raw_eq (p : Four) : raw p=potential p := rfl

def alternated (p : Four) (i j k l : F) :=
  (p i j k l-p j i k l)-(p i j l k-p j i l k)

theorem alternate_pairs (p : Four) (i j k l : F) :
    alternated p i j k l = -alternated p j i k l ∧
    alternated p i j k l = -alternated p i j l k := by
  constructor <;> simp only [alternated] <;> abel

theorem potential_right {r : Four} (alt : ∀ i j k l,r i j k l= -r i j l k) :
    rightClosed (potential r) := by
  intro i
  apply D4CollectiveBoundarySymbols.antisym_divergence
  intro k l
  simp only [first,divergence,← Finset.sum_neg_distrib,← map_neg]
  apply Finset.sum_congr rfl; intro t _; rw [alt t i k l]

theorem transpose_potential (r : Four) (i j : F) :
    potential (fun a b c d=>r c d a b) i j=potential r j i := by
  simp only [potential,first,divergence,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  rw [pderiv_comm]

theorem potential_left {r : Four} (alt : ∀ i j k l,r i j k l= -r j i k l) :
    leftClosed (potential r) := by
  have A : ∀ i j k l,(fun a b c d=>r c d a b) i j k l=
      -(fun a b c d=>r c d a b) i j l k := fun _ _ _ _=>alt _ _ _ _
  have H:=potential_right A
  intro j; have e:=H j
  change divergence (fun i=>potential (fun a b c d=>r c d a b) j i)=0 at e
  simpa only [transpose_potential] using e

theorem doubleWard_constraints (p : Four) :
    leftClosed (raw (alternated p)) ∧ rightClosed (raw (alternated p)) :=
  ⟨potential_left (fun i j k l=>(alternate_pairs p i j k l).1),
   potential_right (fun i j k l=>(alternate_pairs p i j k l).2)⟩

/-- A concrete pair-antisymmetric raw source whose alternating
projection is exactly x∧₁x∧₂s, including its relative signs. -/
def source (s : Two) (i j k l : F) := x i*x k*s j l

theorem source_identity (s : Two) : alternated (source s)=doubleWedge s := by
  funext i j k l; simp only [alternated,source,doubleWedge]; ring

theorem source_degree {d : ℕ} {s : Two} (h : ∀ i j,(s i j).IsHomogeneous d)
    (i j k l : F) : (source s i j k l).IsHomogeneous (d+2) := by
  rw [source,mul_assoc]
  exact x_hom (x_hom (h j l) k) i

theorem symmetric_ward {d : ℕ} {s : Two} (hs : ∀ i j,(s i j).IsHomogeneous d)
    (L : leftClosed s) (sy : ∀ i j,s i j=s j i) (i j : F) :
    raw (alternated (source s)) i j=((d:P)+4)*((d:P)+3)*s i j := by
  rw [raw_eq,source_identity,symmetric_recovery hs L sy]

theorem triplet_ward {d : ℕ} {s : Two} (hs : ∀ i j,(s i j).IsHomogeneous d)
    (L : leftClosed s) (sy : ∀ i j,s i j= -s j i) (i j : F) :
    raw (alternated (source s)) i j=((d:P)+5)*((d:P)+2)*s i j := by
  rw [raw_eq,source_identity,skew_recovery hs L sy]

end AdS4CFT3.D4CollectiveSecondWard
#print axioms AdS4CFT3.D4CollectiveSecondWard.symmetric_ward
#print axioms AdS4CFT3.D4CollectiveSecondWard.triplet_ward
