import AdS4CFT3.D4CollectiveCurvatureSpace

/-! # The vector–bivector mixed tensor at occupation three

After the determinant shift in Λ²E, the middle (2,1) and (1,2)
columns contain one hyperplane vector and one hyperplane bivector.
Dualizing only the bivector, a field of cone degree n is a three-index
polynomial T satisfying x_i T_i;jk=0 and x∧T_i=0. An ambient matrix A
represents it by T_i;jk=x_j A_ik−x_k A_ij; preserving the hyperplane
means precisely x_i A_ij=x_j a, not that each column is tangent.
We prove the matrix condition is necessary and sufficient, including
a constructive global homogeneous lift of every T. This avoids
assuming that local choices of normal complement glue holomorphically.
-/
noncomputable section
namespace AdS4CFT3.D4CollectiveMixedTensorCore
open MvPolynomial
open D4CollectiveSymmetricCore (F P H dotX)
open D4CollectiveDoubleKoszul (x divergence closed1 closed2)
open D4CollectiveCurvatureSpace (x_hom)

abbrev Three := F → F → F → P
abbrev MatrixP := F → F → P
abbrev Source (d : ℕ) := (F → F → H d) × H d

def multiply (i : F) {d : ℕ} (u : H d) : H (d+1) := ⟨x i*u.1,x_hom u.2 i⟩

def column {d : ℕ} (m : F → F → H d) (j : F) : H (d+1) :=
  ⟨dotX (fun i=>(m i j).1),D4CollectiveSymmetricCore.dot_hom fun i=>(m i j).2⟩

def compatibility (d : ℕ) : Source d →ₗ[ℂ] (F → H (d+1)) where
  toFun s j := column s.1 j - multiply j s.2
  map_add' a b := by
    funext j; apply Subtype.ext
    change dotX (fun i=>(a.1 i j).1+(b.1 i j).1)-x j*(a.2.1+b.2.1)=
      (dotX (fun i=>(a.1 i j).1)-x j*a.2.1)+(dotX (fun i=>(b.1 i j).1)-x j*b.2.1)
    rw [D4CollectiveSymmetricCore.dot_add]; ring
  map_smul' c a := by
    funext j; apply Subtype.ext
    change dotX (fun i=>c • (a.1 i j).1)-x j*(c • a.2.1)=
      c • (dotX (fun i=>(a.1 i j).1)-x j*a.2.1)
    rw [D4CollectiveSymmetricCore.dot_smul,mul_smul_comm,smul_sub]

abbrev Admissible (d : ℕ) := LinearMap.ker (compatibility d)

theorem condition {d : ℕ} (a : Admissible d) (j : F) :
    dotX (fun i=>(a.1.1 i j).1) = x j*a.1.2.1 :=
  sub_eq_zero.mp (congrArg (fun (p:F → H (d+1))=>(p j).1) (LinearMap.mem_ker.mp a.2))

def gradient {d : ℕ} (p : H (d+1)) (i : F) : H d :=
  ⟨pderiv i p.1,by simpa using p.2.pderiv (i:=i)⟩

theorem compatibility_onto (d : ℕ) : Function.Surjective (compatibility d) := by
  intro b
  let lift : Source d := (fun i j=>gradient (b j) i,0)
  have e : compatibility d lift = (((d+1:ℕ):ℂ)) • b := by
    funext j; apply Subtype.ext
    change dotX (fun i=>pderiv i (b j).1)-x j*0 = ((d+1:ℕ):ℂ) • (b j).1
    rw [mul_zero,sub_zero,D4CollectiveSymmetricCore.euler (b j).2]
  exact ⟨(((d+1:ℕ):ℂ))⁻¹ • lift,by
    rw [map_smul,e,inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero d)]⟩

def rowWedge (m : MatrixP) (i j k : F) : P := x j*m i k-x k*m i j

structure Conditions (n : ℕ) (t : Three) : Prop where
  homogeneous : ∀ i j k, (t i j k).IsHomogeneous n
  alternating : ∀ i j k, t i j k = - t i k j
  wedge : ∀ i, closed2 (t i)
  tangent : ∀ j k, dotX (fun i=>t i j k)=0

def space (n : ℕ) : Submodule ℂ Three where
  carrier := {t | Conditions n t}
  zero_mem' := {
    homogeneous := fun _ _ _=>(H n).zero_mem
    alternating := by intros; simp
    wedge := by intros i j k l; simp
    tangent := by intros; simp [dotX] }
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i j k => (ha.homogeneous i j k).add (hb.homogeneous i j k),?_,?_,?_⟩
    · intro i j k; change a i j k + b i j k = -(a i k j + b i k j)
      rw [ha.alternating i j k,hb.alternating i j k]; abel
    · intro i j k l; simp only [Pi.add_apply]
      linear_combination ha.wedge i j k l + hb.wedge i j k l
    · intro j k; change dotX (fun i=>a i j k+b i j k)=0
      rw [D4CollectiveSymmetricCore.dot_add,ha.tangent,hb.tangent,add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨fun i j k=>(H n).smul_mem c (ha.homogeneous i j k),?_,?_,?_⟩
    · intro i j k; exact (congrArg (c • ·) (ha.alternating i j k)).trans (smul_neg _ _)
    · intro i j k l; simp only [Pi.smul_apply,mul_smul_comm,← smul_sub,← smul_add,
        ha.wedge i j k l,smul_zero]
    · intro j k; change dotX (fun i=>c • a i j k)=0
      rw [D4CollectiveSymmetricCore.dot_smul,ha.tangent,smul_zero]

theorem dot_coeff (p : P) (v : F → P) :
    dotX (fun i=>p*v i) = p*dotX v := by
  unfold dotX; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem normal_wedge (m : MatrixP) (j k : F) :
    dotX (fun i=>rowWedge m i j k) =
      x j*dotX (fun i=>m i k)-x k*dotX (fun i=>m i j) := by
  simp only [rowWedge,D4CollectiveSymmetricCore.dot_sub,dot_coeff]

def value {d : ℕ} (a : Admissible d) : MatrixP := fun i j=>(a.1.1 i j).1

theorem admissible_wedge {d : ℕ} (a : Admissible d) :
    Conditions (d+1) (rowWedge (value a)) := by
  refine ⟨fun i j k=>(H (d+1)).sub_mem (x_hom (a.1.1 i k).2 _) (x_hom (a.1.1 i j).2 _),
    ?_,?_,?_⟩
  · intro i j k; simp only [rowWedge]; abel
  · intro i j k l; simp only [rowWedge]; ring
  · intro j k; rw [normal_wedge]; unfold value; rw [condition,condition]; ring

def represent (d : ℕ) : Admissible d →ₗ[ℂ] space (d+1) where
  toFun a := ⟨rowWedge (value a),admissible_wedge a⟩
  map_add' a b := by
    apply Subtype.ext; funext i j k
    change x j*((a.1.1 i k).1+(b.1.1 i k).1)-x k*((a.1.1 i j).1+(b.1.1 i j).1)=
      (x j*(a.1.1 i k).1-x k*(a.1.1 i j).1)+(x j*(b.1.1 i k).1-x k*(b.1.1 i j).1)
    ring
  map_smul' c a := by
    apply Subtype.ext; funext i j k
    change x j*(c • (a.1.1 i k).1)-x k*(c • (a.1.1 i j).1)=
      c • (x j*(a.1.1 i k).1-x k*(a.1.1 i j).1)
    rw [mul_smul_comm,mul_smul_comm,smul_sub]

/-- Fiberwise matrix primitive without choosing a local chart. -/
def antideriv (t : Three) (i j : F) := divergence (fun k=>t i k j)

theorem antideriv_hom {d : ℕ} {t : Three} (h : Conditions (d+1) t) (i j : F) :
    (antideriv t i j).IsHomogeneous d := by
  simpa [antideriv] using D4CollectiveDoubleKoszul.div_hom (fun k=>h.homogeneous i k j)

theorem row_reconstruct {d : ℕ} {t : Three} (h : Conditions (d+1) t) (i j k : F) :
    rowWedge (antideriv t) i j k=((d:P)+3)*t i j k := by
  have e := D4CollectiveDoubleKoszul.two_exact (h.homogeneous i) (h.alternating i) (h.wedge i) j k
  push_cast at e
  unfold rowWedge antideriv; linear_combination -e

def traceNormal (t : Three) (j : F) := dotX (fun i=>antideriv t i j)

theorem traceNormal_hom {d : ℕ} {t : Three} (h : Conditions (d+1) t) (j : F) :
    (traceNormal t j).IsHomogeneous (d+1) :=
  D4CollectiveSymmetricCore.dot_hom (fun i=>antideriv_hom h i j)

theorem traceNormal_closed {d : ℕ} {t : Three} (h : Conditions (d+1) t) :
    closed1 (traceNormal t) := by
  intro j k
  change x j*dotX (fun i=>antideriv t i k)-x k*dotX (fun i=>antideriv t i j)=0
  rw [← normal_wedge]
  simp only [row_reconstruct h,dot_coeff,h.tangent,mul_zero]

/-- This scalar supplies the induced map on the quotient by the
hyperplane. Simply forcing it to zero would discard valid sections. -/
def quotientScalar (t : Three) := divergence (traceNormal t)

theorem quotientScalar_hom {d : ℕ} {t : Three} (h : Conditions (d+1) t) :
    (quotientScalar t).IsHomogeneous d := by
  simpa [quotientScalar] using D4CollectiveDoubleKoszul.div_hom (traceNormal_hom h)

def lifted (d : ℕ) (t : space (d+1)) : Source d :=
  (fun i j=> ((d:ℂ)+4) • ⟨antideriv t.1 i j,antideriv_hom t.2 i j⟩,
   ⟨quotientScalar t.1,quotientScalar_hom t.2⟩)

theorem lifted_admissible (d : ℕ) (t : space (d+1)) : lifted d t ∈ Admissible d := by
  apply LinearMap.mem_ker.mpr; funext j; apply Subtype.ext
  change dotX (fun i=>((d:ℂ)+4) • antideriv t.1 i j)-x j*quotientScalar t.1=0
  rw [D4CollectiveSymmetricCore.dot_smul,MvPolynomial.smul_eq_C_mul]
  have eq := D4CollectiveDoubleKoszul.one_exact (traceNormal_hom t.2) (traceNormal_closed t.2) j
  push_cast at eq
  change _ - x j * divergence (traceNormal t.1) = 0
  change _ * traceNormal t.1 j - _ = 0
  simp only [map_add,map_natCast,map_ofNat]
  linear_combination eq

def normalization (d : ℕ) : ℂ := ((d:ℂ)+4)*((d:ℂ)+3)
theorem norm_ne (d : ℕ) : normalization d ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (by omega : d+4≠0)) (by exact_mod_cast (by omega : d+3≠0))

theorem lift_recovers (d : ℕ) (t : space (d+1)) :
    represent d ⟨lifted d t,lifted_admissible d t⟩ = normalization d • t := by
  apply Subtype.ext; funext i j k
  change x j*(((d:ℂ)+4) • antideriv t.1 i k)-
    x k*(((d:ℂ)+4) • antideriv t.1 i j) = normalization d • t.1 i j k
  rw [mul_smul_comm,mul_smul_comm,← smul_sub]
  change _ • rowWedge (antideriv t.1) i j k = _
  rw [row_reconstruct t.2]
  simp only [normalization,MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_ofNat]
  ring

theorem onto (d : ℕ) : Function.Surjective (represent d) := by
  intro t; refine ⟨(normalization d)⁻¹ • ⟨lifted d t,lifted_admissible d t⟩,?_⟩
  rw [map_smul,lift_recovers,inv_smul_smul₀ (norm_ne d)]

theorem degree_zero : space 0 = ⊥ := by
  apply eq_bot_iff.mpr; intro t h
  change t=0; funext i j k
  have e := D4CollectiveDoubleKoszul.two_exact (h.homogeneous i) (h.alternating i)
    (h.wedge i) j k
  have z (l : F) : divergence (fun k=>t i k l)=0 := by
    unfold divergence; apply Finset.sum_eq_zero; intro k _
    exact D4CollectiveSymmetricCore.zero_deriv ⟨_,h.homogeneous i k l⟩ k
  simp only [z,mul_zero,sub_zero,Nat.cast_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

end AdS4CFT3.D4CollectiveMixedTensorCore
#print axioms AdS4CFT3.D4CollectiveMixedTensorCore.compatibility_onto
#print axioms AdS4CFT3.D4CollectiveMixedTensorCore.onto
