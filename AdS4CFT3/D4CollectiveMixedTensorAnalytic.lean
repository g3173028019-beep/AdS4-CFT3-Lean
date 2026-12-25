import AdS4CFT3.D4CollectiveCurvatureAnalytic
import AdS4CFT3.D4CollectiveMixedTensorMultiplicity

/-! # Actual holomorphic middle-column sections at level three

The middle-weight mixed tensor has one vector index and one
volume-dualized bivector. The normal test and the wedge test must hold
at the same punctured frame. We prove realization in both directions;
in particular no extra holomorphic solutions are missed by the
homogeneous polynomial calculation. The resulting signed twist is
N−1 because Λ²(Λ²W) contributes the factor det W. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveMixedTensorAnalytic
open MvPolynomial
open D4CollectiveSymmetricCore (F P H dotX)
open D4CollectiveDoubleKoszul (x)
open D4CollectiveCurvatureSpace (x_hom)
open D4CollectiveCurvatureAnalytic (wedgeAt)
open D4CollectiveMixedTensorCore (space Conditions)
open D4CollectiveAnalytic (realize zero_iff_vanish pairing)
open D4GoldstinoLevels (sections)
open DibaryonSections (NZ)

abbrev Field (d : ℤ) := F → F → F → sections d

structure Pointwise (d : ℤ) (a : Field d) : Prop where
  alternating : ∀ i j k, a i j k = -a i k j
  wedge : ∀ (z : NZ) i j k l, wedgeAt z.1 (fun u v=>(a i u v).1 z) j k l=0
  normal : ∀ (z : NZ) j k, pairing z.1 (fun i=>(a i j k).1 z)=0

def hol (d : ℤ) : Submodule ℂ (Field d) where
  carrier := {a | Pointwise d a}
  zero_mem' := {
    alternating := by intros; simp
    wedge := by intros; simp [wedgeAt]
    normal := by intros; simp [pairing] }
  add_mem' := by
    intro a b ha hb
    refine ⟨?_,?_,?_⟩
    · intro i j k; change a i j k+b i j k = -(a i k j+b i k j)
      rw [ha.alternating i j k,hb.alternating i j k]; abel
    · intro z i j k l; have aa := ha.wedge z i j k l; have bb := hb.wedge z i j k l
      change z.1 j*((a i k l).1 z+(b i k l).1 z)-z.1 k*((a i j l).1 z+(b i j l).1 z)+
        z.1 l*((a i j k).1 z+(b i j k).1 z)=0
      unfold wedgeAt at aa bb; linear_combination aa+bb
    · intro z j k
      change pairing z.1 ((fun i=>(a i j k).1 z)+(fun i=>(b i j k).1 z))=0
      rw [D4CollectiveAnalytic.pairing_add,ha.normal,hb.normal,add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨?_,?_,?_⟩
    · intro i j k; exact (congrArg (c • ·) (ha.alternating i j k)).trans (smul_neg _ _)
    · intro z i j k l; have e := ha.wedge z i j k l
      change z.1 j*(c*(a i k l).1 z)-z.1 k*(c*(a i j l).1 z)+z.1 l*(c*(a i j k).1 z)=0
      unfold wedgeAt at e; linear_combination c*e
    · intro z j k
      change pairing z.1 (c • (fun i=>(a i j k).1 z))=0
      rw [D4CollectiveAnalytic.pairing_smul,ha.normal,mul_zero]

def extend (n : ℕ) (a : Field n) (i j k : F) : P := ((realize n).symm (a i j k)).1
theorem extend_hom (n : ℕ) (a : Field n) (i j k : F) :
    (extend n a i j k).IsHomogeneous n := ((realize n).symm _).2

theorem extend_at (n : ℕ) (a : Field n) (z : NZ) (i j k : F) :
    eval z.1 (extend n a i j k)=(a i j k).1 z :=
  congrArg (fun (s:sections n)=>s.1 z) ((realize n).apply_symm_apply (a i j k))

theorem extend_conditions (n : ℕ) {a : Field n} (h : Pointwise n a) :
    Conditions n (extend n a) := by
  refine ⟨extend_hom n a,?_,?_,?_⟩
  · intro i j k; simp only [extend,h.alternating i j k,map_neg,Submodule.coe_neg]
  · intro i j k l
    let w : H (n+1) := ⟨x j*extend n a i k l-x k*extend n a i j l+x l*extend n a i j k,
      (H (n+1)).add_mem ((H (n+1)).sub_mem (x_hom (extend_hom n a i k l) _)
        (x_hom (extend_hom n a i j l) _)) (x_hom (extend_hom n a i j k) _)⟩
    have e : w=0 := (zero_iff_vanish (n+1) w).2 fun z=>by
      simpa only [w,map_add,map_sub,map_mul,x,eval_X,extend_at,wedgeAt] using h.wedge z i j k l
    exact congrArg Subtype.val e
  · intro j k
    let w : H (n+1) := ⟨dotX (fun i=>extend n a i j k),
      D4CollectiveSymmetricCore.dot_hom (fun i=>extend_hom n a i j k)⟩
    have e : w=0 := (zero_iff_vanish (n+1) w).2 fun z=>by
      simpa only [w,dotX,map_sum,map_mul,eval_X,extend_at,pairing] using h.normal z j k
    exact congrArg Subtype.val e

def state (n : ℕ) (a : space n) (i j k : F) : sections n :=
  realize n ⟨a.1 i j k,a.2.homogeneous i j k⟩

theorem state_pointwise (n : ℕ) (a : space n) : Pointwise n (state n a) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k; rw [state,state,← map_neg]; apply congrArg (realize n)
    exact Subtype.ext (a.2.alternating i j k)
  · intro z i j k l
    simpa only [wedgeAt,state,D4CollectiveAnalytic.realize_apply,map_add,map_sub,map_mul,
      map_zero,x,eval_X] using congrArg (eval z.1) (a.2.wedge i j k l)
  · intro z j k
    simpa only [pairing,state,D4CollectiveAnalytic.realize_apply,dotX,map_sum,map_mul,
      map_zero,eval_X] using congrArg (eval z.1) (a.2.tangent j k)

def equivalence (n : ℕ) : space n ≃ₗ[ℂ] hol n where
  toFun a := ⟨state n a,state_pointwise n a⟩
  invFun a := ⟨extend n a.1,extend_conditions n a.2⟩
  left_inv a := by
    apply Subtype.ext; funext i j k
    exact congrArg Subtype.val ((realize n).symm_apply_apply _)
  right_inv a := by
    apply Subtype.ext; funext i j k; exact (realize n).apply_symm_apply (a.1 i j k)
  map_add' a b := by
    apply Subtype.ext; funext i j k
    change realize n ⟨a.1 i j k+b.1 i j k,_⟩=state n a i j k+state n b i j k
    rw [state,state,← map_add]; rfl
  map_smul' c a := by
    apply Subtype.ext; funext i j k
    change realize n ⟨c • a.1 i j k,_⟩=c • state n a i j k
    rw [state,← map_smul]; rfl

theorem rank (n : ℕ) : 2*Module.finrank ℂ (hol n)=(n+1)*(3*n^2+6*n-8) := by
  rw [← (equivalence n).finrank_eq]
  exact D4CollectiveMixedTensorMultiplicity.rank n

theorem negative (k : ℕ) (hk : 0<k) : Subsingleton (hol (-(k:ℤ))) := by
  refine ⟨?_⟩; intro a b
  apply Subtype.ext; funext i j l
  have e := D4GoldstinoLevels.neg_sections k hk
  have z (v : sections (-(k:ℤ))) : (v.1 : NZ→ℂ)=0 := (eq_bot_iff.mp e) v.2
  exact Subtype.ext ((z _).trans (z _).symm)

theorem shifted (N r : ℕ) :
    2*Module.finrank ℂ (hol ((N:ℤ)-r))=(N-r+1)*(3*(N-r)^2+6*(N-r)-8) := by
  by_cases e : r≤N
  · rw [show (N:ℤ)-r=((N-r:ℕ):ℤ) by omega]; exact rank _
  · have e' : (N:ℤ)-r = -((r-N:ℕ):ℤ) := by omega
    rw [e',show N-r=0 by omega]
    letI := negative (r-N) (by omega)
    rw [Submodule.eq_bot_of_subsingleton (p:=hol (-((r-N:ℕ):ℤ))),finrank_bot] <;> decide

end AdS4CFT3.D4CollectiveMixedTensorAnalytic
#print axioms AdS4CFT3.D4CollectiveMixedTensorAnalytic.equivalence
#print axioms AdS4CFT3.D4CollectiveMixedTensorAnalytic.shifted
