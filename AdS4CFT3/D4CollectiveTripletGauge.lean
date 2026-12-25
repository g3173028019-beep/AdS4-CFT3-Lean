import AdS4CFT3.D4CollectiveSecondWard
import AdS4CFT3.D4CollectiveCurvatureAnalytic

/-! # Antisymmetric two-mark flavor tensors and the bulk spin triplet

After oriented volume-dualization the boundary divergence condition
becomes the ordinary closedness of a homogeneous polynomial two-form.
Radial contraction maps that closed form to a transverse moving
vector; exterior differentiation divided by d+2 is its explicit
inverse. The resulting vector represents an actual global holomorphic
section of W⊗O(d+1), including the Berry determinant shift relating
this to the equal-spin two-Goldstino sector at flux d+2. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveTripletGauge
open MvPolynomial
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (divergence)
open D4CollectiveCurvatureAnalytic (dual dual_involutive dual_add dual_smul)
open D4GoldstinoKoszul (skew pull one two up)
def form {d : ℕ} (b : Fin 6→H d) (i j : F) : P := (skew b i j).1

theorem form_alt {d : ℕ} (b : Fin 6→H d) (i j : F) : form b i j= -form b j i :=
  congrArg Subtype.val (D4GoldstinoKoszul.skew_alt b i j)

theorem form_add {d : ℕ} (a b : Fin 6→H d) (i j : F) :
    form (a+b) i j=form a i j+form b i j := congrArg Subtype.val (D4GoldstinoKoszul.skew_add a b i j)

theorem form_smul {d : ℕ} (c : ℂ) (a : Fin 6→H d) (i j : F) :
    form (c • a) i j=c • form a i j := congrArg Subtype.val (D4GoldstinoKoszul.skew_smul c a i j)

theorem faithful {d : ℕ} {a b : Fin 6→H d} (h : form a=form b) : a=b := by
  have sk : skew a=skew b := by
    funext i j; apply Subtype.ext; exact congrFun (congrFun h i) j
  simpa only [D4GoldstinoKoszul.pull_skew] using congrArg pull sk

def derivative {d : ℕ} (b : Fin 6→H d) (i j k : F) :=
  pderiv i (form b j k)-pderiv j (form b i k)+pderiv k (form b i j)

def closed {d : ℕ} (b : Fin 6→H d) : Prop := ∀ i j k,derivative b i j k=0

def conserved {d : ℕ} (b : Fin 6→H d) : Prop := ∀ j,divergence (fun i=>form b i j)=0

/-- Four exterior coordinates determine an alternating three-form. -/
private theorem sorted_zero (D : F→F→F→P)
    (ab : ∀ i j k,D i j k= -D j i k) (bc : ∀ i j k,D i j k= -D i k j)
    (a : D 1 2 3=0) (b : D 0 2 3=0) (c : D 0 1 3=0) (d : D 0 1 2=0) :
    ∀ i j k,D i j k=0 := by
  have aa (i k : F) : D i i k=0 := by
    have t : (2:P)*D i i k=0 := by linear_combination ab i i k
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  have bb (i j : F) : D i j j=0 := by
    have t : (2:P)*D i j j=0 := by linear_combination bc i j j
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  have increasing (i j k : F) (ij : i≤j) (jk : j≤k) : D i j k=0 := by
    rcases lt_or_eq_of_le ij with ij|rfl
    · rcases lt_or_eq_of_le jk with jk|rfl
      · have choices : ∀ i j k : F,i<j → j<k → (i=0 ∧ j=1 ∧ k=2) ∨
          (i=0 ∧ j=1 ∧ k=3) ∨ (i=0 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=2 ∧ k=3) := by decide
        rcases choices i j k ij jk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption
      · exact bb _ _
    · exact aa _ _
  have first_ordered (i j k : F) (ij : i≤j) : D i j k=0 := by
    by_cases jk:j≤k
    · exact increasing _ _ _ ij jk
    · rw [bc i j k]
      by_cases ik:i≤k
      · rw [increasing i k j ik (le_of_not_ge jk),neg_zero]
      · rw [ab i k j,increasing k i j (le_of_not_ge ik) ij,neg_zero,neg_zero]
  intro i j k
  by_cases ij:i≤j
  · exact first_ordered _ _ _ ij
  · rw [ab i j k,first_ordered j i k (le_of_not_ge ij),neg_zero]

theorem conservation_closed {d : ℕ} (b : Fin 6→H d) :
    conserved b ↔ closed (dual b) := by
  let D:=derivative (dual b)
  let L (j : F):=divergence (fun i=>form b i j)
  have four : D 1 2 3= -L 0 ∧ D 0 2 3=L 1 ∧ D 0 1 3= -L 2 ∧ D 0 1 2=L 3 := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [D,L,derivative,dual,form,skew,divergence,Fin.sum_univ_four] <;> abel
  have ab (i j k : F) : D i j k= -D j i k := by
    simp only [D,derivative]; rw [form_alt _ j i,map_neg]; abel
  have bc (i j k : F) : D i j k= -D i k j := by
    simp only [D,derivative]; rw [form_alt _ k j,map_neg]; abel
  constructor
  · intro C i j k
    have h0:=C 0; have h1:=C 1; have h2:=C 2; have h3:=C 3
    change L 0=0 at h0; change L 1=0 at h1; change L 2=0 at h2; change L 3=0 at h3
    have s0:=four.1; have s1:=four.2.1; have s2:=four.2.2.1; have s3:=four.2.2.2
    rw [h0,neg_zero] at s0; rw [h1] at s1; rw [h2,neg_zero] at s2; rw [h3] at s3
    change D i j k=0
    exact sorted_zero D ab bc s0 s1 s2 s3 i j k
  · intro c j
    change L j=0
    have s0:=c 1 2 3; have s1:=c 0 2 3; have s2:=c 0 1 3; have s3:=c 0 1 2
    change D 1 2 3=0 at s0; change D 0 2 3=0 at s1; change D 0 1 3=0 at s2; change D 0 1 2=0 at s3
    fin_cases j
    · change L 0=0; exact neg_eq_zero.mp (four.1.symm.trans s0)
    · exact four.2.1.symm.trans s1
    · change L 2=0; exact neg_eq_zero.mp (four.2.2.1.symm.trans s2)
    · exact four.2.2.2.symm.trans s3

def fixed (d : ℕ) : Submodule ℂ (Fin 6→H d) where
  carrier := {b | conserved b}
  zero_mem' := by intro j; apply D4CollectiveDoubleKoszul.div_zero;intro i;fin_cases i <;> fin_cases j <;> rfl
  add_mem' := by intro a b ha hb j; simp only [form_add,D4CollectiveDoubleKoszul.div_add,ha j,hb j,add_zero]
  smul_mem' := by
    intro c a ha j; simp only [form_smul,MvPolynomial.smul_eq_C_mul,D4CollectiveSecondWard.div_multiple,ha j,mul_zero]

theorem up_at {d : ℕ} (v : F→H (d+1)) (i j : F) :
    form (up d v) i j=pderiv i (v j).1-pderiv j (v i).1 := by
  simp only [form,up,D4GoldstinoKoszul.skew_diff,Submodule.coe_sub,D4GoldstinoKoszul.pd]

theorem d_squared {d : ℕ} (v : F→H (d+1)) : closed (up d v) := by
  intro i j k; simp only [derivative,up_at,map_sub]
  rw [pderiv_comm i j,pderiv_comm i k,pderiv_comm j k]; abel

theorem first_cartan {d : ℕ} (b : Fin 6→H d) (c : closed b) (i j : F) :
    form (up d (two d b)) i j=((d:P)+2)*form b i j := by
  rw [up_at]
  change pderiv i (∑ k,X k*form b k j)-pderiv j (∑ k,X k*form b k i)=_
  rw [D4GoldstinoKoszul.product_rule,D4GoldstinoKoszul.product_rule,form_alt b j i]
  have swap (k : F) : pderiv i (form b k j)-pderiv j (form b k i)=pderiv k (form b i j) := by
    have e:=c k i j; unfold derivative at e; linear_combination -e
  have S : (∑ k,X k*pderiv i (form b k j))-(∑ k,X k*pderiv j (form b k i))=
      (d:P)*form b i j := by
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub,swap]
    have eq:=(skew b i j).2.sum_X_mul_pderiv
    simpa only [form,nsmul_eq_mul] using eq
  linear_combination S

theorem cartan {d : ℕ} (b : Fin 6→H d) (c : closed b) :
    up d (two d b)=((d:ℂ)+2) • b := by
  apply faithful; funext i j
  rw [first_cartan b c,form_smul,MvPolynomial.smul_eq_C_mul]
  simp only [map_add,map_natCast,map_ofNat]

def toVector (d : ℕ) : fixed d →ₗ[ℂ] LinearMap.ker (one (d+1)) where
  toFun b:=⟨two d (dual b.1),D4GoldstinoKoszul.square_zero _ _⟩
  map_add' a b:=by apply Subtype.ext; change two d (dual (a.1+b.1))=_;rw [dual_add,map_add];rfl
  map_smul' c a:=by apply Subtype.ext;change two d (dual (c • a.1))=_;rw [dual_smul,map_smul];rfl

theorem injective (d : ℕ) : Function.Injective (toVector d) := by
  intro a b H
  have eq : two d (dual a.1)=two d (dual b.1) := congrArg Subtype.val H
  have mk:=congrArg (up d) eq
  rw [cartan _ ((conservation_closed _).mp a.2),cartan _ ((conservation_closed _).mp b.2)] at mk
  have n : (d:ℂ)+2≠0 := by exact_mod_cast (by omega : d+2≠0)
  have e:dual a.1=dual b.1 := by simpa only [inv_smul_smul₀ n] using congrArg (((d:ℂ)+2)⁻¹ • ·) mk
  exact Subtype.ext (by simpa only [dual_involutive] using congrArg dual e)

theorem onto (d : ℕ) : Function.Surjective (toVector d) := by
  intro v
  let b := dual (up d v.1)
  have hb : b∈fixed d := by
    apply (conservation_closed b).mpr; rw [show dual b=up d v.1 from dual_involutive _]
    exact d_squared v.1
  have h : toVector d ⟨b,hb⟩=((d:ℂ)+2) • v := by
    apply Subtype.ext; change two d (dual (dual (up d v.1)))=_
    rw [dual_involutive]; exact D4GoldstinoKoszul.homotopy d _ v.2
  refine ⟨((d:ℂ)+2)⁻¹ • ⟨b,hb⟩,?_⟩
  rw [map_smul,h,inv_smul_smul₀ (by exact_mod_cast (by omega : d+2≠0))]

def equivalence (d : ℕ) : fixed d ≃ₗ[ℂ] D4CollectiveAnalytic.TangentSections ((d+1:ℕ):ℤ) :=
  (LinearEquiv.ofBijective (toVector d) ⟨injective d,onto d⟩).trans (D4CollectiveAnalytic.tangentEquiv _)

theorem rank (d : ℕ) : 2*Module.finrank ℂ (fixed d)=(d+1)*(d+3)*(d+4) := by
  rw [(equivalence d).finrank_eq]
  simpa [Nat.add_assoc] using D4CollectiveAnalytic.tangent_rank (d+1)

end AdS4CFT3.D4CollectiveTripletGauge
#print axioms AdS4CFT3.D4CollectiveTripletGauge.equivalence
#print axioms AdS4CFT3.D4CollectiveTripletGauge.rank
