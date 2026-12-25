import AdS4CFT3.D4FluxActualFermionCentralCharacter
import AdS4CFT3.D4FluxActualScalarNullBidegreeCount

/-! # Explicit all-residue finite Fock polynomial shell counts

The actual semispinor occupation label contributes its
precise Hopf weight. The eight actual null coordinate
exponents independently split into four positive and four
negative coordinates. At degree n the resolved shell
character condition is therefore just
k | a−(n−a)+w_b(s)−m, where s is an actual Fock ket and
the two exponent bidegrees are a and n−a.

Construct the actual exponent label bijection. Its fibers
have the explicit product of two ordinary binomial counts.
Together with the true finite mono-Dirac primitive and
transverse rank-nullity, this computes every charged
spinor KK multiplicity without any Weyl branching table.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionBidegreeShellCount
open D4FluxActualFermionCentralCharacter (fockWeight character)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxActualScalarNullBidegreeCount
open D4FluxActualFormHomogeneousShellRank (ExDegree)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

abbrev Shell (b:Bool) (n k:ℕ) (m:ℤ):=
  {x:Ket×ExDegree n // (k:ℤ)∣character b x.1 x.2.1-m}
abbrev Label (b:Bool) (n k:ℕ) (m:ℤ):=
  {x:Ket×Fin (n+1) // (k:ℤ)∣(x.2.val:ℤ)-((n-x.2.val:ℕ):ℤ)+fockWeight b x.1-m}

abbrev Pieces {b:Bool} {n k:ℕ} {m:ℤ} (x:Label b n k m):=
  ExDegree4 x.1.2.val × ExDegree4 (n-x.1.2.val)

theorem label_bound {b:Bool} {n k:ℕ} {m:ℤ} (x:Label b n k m):x.1.2.val≤n:=by
  exact Nat.le_of_lt_succ x.1.2.isLt

def joinShell (b:Bool) (n k:ℕ) (m:ℤ) (x:Σl:Label b n k m,Pieces l):Shell b n k m:=
  ⟨(x.1.1.1,⟨join (x.2.1.1,x.2.2.1),by
    rw [degree_split,split_join,x.2.1.2,x.2.2.2]
    exact Nat.add_sub_of_le (label_bound x.1)⟩),by
      change (k:ℤ)∣character b x.1.1.1 (join (x.2.1.1,x.2.2.1))-m
      unfold character
      rw [weight_split,split_join,x.2.1.2,x.2.2.2]
      exact x.1.2⟩

theorem shell_first_degree {b:Bool} {n k:ℕ} {m:ℤ} (x:Shell b n k m):
    (split x.1.2.1).1.degree≤n:=by
  have H:=degree_split x.1.2.1
  rw [x.1.2.2] at H
  omega

theorem shell_second_degree {b:Bool} {n k:ℕ} {m:ℤ} (x:Shell b n k m):
    (split x.1.2.1).2.degree=n-(split x.1.2.1).1.degree:=by
  have H:=degree_split x.1.2.1
  rw [x.1.2.2] at H
  omega

def shellLabel (b:Bool) (n k:ℕ) (m:ℤ) (x:Shell b n k m):Label b n k m:=
  ⟨(x.1.1,⟨(split x.1.2.1).1.degree,Nat.lt_succ_of_le (shell_first_degree x)⟩),by
    have H:=x.2
    unfold character at H
    rw [weight_split,shell_second_degree x] at H
    exact H⟩

def splitShell (b:Bool) (n k:ℕ) (m:ℤ) (x:Shell b n k m):Σl:Label b n k m,Pieces l:=
  ⟨shellLabel b n k m x,⟨⟨(split x.1.2.1).1,rfl⟩,
    ⟨(split x.1.2.1).2,shell_second_degree x⟩⟩⟩

theorem join_split_shell (b:Bool) (n k:ℕ) (m:ℤ) (x:Shell b n k m):
    joinShell b n k m (splitShell b n k m x)=x:=by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact join_split x.1.2.1

theorem join_shell_inj (b:Bool) (n k:ℕ) (m:ℤ):Function.Injective (joinShell b n k m):=by
  intro x y H
  rcases x with ⟨l,x⟩
  rcases y with ⟨r,y⟩
  have E:l.1.1=r.1.1:=congrArg (fun z:Shell b n k m=>z.1.1) H
  have G:join (x.1.1,x.2.1)=join (y.1.1,y.2.1):=
    congrArg (fun z:Shell b n k m=>z.1.2.1) H
  have J:=congrArg split G
  rw [split_join,split_join] at J
  have A:l.1.2.val=r.1.2.val:=by
    have Q:=congrArg (fun z:Ex4×Ex4=>z.1.degree) J
    exact x.1.2.symm.trans (Q.trans y.1.2)
  have L:l=r:=Subtype.ext (Prod.ext E (Fin.ext A))
  subst r
  have Q:x=y:=Prod.ext (Subtype.ext (congrArg Prod.fst J)) (Subtype.ext (congrArg Prod.snd J))
  subst y
  rfl

def shellEquiv (b:Bool) (n k:ℕ) (m:ℤ):
    (Σl:Label b n k m,Pieces l)≃Shell b n k m:=
  Equiv.ofBijective (joinShell b n k m)
    ⟨join_shell_inj b n k m,fun x=>⟨splitShell b n k m x,join_split_shell b n k m x⟩⟩

def explicitShell (b:Bool) (n k:ℕ) (m:ℤ):ℕ:=
  ∑l:Label b n k m,(l.1.2.val+3).choose 3*(n-l.1.2.val+3).choose 3

theorem exact_shell_count (b:Bool) (n k:ℕ) (m:ℤ):
    Fintype.card (Shell b n k m)=explicitShell b n k m:=by
  rw [←Fintype.card_congr (shellEquiv b n k m),Fintype.card_sigma]
  unfold explicitShell
  apply Finset.sum_congr rfl
  intro l _
  rw [Fintype.card_prod,count4,count4]

end D4FluxActualFermionBidegreeShellCount
#print axioms AdS4CFT3.D4FluxActualFermionBidegreeShellCount.exact_shell_count
