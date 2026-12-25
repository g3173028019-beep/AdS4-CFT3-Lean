import AdS4CFT3.MellinOddKKChargeValuation
/-!
# Finite exact identity certificates for charge-resolved rational functions

Agreement at several integer charges is not a proof of an arbitrary-spin
Mellin formula. Once sound degree certificates and regular sample values
are supplied, however, *more points than the cross-polynomial degree*
do certify the entire rational germ. This criterion is useful for checking
larger descendant rows without evaluating polynomial gcds by kernel
reduction. It does not assert that any unverified concrete row meets the
degree or sample requirements.
-/
namespace AdS4CFT3.MellinOddKKFiniteChargeIdentity
open Polynomial Finset Filter
open MellinChargePolynomialKernel MellinChargeGermCertificate
open MellinOddKKChargeValuation (headTerm headTerm_spec oddCharge)

def deg (a:P):ℕ:=(headTerm a).map Prod.fst |>.getD 0

theorem deg_correct (a:P):deg a=(poly a).natDegree := by
  cases h:headTerm a with
  | none =>
    have Z:=headTerm_spec a;rw [h] at Z
    simp [deg,h,Z]
  | some t =>
    obtain ⟨n,c⟩:=t
    have S:=headTerm_spec a;rw [h] at S
    simp [deg,h,S.2.1]

def bound (A B:RF):ℕ:=max (deg A.num+deg B.den) (deg B.num+deg A.den)

noncomputable def cross (A B:RF):ℚ[X] :=
  poly A.num*poly B.den - poly B.num*poly A.den

theorem degree_bound (A B:RF):(cross A B).natDegree≤bound A B := by
  unfold cross bound
  simp only [deg_correct]
  exact (natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)

/-- Regularity is tested at the actual sample charge, not just as a
statement about the denominator being a nonzero polynomial. -/
def regular (A:RF) (p:ℚ):Prop:=MellinChargePolynomialKernel.eval p A.den≠0

theorem root_at {A B:RF} {p:ℚ} (ha:regular A p) (hb:regular B p)
    (eq:A.at p=B.at p) : (cross A B).IsRoot p := by
  unfold cross IsRoot
  simp only [eval_sub,eval_mul,eval_poly]
  exact sub_eq_zero.mpr ((div_eq_div_iff ha hb).mp eq)

/-- Strict inequality is essential: D distinct zeros can occur for a
nonzero degree-D polynomial. -/
theorem cross_zero_of_samples {A B:RF} (S:Finset ℚ) (n:bound A B<S.card)
    (H:∀p∈S,regular A p ∧ regular B p ∧ A.at p=B.at p) : cross A B=0 := by
  by_contra z
  have sub:S.val⊆(cross A B).roots:=by
    intro p hp
    obtain ⟨a,b,h⟩:=H p hp
    exact (mem_roots z).mpr (root_at a b h)
  have u:=card_le_degree_of_subset_roots sub
  exact (not_le_of_gt n) (u.trans (degree_bound _ _))

/-- Equality at every regular charge, including noninteger ones and
the infinitely many odd charges absent from the finite input. -/
theorem regular_equality {A B:RF} (E:cross A B=0) {p:ℚ} (ha:regular A p) (hb:regular B p) :
    A.at p=B.at p := by
  have z:=congrArg (fun P:ℚ[X]=>P.eval p) E
  simp only [cross,eval_sub,eval_mul,eval_poly,eval_zero,sub_eq_zero] at z
  exact (div_eq_div_iff ha hb).mpr z

theorem agree_germs {A B:RF} (ha:A.safe) (hb:B.safe) (E:cross A B=0) :
    A.at=ᶠ[atTop] B.at := by
  filter_upwards [eventually_nonzero ha,eventually_nonzero hb] with p pa pb
  exact regular_equality E pa pb

/-- A finite replay contract for an actual certified symbolic primary
entry. If sample evaluations were obtained from the pointwise physical
code, the caller must also certify their agreement with the rational
entry on that sample set: germ equality alone does not justify that. -/
theorem physical_germ {e:Entry} {B:RF} (hb:B.safe) (S:Finset ℚ)
    (n:bound e.rf B<S.card)
    (H:∀p∈S,regular e.rf p ∧ regular B p ∧ e.rf.at p=e.phys p ∧ e.phys p=B.at p) :
    e.phys=ᶠ[atTop]B.at := by
  refine e.sound.2.symm.trans (agree_germs e.sound.1 hb (cross_zero_of_samples S n ?_))
  intro p hp
  obtain ⟨u,v,s,t⟩:=H p hp
  exact ⟨u,v,s.trans t⟩

/-- Rectangular degree information from a separate structural argument
is enough. It need not predict which powers actually cancel. -/
theorem conservative {A B:RF} {nuA deA nuB deB:ℕ} (a:deg A.num≤nuA) (b:deg A.den≤deA)
    (u:deg B.num≤nuB) (v:deg B.den≤deB) (S:Finset ℚ)
    (enough:max (nuA+deB) (nuB+deA)<S.card)
    (H:∀p∈S,regular A p ∧ regular B p ∧ A.at p=B.at p) : cross A B=0 := by
  apply cross_zero_of_samples S _ H
  exact lt_of_le_of_lt (max_le_max (Nat.add_le_add a v) (Nat.add_le_add u b)) enough

/-- Successive physical labels give distinct charge nodes, so counting
a finite replay batch really supplies distinct polynomial roots. -/
theorem odd_injective:Function.Injective oddCharge := by
  intro x y h
  unfold oddCharge at h
  exact_mod_cast (show (x:ℚ)=(y:ℚ) by linarith)

def oddNodes (start count:ℕ):Finset ℚ :=
  (range count).image (fun k=>oddCharge (start+k))

theorem oddNodes_card (start count:ℕ):(oddNodes start count).card=count := by
  unfold oddNodes
  rw [card_image_of_injective]
  · exact card_range _
  · intro i j h
    have E:=odd_injective h;omega

theorem physical_nodes {A B:RF} (start:ℕ) (count:ℕ) (more:bound A B<count)
    (check:∀k,k<count→let p:=oddCharge (start+k); regular A p ∧ regular B p ∧ A.at p=B.at p) :
    cross A B=0 := by
  apply cross_zero_of_samples (oddNodes start count) (by rwa [oddNodes_card])
  intro p hp
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hp
  exact check k (mem_range.mp hk)

#print axioms physical_germ
#print axioms physical_nodes
end AdS4CFT3.MellinOddKKFiniteChargeIdentity
