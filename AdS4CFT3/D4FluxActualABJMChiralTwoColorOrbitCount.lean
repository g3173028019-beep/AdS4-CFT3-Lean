import AdS4CFT3.D4FluxActualABJMChiralSignedCoefficientBasis
import Mathlib.Data.Sym.Sym2.Card

/-! # Exact two-color signed chiral orbit count including repeated rows

At rank two the actual Weyl-invariant labels are unordered
pairs of allowed row labels, preserving total degree and
signed charge. Every allowed unordered pair has two ordered
lifts except a coincident pair, which has one. The exact
2×unordered = ordered + coincident identity follows by
actual fiber cardinality, including equal rows rather than
incorrectly dividing all ordered counts by two.
This applies to every symmetric allowed-pair constraint. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralTwoColorOrbitCount
open scoped Classical
variable {α:Type*} [Fintype α] [DecidableEq α]
abbrev Unordered (p:Sym2 α→Prop):={z:Sym2 α//p z}
abbrev Ordered (p:Sym2 α→Prop):={z:α×α//p (Sym2.mk.uncurry z)}
instance (p:Sym2 α→Prop):Fintype (Unordered p):=Fintype.ofFinite _
instance (p:Sym2 α→Prop):Fintype (Ordered p):=Fintype.ofFinite _
def quotientPair (p:Sym2 α→Prop) (z:Ordered p):Unordered p:=⟨Sym2.mk.uncurry z.val,z.property⟩
abbrev PairFiber (p:Sym2 α→Prop) (s:Unordered p):={z:Ordered p//quotientPair p z=s}
instance (p:Sym2 α→Prop) (s:Unordered p):Fintype (PairFiber p s):=Fintype.ofFinite _
def pairFiberEquiv (p:Sym2 α→Prop) (s:Unordered p):
    PairFiber p s≃{z:α×α//Sym2.mk.uncurry z=s.val} where
  toFun z:=⟨z.val.val,congrArg Subtype.val z.property⟩
  invFun z:=⟨⟨z.val,z.property.symm ▸ s.property⟩,Subtype.ext z.property⟩
  left_inv z:=rfl
  right_inv z:=rfl
theorem pair_fiber_card (p:Sym2 α→Prop) (s:Unordered p):
    Fintype.card (PairFiber p s)=if s.val.IsDiag then 1 else 2:=by
  rw [←Nat.card_eq_fintype_card,Nat.card_congr (pairFiberEquiv p s)]
  exact Sym2.ncard_mk_fiber s.val
abbrev diagRows (p:Sym2 α→Prop):={r:α//p (Sym2.diag r)}
instance (p:Sym2 α→Prop):Fintype (diagRows p):=Fintype.ofFinite _
def diagEquiv (p:Sym2 α→Prop):
    {s:Unordered p//s.val.IsDiag}≃diagRows p where
  toFun s:=⟨s.val.val.out.fst,by
    have E:=Sym2.mk_fst_out_snd_out s.val.val
    have H:=s.property
    rw [←E,Sym2.mk_isDiag_iff] at H
    have T:Sym2.diag s.val.val.out.fst=s.val.val:=by
      change Sym2.mk s.val.val.out.fst s.val.val.out.fst=s.val.val
      rwa [←H] at E
    exact T.symm ▸ s.val.property⟩
  invFun r:=⟨⟨Sym2.diag r.val,r.property⟩,by simp [Sym2.diag]⟩
  left_inv s:=by
    apply Subtype.ext
    apply Subtype.ext
    have E:=Sym2.mk_fst_out_snd_out s.val.val
    have H:=s.property
    rw [←E,Sym2.mk_isDiag_iff] at H
    rw [←H] at E
    exact E
  right_inv r:=by
    apply Subtype.ext
    have E:=Sym2.mk_fst_out_snd_out (Sym2.diag r.val)
    have H:=(Sym2.mk_eq_mk_iff (p:=(Sym2.diag r.val).out) (q:=(r.val,r.val))).mp E
    rcases H with H|H
    · exact congrArg Prod.fst H
    · exact congrArg Prod.fst H
theorem exact_two_color_orbit_count (p:Sym2 α→Prop):
    2*Fintype.card (Unordered p)=Fintype.card (Ordered p)+Fintype.card (diagRows p):=by
  have E:=Fintype.card_congr (Equiv.sigmaFiberEquiv (quotientPair p))
  change Fintype.card (Σs:Unordered p,PairFiber p s)=Fintype.card (Ordered p) at E
  rw [Fintype.card_sigma] at E
  simp_rw [pair_fiber_card] at E
  have J: Fintype.card (diagRows p)=((Finset.univ:Finset (Unordered p)).filter (fun s=>s.val.IsDiag)).card:=by
    rw [←Fintype.card_congr (diagEquiv p),Fintype.card_subtype]
  have H: (∑s:Unordered p,if s.val.IsDiag then (1:ℕ) else 2)+
      (∑s:Unordered p,if s.val.IsDiag then (1:ℕ) else 0)=2*Fintype.card (Unordered p):=by
    rw [←Finset.sum_add_distrib]
    have Z(s:Unordered p):(if s.val.IsDiag then (1:ℕ) else 2)+(if s.val.IsDiag then 1 else 0)=2:=by
      by_cases W:s.val.IsDiag <;>simp [W]
    simp_rw [Z]
    simp [mul_comm]
  rw [E,←Finset.sum_filter] at H
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at H
  rw [←J] at H
  exact H.symm
end AdS4CFT3.D4FluxActualABJMChiralTwoColorOrbitCount
#print axioms AdS4CFT3.D4FluxActualABJMChiralTwoColorOrbitCount.exact_two_color_orbit_count
