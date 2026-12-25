import AdS4CFT3.TwistedABJMCyclicFixedHolonomies
/-! # Exhaustion of the unordered center-fixed two-node Bethe solutions
Two Weyl groups permute the two Cartan lists independently. Treat each
as a finite set, rather than carrying along a spurious identification
of the eigenvalue at gauge node one with an eigenvalue at node two.
For each regular finite nonzero set in a node all roots over a powered
point appear. Powered spectra therefore classify the fixed Bethe rows
by an actual bijection (not merely an injection of trial vacua). -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}{ω:ℂ}

def setRows (k:ℕ)(τ:ℂ)(Y:Flavors)(U V:Finset ℂ):Prop:=
  (∀x∈U,x^k*(∏y∈V,matter Y (y/x))=1)∧(∀y∈V,τ*(y^k*(∏x∈U,matter Y (y/x)))=1)
def setRegular (Y:Flavors)(U V:Finset ℂ):Prop:=∀x∈U,∀y∈V,regular Y (y/x)

theorem unordered_lower_product (h:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(V:Finset ℂ)(nv:noZero V)(x:ℂ):
    (∏y∈allLifts ω d hd V,matter Y (y/x))=∏b∈V,matter (powered d Y) (b/x^d):=by
  let e:=Equiv.ofBijective (labelledUpper h hd nv) (labels_bijective h hd nv)
  have eq:=e.prod_comp (fun z:allLifts ω d hd V=>matter Y (z.val/x))
  change (∏p:V×Fin d,matter Y (sheet ω p.2 (nthChoice d hd p.1.val)/x))=
    ∏z:allLifts ω d hd V,matter Y (z.val/x) at eq
  have move(b:V)(s:Fin d):sheet ω s (nthChoice d hd b.val)/x=sheet ω s (nthChoice d hd b.val/x):=by
    unfold sheet;ring
  rw [←Finset.prod_coe_sort,←eq,Fintype.prod_prod_type]
  simp only [move,all_scattering_cycles h hd,div_pow,nth_valid]
  exact Finset.prod_coe_sort V (fun b=>matter (powered d Y) (b/x^d))

theorem unordered_upper_product (h:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(U:Finset ℂ)(nu:noZero U)(y:ℂ):
    (∏x∈allLifts ω d hd U,matter Y (y/x))=∏a∈U,matter (powered d Y) (y^d/a):=by
  let e:=Equiv.ofBijective (labelledUpper h hd nu) (labels_bijective h hd nu)
  have eq:=e.prod_comp (fun z:allLifts ω d hd U=>matter Y (y/z.val))
  change (∏p:U×Fin d,matter Y (y/sheet ω p.2 (nthChoice d hd p.1.val)))=
    ∏z:allLifts ω d hd U,matter Y (y/z.val) at eq
  have move(a:U)(s:Fin d):y/sheet ω s (nthChoice d hd a.val)=sheet ω⁻¹ s (y/nthChoice d hd a.val):=by
    simp only [sheet,div_eq_mul_inv,mul_inv_rev,inv_pow];ring
  rw [←Finset.prod_coe_sort,←eq,Fintype.prod_prod_type]
  simp only [move,all_scattering_cycles h.inv hd,div_pow,nth_valid]
  exact Finset.prod_coe_sort U (fun a=>matter (powered d Y) (y^d/a))

theorem classified_set_rows (h:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)(U V:Finset ℂ)
    (nu:noZero U)(nv:noZero V):
    setRows (d*κ) τ Y (allLifts ω d hd U) (allLifts ω d hd V)↔setRows κ τ (powered d Y) U V:=by
  unfold setRows;simp only [unordered_lower_product h hd Y V nv,unordered_upper_product h hd Y U nu,pow_mul,
    upper_mem h hd nu,upper_mem h hd nv]
  constructor
  · rintro ⟨a,b⟩;constructor
    · intro p hp;have e:=a (nthChoice d hd p) (by simpa only [nth_valid] using hp);simpa only [nth_valid] using e
    · intro q hq;have e:=b (nthChoice d hd q) (by simpa only [nth_valid] using hq);simpa only [nth_valid] using e
  · rintro ⟨a,b⟩;exact ⟨fun x hx=>a _ hx,fun y hy=>b _ hy⟩

theorem classified_set_regularity (h:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(U V:Finset ℂ)
    (nu:noZero U)(nv:noZero V):
    setRegular Y (allLifts ω d hd U) (allLifts ω d hd V)↔setRegular (powered d Y) U V:=by
  constructor
  · intro reg p hp q hq
    let x:=nthChoice d hd p;let y:=nthChoice d hd q
    have hm:∀s:Fin d,regular Y (sheet ω s (y/x)):=by
      intro s;have mul(s:Fin d):sheet ω s (y/x)=sheet ω s y/x:=by unfold sheet;ring
      rw [mul];apply reg
      · exact (upper_mem h hd nu _).mpr (by simpa only [x,nth_valid] using hp)
      · exact (upper_mem h hd nv _).mpr (by simpa only [forget_sheet h,y,nth_valid] using hq)
    simpa only [div_pow,x,y,nth_valid] using (no_hidden_sheet_poles h hd Y (y/x)).mp hm
  · intro reg x hx y hy
    have base:=reg (x^d) ((upper_mem h hd nu x).mp hx) (y^d) ((upper_mem h hd nv y).mp hy)
    have up:∀s:Fin d,regular Y (sheet ω s (y/x)):=(no_hidden_sheet_poles h hd Y _).mpr (by simpa only [div_pow] using base)
    simpa only [sheet,pow_zero,one_mul] using up ⟨0,hd⟩

abbrev FixedVacua (ω:ℂ)(k:ℕ)(τ:ℂ)(Y:Flavors):=
  {P:Finset ℂ×Finset ℂ//(noZero P.1∧noZero P.2)∧(rotationClosed ω P.1∧rotationClosed ω P.2)∧
    setRows k τ Y P.1 P.2∧setRegular Y P.1 P.2}
abbrev ReducedVacua (k:ℕ)(τ:ℂ)(Y:Flavors):=
  {P:Finset ℂ×Finset ℂ//(noZero P.1∧noZero P.2)∧setRows k τ Y P.1 P.2∧setRegular Y P.1 P.2}

/-- This works for independently sized node spectra. The equal-rank
ABJM component is obtained by restricting the two cards using the
exact rank formula `exact_spectrum_rank`. -/
def all_fixed_weyl_vacua (h:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors):
    FixedVacua ω (d*κ) τ Y≃ReducedVacua κ τ (powered d Y) where
  toFun P:=by
    obtain ⟨⟨U,V⟩,⟨nu,nv⟩,⟨cu,cv⟩,sol,reg⟩:=P
    let A:=imageBelow d U;let B:=imageBelow d V
    have a:noZero A:=noZero_down nu;have b:noZero B:=noZero_down nv
    have ea:allLifts ω d hd A=U:=exact_lower_upper h hd nu cu
    have eb:allLifts ω d hd B=V:=exact_lower_upper h hd nv cv
    exact ⟨(A,B),⟨a,b⟩,(classified_set_rows h hd κ τ Y A B a b).mp (by rwa [ea,eb]),
      (classified_set_regularity h hd Y A B a b).mp (by rwa [ea,eb])⟩
  invFun P:=by
    obtain ⟨⟨U,V⟩,⟨nu,nv⟩,sol,reg⟩:=P
    exact ⟨(allLifts ω d hd U,allLifts ω d hd V),⟨upper_nonzero h hd nu,upper_nonzero h hd nv⟩,
      ⟨upper_closed h hd nu,upper_closed h hd nv⟩,(classified_set_rows h hd κ τ Y U V nu nv).mpr sol,
      (classified_set_regularity h hd Y U V nu nv).mpr reg⟩
  left_inv:=by
    rintro ⟨⟨U,V⟩,⟨nu,nv⟩,⟨cu,cv⟩,sol,reg⟩
    apply Subtype.ext;exact Prod.ext (exact_lower_upper h hd nu cu) (exact_lower_upper h hd nv cv)
  right_inv:=by
    rintro ⟨⟨U,V⟩,⟨nu,nv⟩,sol,reg⟩
    apply Subtype.ext;exact Prod.ext (exact_upper_lower h hd nu) (exact_upper_lower h hd nv)

#print axioms classified_set_rows
#print axioms all_fixed_weyl_vacua
end AdS4CFT3.Twisted.CyclicSector
