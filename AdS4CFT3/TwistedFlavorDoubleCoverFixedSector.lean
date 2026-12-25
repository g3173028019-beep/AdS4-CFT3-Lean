import AdS4CFT3.TwistedFlavorDoubleCoverPairing
/-! # Exact image of the two-sheet construction among original active Weyl orbits
Order-two stabilizer is equivalent to being (up to Weyl reordering) a
genuine double cover. The reduced solution must be active and its odd
block must be nonsingular. No roots on singular denominator strata are
silently introduced by this classification. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical

theorem original_rep_is_lift_fixed {m k:ℕ}{τ:ℂ}{Y:Four}{q:Orbit (m+m) (2*k) τ Y}{z:Point m}
    (on:q.val=supportOrbit (liftPoint z)):centerAt (minusCenter k) q=q:=by
  have own:=support_self (rep q);rw [←(rep_spec q).2.2,on] at own
  obtain ⟨g,e⟩:=own
  change act g (liftPoint z)=rep q at e
  apply Subtype.ext
  change supportOrbit (dilate ((minusCenter k).val:ℂ) (rep q))=q.val
  rw [on,minus_center_value,←e,show dilate (-1) (act g (liftPoint z))=act g (dilate (-1) (liftPoint z)) by rfl,
    support_act,←exchange_is_center,support_act]

theorem fixed_iff_original_cover {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(q:Orbit (m+m) (2*k) τ Y):
    centerAt (minusCenter k) q=q ↔ ∃z:Point m,
      (∀u,z u≠0) ∧ regularFour (squareY Y) (squarePoint z) ∧
      (∀u,fourRows k τ (squareY Y) (squarePoint z) u=1) ∧
      fourHandle k τ (squareY Y) (squarePoint z)≠0 ∧
      (oddJac k Y z).det≠0 ∧ q.val=supportOrbit (liftPoint z):=by
  constructor
  · intro e
    obtain ⟨z,g,reorder⟩:=fixed_has_sheets hk yn q e
    have sol:∀u,fourRows (2*k) τ Y (liftPoint z) u=1:=by
      intro u;rw [←reorder,rows_weyl];exact (rep_spec q).1 _
    have active:fourHandle (2*k) τ Y (liftPoint z)≠0:=by
      rw [←reorder,full_handle_weyl];exact (rep_spec q).2.1
    have data:=true_domain (by omega:0<2*k) yn sol active
    have nz(u:Cartan m):z u≠0:=by
      cases u with
      | inl i=>change z (low i)≠0;rw [←lift_plus_low z i];exact data.1 _
      | inr j=>change z (high j)≠0;rw [←lift_plus_high z j];exact data.1 _
    have r:regularFour (squareY Y) (squarePoint z):=(original_cover_regular _ _).mp data.2.1
    have s:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1:=(original_cover_iff _ _ _ _).mp sol
    have h:fourHandle k τ (squareY Y) (squarePoint z)≠0:=by
      intro z0;apply active;rw [original_handle_recursion nz r s,z0,zero_pow (by decide:2≠0),zero_mul]
    refine ⟨z,nz,r,s,h,(original_cover_active_iff nz r s h).mp active,?_⟩
    rw [(rep_spec q).2.2,←reorder,support_act]
  · rintro ⟨z,_,_,_,_,_,on⟩;exact original_rep_is_lift_fixed on

def Fixed (m k:ℕ)(τ:ℂ)(Y:Four):={q:Orbit (m+m) (2*k) τ Y//centerAt (minusCenter k) q=q}
def Descends {m k:ℕ}{τ:ℂ}{Y:Four}(q:Fixed m k τ Y)(o:Orbit m k τ (squareY Y)):Prop:=
  ∃z:Point m,q.val.val=supportOrbit (liftPoint z) ∧ o.val=supportOrbit (squarePoint z)

theorem fixed_descends {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(q:Fixed m k τ Y):
    ∃o:Orbit m k τ (squareY Y),Descends q o:=by
  obtain ⟨z,_,_,sol,act,_,on⟩:=(fixed_iff_original_cover hk yn q.val).mp q.property
  exact ⟨mk (squarePoint z) sol act,z,on,rfl⟩

theorem odd_regular_reduced_lifts {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)
    (o:Orbit m k τ (squareY Y))(z:Point m)(root:squarePoint z=rep o)
    (odd:(oddJac k Y z).det≠0):∃q:Fixed m k τ Y,Descends q o:=by
  have v:=true_domain hk (fun a=>pow_ne_zero _ (yn a)) (rep_spec o).1 (rep_spec o).2.1
  have nz(u:Cartan m):z u≠0:=by
    intro h;apply v.1 u;rw [←root];change z u^2=0;rw [h];norm_num
  have s:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1:=by rw [root];exact (rep_spec o).1
  have r:regularFour (squareY Y) (squarePoint z):=by rw [root];exact v.2.1
  have h:fourHandle k τ (squareY Y) (squarePoint z)≠0:=by rw [root];exact (rep_spec o).2.1
  let q:=mk (liftPoint z) ((original_cover_iff k τ Y z).mpr s) ((original_cover_active_iff nz r s h).mpr odd)
  exact ⟨⟨q,original_rep_is_lift_fixed (z:=z) rfl⟩,z,rfl,root ▸ (rep_spec o).2.2⟩

#print axioms fixed_iff_original_cover
#print axioms odd_regular_reduced_lifts
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

