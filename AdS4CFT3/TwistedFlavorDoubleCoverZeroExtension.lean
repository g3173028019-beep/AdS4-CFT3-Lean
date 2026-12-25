import AdS4CFT3.TwistedFlavorDoubleCoverFixedSum
/-! # Odd-singular lifts have zero original weight, and need no numerical cutoff
An arbitrary choice of square-root sheet for every active reduced orbit
computes the true full fixed sector, including loci with zero odd
determinants. This permits evaluation by a finite sum over known
reduced ratios without an extra spectral filter whose roots are unknown. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical

theorem odd_admissibility_iff_any_rep {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    {o:Orbit m k τ (squareY Y)}{z:Point m}(on:o.val=supportOrbit (squarePoint z)):
    OddAdmissible o ↔ (oddJac k Y z).det≠0:=by
  constructor
  · rintro ⟨t,oo,odd⟩
    obtain ⟨q,cover,_⟩:=from_odd_seed hk yn o oo odd
    have b:=every_weighted_rep (by omega:0<2*k) yn cover
    have changeRep:=equivalent_square_implies_equivalent_cover b.2.2.2.2.2 (on.symm.trans oo)
    have a:=every_weighted_rep (Y:=squareY Y) hk (fun i=>pow_ne_zero 2 (yn i)) on
    have nz(u:Cartan m):z u≠0:=by intro e;apply a.2.2.2.1 u;change z u^2=0;rw [e];norm_num
    have act:=every_weighted_rep (by omega:0<2*k) yn (cover.trans changeRep.symm)
    exact (original_cover_active_iff nz a.2.2.2.2.1 a.1 a.2.2.1).mp act.2.2.1
  · exact fun d=>⟨z,on,d⟩

theorem any_lift_value {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    {o:Orbit m k τ (squareY Y)}{z:Point m}(on:o.val=supportOrbit (squarePoint z)):
    fourHandle (2*k) τ Y (liftPoint z)=weight o^2*(detRatio k Y z)^2:=by
  have a:=every_weighted_rep (Y:=squareY Y) hk (fun i=>pow_ne_zero 2 (yn i)) on
  have nz(u:Cartan m):z u≠0:=by intro e;apply a.2.2.2.1 u;change z u^2=0;rw [e];norm_num
  rw [original_handle_recursion nz a.2.2.2.2.1 a.1,a.2.1,on_solution_jac a.1];rfl

theorem inadmissible_zero_lift {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    {o:Orbit m k τ (squareY Y)}{z:Point m}(on:o.val=supportOrbit (squarePoint z))(sing:¬ OddAdmissible o):
    fourHandle (2*k) τ Y (liftPoint z)=0:=by
  have zero:(oddJac k Y z).det=0:=not_ne_iff.mp (fun ne=>sing ((odd_admissibility_iff_any_rep hk yn on).mpr ne))
  rw [any_lift_value hk yn on];simp [detRatio,zero]

theorem admissible_same_lift_weight {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    (o:Admissible m k τ Y){z:Point m}(on:o.val.val=supportOrbit (squarePoint z)):
    weight o.val^2*(detRatio k Y (oddSeed o))^2=fourHandle (2*k) τ Y (liftPoint z):=by
  obtain ⟨q,shape,d⟩:=from_odd_seed hk yn o.val on ((odd_admissibility_iff_any_rep hk yn on).mp o.property)
  exact (any_reduced_rep_weight hk yn d (odd_seed_data o).1 (odd_seed_data o).2).symm.trans
    (every_weighted_rep (by omega:0<2*k) yn shape).2.1.symm

private theorem sum_instances {α:Type}(f:α→ℂ)(a b:Fintype α):
    (@Finset.univ α a).sum f=(@Finset.univ α b).sum f:=by rw [Subsingleton.elim a b]

/-- Exact original fixed-sector sum with any sheets. An inactive
reduced Weyl orbit is not included; an odd-singular lift is included
with the original identically zero handle. -/
theorem sum_over_all_reduced {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    (seed:Orbit m k τ (squareY Y)→Point m)(on:∀o,o.val=supportOrbit (squarePoint (seed o))):
    letI:Fintype (Orbit m k τ (squareY Y)):=@Fintype.ofFinite _ (finite_support hk (fun i=>pow_ne_zero 2 (yn i)))
    fixedSectorSum (m:=m) (τ:=τ) hk yn=∑o:Orbit m k τ (squareY Y),fourHandle (2*k) τ Y (liftPoint (seed o)):=by
  letI:Fintype (Orbit m k τ (squareY Y)):=@Fintype.ofFinite _ (finite_support hk (fun i=>pow_ne_zero 2 (yn i)))
  let A:=Orbit m k τ (squareY Y)
  let v(o:A):=fourHandle (2*k) τ Y (liftPoint (seed o))
  have split:=Fintype.sum_subtype_add_sum_subtype (fun o:A=>OddAdmissible o) v
  have zero:(∑o:{o:A//¬OddAdmissible o},v o.val)=0:=sum_eq_zero (fun o _=>inadmissible_zero_lift hk yn (on _) o.property)
  rw [zero,add_zero] at split
  rw [exact_fixed_sector_sum];unfold reducedSectorSum
  apply Eq.trans _ split
  calc
    _=(@Finset.univ (Admissible m k τ Y) (admissibleFinite hk yn)).sum (fun o=>v o.val):=by
      apply sum_congr rfl;intro o _;exact admissible_same_lift_weight hk yn o (on _)
    _=_:=sum_instances _ _ _

#print axioms odd_admissibility_iff_any_rep
#print axioms sum_over_all_reduced
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
