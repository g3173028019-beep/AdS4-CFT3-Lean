import AdS4CFT3.TwistedFlavorDoubleCoverRankTwoPolynomial
import AdS4CFT3.TwistedFlavorDoubleCoverZeroExtension
/-! # The entire rank-two center-fixed partition function without implicit Bethe roots
The reduced rank-one Weyl support is a known ratio-and-common-lift
fiber. Its complete multiplicity is κ on each regular ratio. The odd
singularities give zero automatically in the cleared polynomial.
Matter-pole ratios, in contrast, must be removed explicitly: a
polynomial analytic continuation through such a pole need not be the
value of the exceptionally specialized index. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Polynomial Abelian Physical

def sheetRoot (r:ℂ):ℂ:=(IsAlgClosed.exists_pow_nat_eq r (by decide:0<2)).choose
theorem sheet_root_sq (r:ℂ):sheetRoot r^2=r:=(IsAlgClosed.exists_pow_nat_eq r (by decide:0<2)).choose_spec
def fiberSeed {k:ℕ}{Y:Four}(q:One.Ref k Y):Point 1:=
  One.point (sheetRoot q.2.val) (sheetRoot q.2.val*sheetRoot (One.ratioRoot k q.1))
theorem fiber_seed_squares {k:ℕ}{Y:Four}(q:One.Ref k Y):squarePoint (fiberSeed q)=One.packRef q:=by
  funext u;cases u with
  | inl i=>exact sheet_root_sq _
  | inr j=>change (_*_)^2=_*_;rw [mul_pow,sheet_root_sq,sheet_root_sq]
theorem seed_on_fiber {k:ℕ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(q:One.Ref k (squareY Y)):
    (One.completeEquiv hk (fun i=>pow_ne_zero 2 (yn i)) q).val=supportOrbit (squarePoint (fiberSeed q)):=by
  rw [fiber_seed_squares];rfl

def fixedTrace (k:ℕ)(Y:Four)(r:ℂ):ℂ:=(fixedNumerator k Y).eval r^2/r^4

theorem evaluated_fiber {k:ℕ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(q:One.Ref k (squareY Y)):
    fourHandle (2*k) 1 Y (liftPoint (fiberSeed q))=fixedTrace k Y (One.ratioRoot k q.1):=by
  have on:=seed_on_fiber hk yn q
  have a:=every_weighted_rep (Y:=squareY Y) hk (fun i=>pow_ne_zero 2 (yn i)) on
  have nz(u:Cartan 1):fiberSeed q u≠0:=by
    intro e;apply a.2.2.2.1 u;change fiberSeed q u^2=0;rw [e];norm_num
  have xne:= (One.lift_data (Y:=squareY Y) hk (fun i=>pow_ne_zero 2 (yn i)) q).2.2.1
  have rho:squarePoint (fiberSeed q) (high 0)/squarePoint (fiberSeed q) (low 0)=One.ratioRoot k q.1:=by
    rw [fiber_seed_squares];change (q.2.val*One.ratioRoot k q.1)/q.2.val=_
    field_simp [xne]
  rw [rank_two_handle_polynomial hk nz a.2.2.2.2.1 a.1,rho];rfl

theorem all_regular_fiber_multiplicities {k:ℕ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(f:Fin k→ℂ):
    (∑q:One.Ref k Y,f q.1)=(k:ℂ)*∑j:Fin k,if reg Y (One.ratioRoot k j) then f j else 0:=by
  change (∑q:(Σj:Fin k,↥(One.regularLifts k Y j)),f q.1)=_
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  by_cases R:reg Y (One.ratioRoot k j)
  · rw [One.regularLifts,if_pos R,if_pos R,lifts_number hk yn R]
  · rw [One.regularLifts,if_neg R,if_neg R];simp

theorem exact_rank_two_quadrature {k:ℕ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0):
    fixedSectorSum (m:=1) (τ:=1) hk yn=(k:ℂ)*∑j:Fin k,
      if reg (squareY Y) (One.ratioRoot k j) then fixedTrace k Y (One.ratioRoot k j) else 0:=by
  letI:Fintype (Orbit 1 k 1 (squareY Y)):=@Fintype.ofFinite _ (finite_support hk (fun i=>pow_ne_zero 2 (yn i)))
  let e:=One.completeEquiv (Y:=squareY Y) hk (fun i=>pow_ne_zero 2 (yn i))
  let s:=fun o=>fiberSeed (e.symm o)
  have on(o:Orbit 1 k 1 (squareY Y)):o.val=supportOrbit (squarePoint (s o)):=by
    obtain ⟨q,rfl⟩:=e.surjective o
    dsimp only [s];rw [e.symm_apply_apply];exact seed_on_fiber hk yn q
  calc
    _=∑o:Orbit 1 k 1 (squareY Y),fourHandle (2*k) 1 Y (liftPoint (s o)):=sum_over_all_reduced hk yn s on
    _=∑q:One.Ref k (squareY Y),fourHandle (2*k) 1 Y (liftPoint (s (e q))):=
      (Equiv.sum_comp e (fun o=>fourHandle (2*k) 1 Y (liftPoint (s o)))).symm
    _=∑q:One.Ref k (squareY Y),fixedTrace k Y (One.ratioRoot k q.1):=by
      apply sum_congr rfl;intro q _;dsimp only [s];rw [e.symm_apply_apply];exact evaluated_fiber hk yn q
    _=_:=all_regular_fiber_multiplicities (Y:=squareY Y) hk (fun i=>pow_ne_zero 2 (yn i)) (fun j=>fixedTrace k Y (One.ratioRoot k j))

#print axioms evaluated_fiber
#print axioms exact_rank_two_quadrature
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
