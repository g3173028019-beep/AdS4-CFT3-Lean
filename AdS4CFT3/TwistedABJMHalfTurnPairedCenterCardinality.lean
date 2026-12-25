import AdS4CFT3.TwistedABJMHalfTurnPairedCenterBlockParity
/-! # Finite active support divisibility from exact signed partners

For odd rank, even positive level and paired flavors, the
genuine center-reduced active support is partitioned into
disjoint pairs, independently of genus or flux. The arbitrary
choice of an ordering is used only to choose one representative
from each two-element partner pair; it does not affect the
partition count or the exact cancellation. Coprime rank and
level additionally give exactly k original Weyl orbits per
center block, hence 2k divides the actual full support size.
For arbitrary odd N the original -1 center cannot fix an
orbit, because a fixed center phase must obey d^N=1. Thus
each genuine original T-cycle has exactly 4 points. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c a b p q:ℂ}

/-- Choose one representative on each actual partner pair
by any injection into a totally ordered finite set. -/
theorem half_turn_partner_finite_even {X:Type*}[Finite X]{T:X→X}
    (I:Function.Involutive T)(F:∀x,T x≠x):Even (Nat.card X):=by
  letI:Fintype X:=Fintype.ofFinite X
  let e:=Fintype.equivFin X
  let P:X→Prop:=fun x=>e x<e (T x)
  have A(x:X):P (T x)↔¬P x:=by
    unfold P
    rw [I x]
    have H:e x≠e (T x):=fun E=>F x (e.injective E.symm)
    exact ⟨fun h=>not_lt_of_gt h,fun h=>(lt_or_gt_of_ne H).resolve_left h⟩
  let f:{x // P x}≃{x // ¬P x}:=
    { toFun:=fun x=>⟨T x.val,fun h=>(A x.val).mp h x.property⟩
      invFun:=fun x=>⟨T x.val,(A x.val).mpr x.property⟩
      left_inv:=fun x=>Subtype.ext (I x.val)
      right_inv:=fun x=>Subtype.ext (I x.val) }
  letI:Fintype {x // P x}:=Fintype.ofFinite _
  letI:Fintype {x // ¬P x}:=Fintype.ofFinite _
  have E:=Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at E
  have C:=Fintype.card_congr f
  rw [←C] at E
  refine ⟨Fintype.card {x // P x},?_⟩
  rw [Nat.card_eq_fintype_card]
  exact E.symm

theorem half_turn_paired_actual_center_count_even(ha:a≠0)(hb:b≠0)(nt:τ≠0)(hk:0<k)(Ek:Even k)(ON:Odd N):
    Even (Nat.card (ActualCenterReducedSpectrum N k τ (halfTurnFlavor a b))) :=by
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists hk nt
  letI:Finite (Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):=
    finite_original_active_Weyl_spectrum N k τ (half_turn_flavor_nonzero ha hb) (half_turn_flavor_balanced ha hb)
  exact half_turn_partner_finite_even
    (half_turn_paired_center_reduced_involutive ha hb nc nt C Ek)
    (half_turn_odd_rank_no_fixed_center_block ha hb nc nt C Ek ON)

theorem half_turn_paired_coprime_original_count_twice_level_dvd
    (ha:a≠0)(hb:b≠0)(nt:τ≠0)(hk:0<k)(Ek:Even k)(ON:Odd N)(cop:Nat.Coprime N k):
    2*k∣actualActiveOrbitCard N k τ (halfTurnFlavor a b):=by
  let Y:=halfTurnFlavor a b
  let G:=rootsOfUnity k ℂ
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ
    (half_turn_flavor_nonzero ha hb) (half_turn_flavor_balanced ha hb)
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (z:Q):Fintype (MulAction.orbit G z.out):=Fintype.ofFinite _
  have E:=Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X)
  rw [Fintype.card_sigma] at E
  have K(z:Q):Fintype.card (MulAction.orbit G z.out)=k:=by
    rw [←Nat.card_eq_fintype_card]
    exact actual_center_coprime_block_count hk cop z.out
  simp only [K,sum_const,card_univ,nsmul_eq_mul] at E
  change Fintype.card X=(Fintype.card Q)*k at E
  obtain ⟨m,M⟩:=half_turn_paired_actual_center_count_even ha hb nt hk Ek ON
  change Nat.card Q=m+m at M
  rw [Nat.card_eq_fintype_card] at M
  refine ⟨m,?_⟩
  change Nat.card X=_
  rw [Nat.card_eq_fintype_card,E,M]
  change (m+m)*k=2*k*m
  ring

theorem half_turn_odd_rank_negative_center_no_fixed (ON:Odd N)(Ek:Even k)
    (o:Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):
    actualCenterOrbit (c:=-1) (neg_ne_zero.mpr one_ne_zero) (by rw [Ek.neg_pow,one_pow]) o≠o:=by
  intro E
  have H:=actual_center_fixed_has_rank_root (c:=-1) (neg_ne_zero.mpr one_ne_zero)
    (by rw [Ek.neg_pow,one_pow]) o E
  rw [ON.neg_one_pow] at H
  norm_num at H

theorem half_turn_odd_rank_original_cycle_distinct (ha:a≠0)(hb:b≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)(ON:Odd N)
    (o:Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):
    let T:=halfTurnPairedInversionOrbit ha hb nc nt C Ek
    Function.Injective (![o,T o,T (T o),T (T (T o))]:Fin 4→_)∧T (T (T (T o)))=o:=by
  dsimp only
  let T:=halfTurnPairedInversionOrbit (N:=N) ha hb nc nt C Ek
  have sq(x:Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):T (T x)≠x:=by
    unfold T
    rw [half_turn_paired_inversion_orbit_square ha hb nc nt C Ek]
    exact half_turn_odd_rank_negative_center_no_fixed ON Ek x
  have fourth(x:Quotient (activeWeylSetoid N k τ (halfTurnFlavor a b))):T (T (T (T x)))=x:=by
    unfold T
    rw [half_turn_paired_inversion_orbit_square ha hb nc nt C Ek,
      half_turn_paired_inversion_orbit_square ha hb nc nt C Ek]
    exact half_turn_actual_center_neg_involutive Ek x
  have Inj:Function.Injective T:=(half_turn_paired_inversion_orbit_bijective ha hb nc nt C Ek).1
  have h01:o≠T o:=fun E=>sq o (by rw [←E,←E])
  have h02:o≠T (T o):=Ne.symm (sq o)
  have h03:o≠T (T (T o)):=fun E=>h01 ((congrArg T E).trans (fourth o)).symm
  have h12:T o≠T (T o):=fun E=>h01 (Inj E)
  have h13:T o≠T (T (T o)):=fun E=>h02 (Inj E)
  have h23:T (T o)≠T (T (T o)):=fun E=>h12 (Inj E)
  refine ⟨?_,fourth o⟩
  intro i j E
  fin_cases i <;>fin_cases j <;>simp at E ⊢ <;>
    (first | rfl | exact (h01 E).elim | exact (h02 E).elim | exact (h03 E).elim |
      exact (h12 E).elim | exact (h13 E).elim | exact (h23 E).elim |
      exact (h01 E.symm).elim | exact (h02 E.symm).elim | exact (h03 E.symm).elim |
      exact (h12 E.symm).elim | exact (h13 E.symm).elim | exact (h23 E.symm).elim)

#print axioms half_turn_paired_actual_center_count_even
#print axioms half_turn_paired_coprime_original_count_twice_level_dvd
#print axioms half_turn_odd_rank_original_cycle_distinct
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
