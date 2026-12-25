import AdS4CFT3.TwistedABJMCyclicWeylVacuumBijection
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
/-! # Primitive stabilizer sectors of the finite-rank full Bethe sum
A center-fixed sector is not an exclusive sector. For arbitrary
complex on-shell weights use the actual simultaneous rotation of the
two unordered gauge spectra, its least period, and Möbius inversion.
It subtracts every proper-overlap contribution, independent of any
positivity, phase alignment or large-rank estimate. A point fixed by
the r-th rotation at level k has a (k/r)-sheet reduction whenever
r divides k; the sheet number must divide both node ranks. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Function ArithmeticFunction
abbrev SpectralPair:=Finset ℂ×Finset ℂ
def orbitTurn (u:ℂ)(S:Finset ℂ):Finset ℂ:=S.image (fun x=>u*x)
def simultaneousTurn (u:ℂ)(p:SpectralPair):SpectralPair:=(orbitTurn u p.1,orbitTurn u p.2)
def primitivePeriod (u:ℂ)(P:SpectralPair):ℕ:=minimalPeriod (simultaneousTurn u) P
def fixedWeight (S:Finset SpectralPair)(w:SpectralPair→ℂ)(u:ℂ)(r:ℕ):ℂ:=
  ∑P∈S,if IsPeriodicPt (simultaneousTurn u) r P then w P else 0
def exactWeight (S:Finset SpectralPair)(w:SpectralPair→ℂ)(u:ℂ)(r:ℕ):ℂ:=
  ∑P∈S,if primitivePeriod u P=r then w P else 0

theorem turn_unit (S:Finset ℂ):orbitTurn 1 S=S:=by simp [orbitTurn]
theorem compose_turn (u v:ℂ)(S:Finset ℂ):orbitTurn u (orbitTurn v S)=orbitTurn (u*v) S:=by
  simp only [orbitTurn,image_image,Function.comp_def,mul_assoc]
theorem iterated_center_turn (u:ℂ)(r:ℕ)(P:SpectralPair):
    (simultaneousTurn u)^[r] P=simultaneousTurn (u^r) P:=by
  induction r with
  | zero=>simp [simultaneousTurn,turn_unit]
  | succ r ih=>rw [Function.iterate_succ_apply',ih,pow_succ'];simp only [simultaneousTurn,compose_turn]

theorem exact_closed_spectrum {u:ℂ}(nz:u≠0)(S:Finset ℂ):orbitTurn u S=S↔rotationClosed u S:=by
  have inj:Function.Injective (fun z:ℂ=>u*z):=fun _ _ e=>(mul_right_inj' nz).mp e
  constructor
  · intro e x hx;rw [←e];exact mem_image_of_mem _ hx
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro a ha;obtain ⟨x,hx,rfl⟩:=mem_image.mp ha;exact h x hx
    · rw [orbitTurn,card_image_of_injective S inj]

theorem genuine_fixed_criterion {u:ℂ}(nz:u≠0)(r:ℕ)(P:SpectralPair):
    IsPeriodicPt (simultaneousTurn u) r P↔rotationClosed (u^r) P.1∧rotationClosed (u^r) P.2:=by
  change (simultaneousTurn u)^[r] P=P↔_
  rw [iterated_center_turn];rcases P with ⟨U,V⟩
  simp only [simultaneousTurn,Prod.mk.injEq,exact_closed_spectrum (pow_ne_zero r nz)]

theorem center_level_is_a_period {k:ℕ}{u:ℂ}(h:IsPrimitiveRoot u k)(P:SpectralPair):
    IsPeriodicPt (simultaneousTurn u) k P:=by
  change (simultaneousTurn u)^[k] P=P
  rw [iterated_center_turn,h.pow_eq_one];simp only [simultaneousTurn,turn_unit]
theorem native_period_divides_level {k:ℕ}{u:ℂ}(h:IsPrimitiveRoot u k)(P:SpectralPair):primitivePeriod u P∣k:=
  (center_level_is_a_period h P).minimalPeriod_dvd

theorem fixed_equals_divisor_rows (S:Finset SpectralPair)(w:SpectralPair→ℂ)(u:ℂ){m:ℕ}(hm:0<m):
    (∑r∈m.divisors,exactWeight S w u r)=fixedWeight S w u m:=by
  unfold exactWeight fixedWeight;rw [sum_comm];apply sum_congr rfl;intro P _
  rw [sum_ite_eq]
  simp only [Nat.mem_divisors,hm.ne',ne_eq,not_false_eq_true,and_true,primitivePeriod,isPeriodicPt_iff_minimalPeriod_dvd]

theorem exclusive_native_sector (S:Finset SpectralPair)(w:SpectralPair→ℂ)(u:ℂ){r:ℕ}(hr:0<r):
    exactWeight S w u r=
      ∑ab∈r.divisorsAntidiagonal,(ArithmeticFunction.moebius ab.1:ℂ)*fixedWeight S w u ab.2:=by
  exact (sum_eq_iff_sum_mul_moebius_eq.mp (fun m hm=>fixed_equals_divisor_rows S w u hm) r hr).symm

theorem all_regular_orbits_partition {k:ℕ}{u:ℂ}(h:IsPrimitiveRoot u k)(hk:0<k)
    (S:Finset SpectralPair)(w:SpectralPair→ℂ):
    (∑P∈S,w P)=∑r∈k.divisors,exactWeight S w u r:=by
  rw [fixed_equals_divisor_rows S w u hk];simp only [fixedWeight,center_level_is_a_period h,ite_true]

theorem missing_sheet_divisor_forces_zero {r k:ℕ}{u:ℂ}(hk:0<k)(h:IsPrimitiveRoot u k)(hr:r∣k)
    (S:Finset SpectralPair)(w:SpectralPair→ℂ){N:ℕ}(torus:∀P∈S,noZero P.1∧P.1.card=N)
    (miss:¬k/r∣N):fixedWeight S w u r=0:=by
  have pos:0<r:=Nat.pos_of_dvd_of_pos hr hk
  have ds:0<k/r:=Nat.div_pos (Nat.le_of_dvd hk hr) pos
  have primitive:IsPrimitiveRoot (u^r) (k/r):=h.pow_of_dvd pos.ne' hr
  unfold fixedWeight;apply sum_eq_zero;intro P hp
  rw [if_neg];intro per
  have closed:=(genuine_fixed_criterion (h.ne_zero hk.ne') r P).mp per
  have size:=exact_spectrum_rank primitive ds (torus P hp).1 closed.1
  apply miss
  rw [←(torus P hp).2,size];exact dvd_mul_left _ _

theorem actual_subgroup_covers {k r:ℕ}{u:ℂ}(hk:0<k)(h:IsPrimitiveRoot u k)(hr:r∣k)
    (P:SpectralPair)(nz:noZero P.1∧noZero P.2)(per:IsPeriodicPt (simultaneousTurn u) r P):
    P.1.card=(imageBelow (k/r) P.1).card*(k/r) ∧ P.2.card=(imageBelow (k/r) P.2).card*(k/r):=by
  have pos:=Nat.pos_of_dvd_of_pos hr hk
  have ds:=Nat.div_pos (Nat.le_of_dvd hk hr) pos
  have primitive:IsPrimitiveRoot (u^r) (k/r):=h.pow_of_dvd pos.ne' hr
  obtain ⟨a,b⟩:=(genuine_fixed_criterion (h.ne_zero hk.ne') r P).mp per
  exact ⟨exact_spectrum_rank primitive ds nz.1 a,exact_spectrum_rank primitive ds nz.2 b⟩

#print axioms exclusive_native_sector
#print axioms missing_sheet_divisor_forces_zero
end AdS4CFT3.Twisted.CyclicSector
