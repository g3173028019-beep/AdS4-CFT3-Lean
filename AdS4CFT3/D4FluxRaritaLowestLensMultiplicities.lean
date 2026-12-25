import AdS4CFT3.D4FluxRaritaHopfSectorKernel
import Mathlib.Data.Int.Basic

/-! # First transverse vector-spinor harmonic on every Hopf quotient

The 160-dimensional kernel in each chirality has the following exact
Hopf refinement. For even input chirality: weights 0, ±2, ±4 have
multiplicities 76, 36, 6. For odd input chirality: weights ±1, ±3
have multiplicities 60, 20. The numbers come from the true
Clifford contraction on the restricted coordinates.
The standard lift of the Z_k action keeps q divisible by k.
For even k, the alternative spin structure keeps q congruent k/2.
We count both, rather than identifying the dimension with a
representation label or dividing the round-sphere count by k. -/
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
noncomputable section
namespace AdS4CFT3.D4FluxRaritaLowestLensMultiplicities
open D4FluxRaritaHopfSectorKernel
open D4FluxChiralRaritaTwoFormRank (Axis Pair)
open D4FluxEightCliffordChiralRealization (Ket)

def expected (c:Bool) (q:ℤ):ℕ:=
  if c then
    if q=0 then 76 else if q=2 ∨q= -2 then 36 else if q=4 ∨q= -4 then 6 else 0
  else
    if q=1 ∨q= -1 then 60 else if q=3 ∨q= -3 then 20 else 0
def exactCharge (q:ℤ) (w:ℤ):Prop:=w=q
instance (q:ℤ):DecidablePred (exactCharge q):=fun _=>inferInstanceAs (Decidable (_=q))
theorem finite_exact:∀(c:Bool)(q:Fin 9),
    Fintype.card (Input (exactCharge ((q.val:ℤ)-4)) c)-
      Fintype.card (Output (exactCharge ((q.val:ℤ)-4)) c)=expected c ((q.val:ℤ)-4):=by intro c q;fin_cases c <;> fin_cases q <;> decide
theorem source_bounds:∀(c:Bool)(x:Pair×Ket),-4≤sourceWeight c x ∧sourceWeight c x≤4:=by decide
theorem target_bounds:∀(c:Bool)(x:Axis×Ket),-4≤targetWeight c x ∧targetWeight c x≤4:=by decide
theorem weight_multiplicity (c:Bool) (q:ℤ):
    Module.finrank ℂ (LinearMap.ker (reduced (exactCharge q) c))=expected c q:=by
  rw [rank_exact]
  by_cases H:(-4≤q ∧q≤4)
  · let i:Fin 9:=⟨(q+4).toNat,by omega⟩
    have E:(i.val:ℤ)-4=q:=by
      have e:Int.ofNat (q+4).toNat=q+4:=Int.toNat_of_nonneg (by omega)
      change Int.ofNat (q+4).toNat-4=q
      omega
    simpa only [E] using finite_exact c i
  · have h1:Fintype.card (Input (exactCharge q) c)=0:=by
      apply Fintype.card_eq_zero_iff.mpr
      constructor
      intro x
      have E:sourceWeight c x.1=q:=x.2
      exact H (by rw [←E];exact source_bounds c x.1)
    have h2:Fintype.card (Output (exactCharge q) c)=0:=by
      apply Fintype.card_eq_zero_iff.mpr
      constructor
      intro x
      have E:targetWeight c x.1=q:=x.2
      exact H (by rw [←E];exact target_bounds c x.1)
    rw [h1,h2]
    have q0:q≠0:=by omega
    have q1:q≠1:=by omega
    have q2:q≠2:=by omega
    have q3:q≠3:=by omega
    have q4:q≠4:=by omega
    have qm1:q≠ -1:=by omega
    have qm2:q≠ -2:=by omega
    have qm3:q≠ -3:=by omega
    have qm4:q≠ -4:=by omega
    cases c <;>simp [expected,q0,q1,q2,q3,q4,qm1,qm2,qm3,qm4]

def standard (k:ℕ) (w:ℤ):Prop:=(k:ℤ) ∣ w
instance (k:ℕ):DecidablePred (standard k):=fun _=>inferInstanceAs (Decidable ((k:ℤ) ∣ _))
def alternate (k:ℕ) (w:ℤ):Prop:=(k:ℤ) ∣ (w-(k/2:ℕ))
instance (k:ℕ):DecidablePred (alternate k):=fun _=>inferInstanceAs (Decidable ((k:ℤ) ∣ (_-(k/2:ℕ))))
def standardSmall (c:Bool) (k:ℕ):ℕ:=
  if c then if k=1 ∨k=2 then 160 else if k=4 then 88 else 76
  else if k=1 then 160 else if k=3 then 40 else 0
theorem small_standard:∀(c:Bool)(k:Fin 5),
    0<k.val→Fintype.card (Input (standard k.val) c)-
      Fintype.card (Output (standard k.val) c)=standardSmall c k.val:=by
  intro c k h
  cases c <;> fin_cases k <;> norm_num at h <;> decide

theorem only_zero {k:ℕ} (hk:4<k) {w:ℤ} (hw:-4≤w ∧w≤4):standard k w↔w=0:=by
  constructor
  · intro h
    have e:(Int.natAbs w)<Int.natAbs (k:ℤ):=by
      simp;omega
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h e
  · intro h;simp [standard,h]
def inputLarge {k:ℕ} (hk:4<k) (c:Bool):Input (standard k) c≃Input (exactCharge 0) c where
  toFun x:=⟨x.1,(only_zero hk (source_bounds c x.1)).mp x.2⟩
  invFun x:=⟨x.1,(only_zero hk (source_bounds c x.1)).mpr x.2⟩
  left_inv x:=rfl
  right_inv x:=rfl
def outputLarge {k:ℕ} (hk:4<k) (c:Bool):Output (standard k) c≃Output (exactCharge 0) c where
  toFun x:=⟨x.1,(only_zero hk (target_bounds c x.1)).mp x.2⟩
  invFun x:=⟨x.1,(only_zero hk (target_bounds c x.1)).mpr x.2⟩
  left_inv x:=rfl
  right_inv x:=rfl
theorem standard_multiplicity (c:Bool) {k:ℕ} (hk:0<k):
    Module.finrank ℂ (LinearMap.ker (reduced (standard k) c))=standardSmall c k:=by
  rw [rank_exact]
  by_cases H:k<5
  · exact small_standard c ⟨k,H⟩ hk
  · rw [Fintype.card_congr (inputLarge (by omega:4<k) c),
      Fintype.card_congr (outputLarge (by omega:4<k) c),←rank_exact,
      weight_multiplicity]
    cases c <;>simp [expected,standardSmall,show k≠1 by omega,show k≠2 by omega,
      show k≠3 by omega,show k≠4 by omega]
def alternateSmall (c:Bool) (k:ℕ):ℕ:=
  if c then if k=4 then 72 else if k=8 then 12 else 0
  else if k=2 then 160 else if k=6 then 40 else 0
theorem small_alternate:∀(c:Bool)(k:Fin 9),0<k.val→2∣k.val→
    Fintype.card (Input (alternate k.val) c)-
      Fintype.card (Output (alternate k.val) c)=alternateSmall c k.val:=by
  intro c k h he
  cases c <;> fin_cases k
  all_goals norm_num at h
  all_goals norm_num at he
  all_goals decide
theorem alternate_empty {k:ℕ} (hk:8<k) (he:2∣k) {w:ℤ} (hw:-4≤w ∧w≤4):
    ¬alternate k w:=by
  intro H
  have hhalf:4<k/2:=by omega
  have E:(w-(k/2:ℕ):ℤ).natAbs<(k:ℤ).natAbs:=by simp;omega
  have Z:Int.ofNat k ∣ w-(k/2:ℕ):=H
  have z:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs Z E
  omega
theorem alternate_multiplicity (c:Bool) {k:ℕ} (hk:0<k) (he:2∣k):
    Module.finrank ℂ (LinearMap.ker (reduced (alternate k) c))=alternateSmall c k:=by
  rw [rank_exact]
  by_cases H:k<9
  · exact small_alternate c ⟨k,H⟩ hk he
  · have hI:Fintype.card (Input (alternate k) c)=0:=by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x=>alternate_empty (by omega) he (source_bounds c x.1) x.2⟩
    have hO:Fintype.card (Output (alternate k) c)=0:=by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x=>alternate_empty (by omega) he (target_bounds c x.1) x.2⟩
    rw [hI,hO]
    cases c <;>simp [alternateSmall,show k≠2 by omega,show k≠4 by omega,
      show k≠6 by omega,show k≠8 by omega]
end AdS4CFT3.D4FluxRaritaLowestLensMultiplicities
#print axioms AdS4CFT3.D4FluxRaritaLowestLensMultiplicities.weight_multiplicity
#print axioms AdS4CFT3.D4FluxRaritaLowestLensMultiplicities.standard_multiplicity
#print axioms AdS4CFT3.D4FluxRaritaLowestLensMultiplicities.alternate_multiplicity
