import AdS4CFT3.D4FluxActualPositiveTransverseHaarRank
import AdS4CFT3.D4FluxActualFermionMassLevel
import AdS4CFT3.D4FluxActualBosonLevelCount

/-! # The actual six propagating fermionic Haar KK families at common level

Both signed ordinary and both signed transverse angular
rank formulas have now been recovered from the actual
finite polynomial coefficient spaces and their genuine
Haar images, by the new independent scalar-Fischer rank
route. Their degree assignments and signed masses are
the already checked distinct local Freund–Rubin
equations; standard external four-dimensional helicity
counts remain explicit input.

Counting the actual six physical angular branches gives
exactly 128 h_N at every common OSp level, including
the missing low branches and massless gravitino
shortening. Compare with the independently counted
actual nine bosonic angular branches. The equality is
a genuine physical finite field-count identity, not
an assumed supermultiplet dimension or full interacting
quantum duality.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualAllFermionHaarCount
open D4FluxActualOrdinaryHaarRankFromFischer (ordinaryLayer true_ordinary_Haar_rank)
open D4FluxActualPositiveTransverseHaarRank (transverseLayer true_transverse_Haar_rank)
open D4FluxActualFermionLevelArithmetic
open D4FluxActualBosonLevelCount (physicalBoson complete_actual_boson_count)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)
set_option backward.isDefEq.respectTransparency false

def ordinary (b:Bool) (p:ℕ) (s:Bool):ℚ:=Module.finrank ℂ (ordinaryLayer b p s)
def transverse (b:Bool) (p:ℕ) (s:Bool):ℚ:=Module.finrank ℂ (transverseLayer b p s)
theorem actual_ord (b:Bool) (p:ℕ) (s:Bool):ordinary b p s=ordinaryPolynomial p:=
  true_ordinary_Haar_rank b p s
theorem actual_trans (b:Bool) (p:ℕ) (s:Bool) (hp:0<p):transverse b p s=transversePolynomial p:=
  true_transverse_Haar_rank b p s hp

def physicalLightRS (b:Bool) (N:ℕ):ℚ:=lightRS (fun p=>ordinary b p false) N
def physicalHeavyRS (b:Bool) (N:ℕ):ℚ:=heavyRS (fun p=>ordinary b p true) N
def physicalLightTrace (b:Bool) (N:ℕ):ℚ:=lightTrace (fun p=>ordinary b p true) N
def physicalLightTransverse (b:Bool) (N:ℕ):ℚ:=lightTransverse (fun p=>transverse b p true) N
def physicalHeavyTransverse (b:Bool) (N:ℕ):ℚ:=heavyTransverse (fun p=>transverse b p false) N
def physicalHeavyTrace (b:Bool) (N:ℕ):ℚ:=heavyTrace (fun p=>ordinary b p false) N
def physicalFermion (b:Bool) (N:ℕ):ℚ:=
  physicalLightRS b N+physicalHeavyRS b N+physicalLightTrace b N+
    physicalLightTransverse b N+physicalHeavyTransverse b N+physicalHeavyTrace b N

theorem total_actual (b:Bool) (N:ℕ):physicalFermion b N=128*harmonicPoly N:=by
  have H:physicalFermion b N=total (fun p=>ordinary b p false) (fun p=>transverse b p true) N:=by
    unfold physicalFermion total physicalLightRS physicalHeavyRS physicalLightTrace physicalLightTransverse
      physicalHeavyTransverse physicalHeavyTrace heavyRS lightTrace heavyTransverse
    simp only [actual_ord]
    by_cases E:2≤N
    · simp only [if_pos E,actual_trans b (N-1) false (by omega),actual_trans b (N-1) true (by omega)]
    · simp only [if_neg E]
  rw [H]
  exact count (fun p=>actual_ord b p false) (fun p hp=>actual_trans b p true hp) N

theorem true_round_balance (b:Bool) (N:ℕ):physicalFermion b N=physicalBoson N:=by
  rw [total_actual,complete_actual_boson_count]
theorem ground_actual (b:Bool):physicalFermion b 0=128:=by
  rw [total_actual];norm_num [harmonicPoly]
theorem first_actual (b:Bool):physicalFermion b 1=1024:=by
  rw [total_actual];norm_num [harmonicPoly]

end D4FluxActualAllFermionHaarCount
#print axioms AdS4CFT3.D4FluxActualAllFermionHaarCount.true_round_balance
