import AdS4CFT3.D4FluxActualFermionCenterHaarRanks
import AdS4CFT3.D4FluxActualAllFermionHaarCount
import AdS4CFT3.D4FluxActualBosonCentralLevelCount

/-! # Exact actual double-cover fermionic common-level projection

All six actual signed ordinary/transverse Haar branch
ranks have the same central parity N+b for fixed
physical output chirality b. This is derived from the
actual sphere-field central character: the positive
normal branch adds one Cartesian degree and the
transverse vector index adds its own sign. The precise
physical rank selection then either retains all actual
128 h_N propagating fermion states or none.

For the supersymmetric even output lift, the standard
k=2 character m=0 matches the actual bosonic central
selection at every level, not just the massless
multiplet. The alternate spin structure m=1 instead
retains the opposite common-level parity. This counts
actual physical fields; no interacting supersymmetry
at an arbitrary twisted lift is assumed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionCentralLevelCount
open D4FluxActualFermionCenterHaarRanks (centralOrdinary centralTransverse ordinary_center_rank transverse_center_rank)
open D4FluxActualAllFermionHaarCount
open D4FluxActualFermionCentralCharacter (chiralityBit)
open D4FluxActualFermionLevelArithmetic (polarRS ordinaryPolynomial transversePolynomial lightRS heavyRS lightTrace lightTransverse heavyTransverse heavyTrace)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)
open D4FluxActualBosonCentralLevelCount (double_cover_count)
open D4FluxActualBosonLensLevelCount (actualLensBoson)
open D4FluxActualBosonTensorCentralRanks (center_shift)
set_option backward.isDefEq.respectTransparency false

def eligible (b:Bool) (N:ℕ) (m:ℤ):Prop:=(2:ℤ)∣(N:ℤ)+chiralityBit b-m
instance (b:Bool) (N:ℕ) (m:ℤ):Decidable (eligible b N m):=inferInstanceAs (Decidable ((2:ℤ)∣(N:ℤ)+chiralityBit b-m))

def oRank (b:Bool) (p:ℕ) (m:ℤ) (s:Bool):ℚ:=Module.finrank ℂ (centralOrdinary b p m s)
def tRank (b:Bool) (p:ℕ) (m:ℤ) (s:Bool):ℚ:=Module.finrank ℂ (centralTransverse b p m s)

theorem light_RS (b:Bool) (N:ℕ) (m:ℤ):
    oRank b N m false=if eligible b N m then ordinary b N false else 0:=by
  unfold oRank eligible
  rw [actual_ord]
  simpa only [Bool.false_eq_true,if_false,add_zero] using ordinary_center_rank b N m false
theorem heavy_RS (b:Bool) (N:ℕ) (m:ℤ) (h:1≤N):
    oRank b (N-1) m true=if eligible b N m then ordinary b (N-1) true else 0:=by
  unfold oRank eligible
  rw [actual_ord,ordinary_center_rank]
  have E:((N-1:ℕ):ℤ)+chiralityBit b+1-m=(N:ℤ)+chiralityBit b-m:=by
    rw [Nat.cast_sub h,Nat.cast_one];ring
  simp only [if_true,E]
theorem light_trace (b:Bool) (N:ℕ) (m:ℤ):
    oRank b (N+1) m true=if eligible b N m then ordinary b (N+1) true else 0:=by
  unfold oRank eligible
  rw [actual_ord,ordinary_center_rank]
  have E:((N+1:ℕ):ℤ)+chiralityBit b+1-m=(N:ℤ)+chiralityBit b-m+2*1:=by push_cast;ring
  simp only [if_true,E]
  by_cases Q:(2:ℤ)∣(N:ℤ)+chiralityBit b-m
  · have W:(2:ℤ)∣(N:ℤ)+chiralityBit b-m+2*1:=by omega
    simp only [if_pos W,if_pos Q]
  · have W:¬(2:ℤ)∣(N:ℤ)+chiralityBit b-m+2*1:=by omega
    simp only [if_neg W,if_neg Q]
theorem heavy_trace (b:Bool) (N:ℕ) (m:ℤ) (h:2≤N):
    oRank b (N-2) m false=if eligible b N m then ordinary b (N-2) false else 0:=by
  unfold oRank eligible
  rw [actual_ord,ordinary_center_rank]
  have E:((N-2:ℕ):ℤ)+chiralityBit b-m=(N:ℤ)+chiralityBit b-m+2*(-1):=by
    rw [Nat.cast_sub h,Nat.cast_ofNat];ring
  simp only [Bool.false_eq_true,if_false,add_zero,E]
  by_cases Q:(2:ℤ)∣(N:ℤ)+chiralityBit b-m
  · have W:(2:ℤ)∣(N:ℤ)+chiralityBit b-m+2*(-1):=by omega
    simp only [if_pos W,if_pos Q]
  · have W:¬(2:ℤ)∣(N:ℤ)+chiralityBit b-m+2*(-1):=by omega
    simp only [if_neg W,if_neg Q]
theorem light_trans (b:Bool) (N:ℕ) (m:ℤ) (h:1≤N):
    tRank b N m true=if eligible b N m then transverse b N true else 0:=by
  unfold tRank eligible
  rw [actual_trans b N true (by omega),transverse_center_rank b N m true (by omega)]
  have E:(N:ℤ)+chiralityBit b+1+1-m=(N:ℤ)+chiralityBit b-m+2*1:=by ring
  simp only [if_true,E]
  by_cases Q:(2:ℤ)∣(N:ℤ)+chiralityBit b-m
  · have W:(2:ℤ)∣(N:ℤ)+chiralityBit b-m+2*1:=by omega
    simp only [if_pos W,if_pos Q]
  · have W:¬(2:ℤ)∣(N:ℤ)+chiralityBit b-m+2*1:=by omega
    simp only [if_neg W,if_neg Q]
theorem heavy_trans (b:Bool) (N:ℕ) (m:ℤ) (h:2≤N):
    tRank b (N-1) m false=if eligible b N m then transverse b (N-1) false else 0:=by
  unfold tRank eligible
  rw [actual_trans b (N-1) false (by omega),transverse_center_rank b (N-1) m false (by omega)]
  have E:((N-1:ℕ):ℤ)+chiralityBit b+1-m=(N:ℤ)+chiralityBit b-m:=by
    rw [Nat.cast_sub (by omega:1≤N),Nat.cast_one];ring
  simp only [Bool.false_eq_true,if_false,add_zero,E]

def centralFermion (b:Bool) (N:ℕ) (m:ℤ):ℚ:=
  polarRS N*oRank b N m false+
  (if 1≤N then 4*oRank b (N-1) m true else 0)+2*oRank b (N+1) m true+
  (if 1≤N then 2*tRank b N m true else 0)+
  (if 2≤N then 2*tRank b (N-1) m false else 0)+
  (if 2≤N then 2*oRank b (N-2) m false else 0)

theorem physical_selection (b:Bool) (N:ℕ) (m:ℤ):
    centralFermion b N m=if eligible b N m then physicalFermion b N else 0:=by
  unfold centralFermion physicalFermion physicalLightRS physicalHeavyRS physicalLightTrace
    physicalLightTransverse physicalHeavyTransverse physicalHeavyTrace lightRS heavyRS lightTrace lightTransverse heavyTransverse heavyTrace
  by_cases H:2≤N
  · have A:1≤N:=by omega
    simp only [if_pos H,if_pos A,light_RS,heavy_RS b N m A,light_trace,
      light_trans b N m A,heavy_trans b N m H,heavy_trace b N m H]
    split_ifs <;>simp
  · by_cases A:1≤N
    · simp only [if_neg H,if_pos A,light_RS,heavy_RS b N m A,light_trace,light_trans b N m A]
      split_ifs <;>simp
    · simp only [if_neg H,if_neg A,light_RS,light_trace]
      split_ifs <;>simp

theorem central_fermion_count (b:Bool) (N:ℕ) (m:ℤ):
    centralFermion b N m=if (2:ℤ)∣(N:ℤ)+chiralityBit b-m then 128*harmonicPoly N else 0:=by
  rw [physical_selection,total_actual]
  rfl

theorem standard_double_balance (N:ℕ):
    centralFermion false N 0=actualLensBoson N 2 0:=by
  rw [central_fermion_count,double_cover_count]
  simp [chiralityBit]

theorem alternate_double_selection (N:ℕ):
    centralFermion false N 1=if (2:ℤ)∣(N:ℤ)-1 then 128*harmonicPoly N else 0:=by
  rw [central_fermion_count]
  simp [chiralityBit]

theorem alternate_double_no_common_level (N:ℕ):
    centralFermion false N 1=0∨actualLensBoson N 2 0=0:=by
  rw [alternate_double_selection,double_cover_count]
  by_cases H:(2:ℤ)∣(N:ℤ)
  · have E:¬(2:ℤ)∣(N:ℤ)-1:=by omega
    rw [if_neg E,if_pos H]
    exact Or.inl rfl
  · rw [if_neg H]
    exact Or.inr rfl

end D4FluxActualFermionCentralLevelCount
#print axioms AdS4CFT3.D4FluxActualFermionCentralLevelCount.central_fermion_count
#print axioms AdS4CFT3.D4FluxActualFermionCentralLevelCount.standard_double_balance
