import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm0
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm1
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm2
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm3
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm4
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm5
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm6
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm7
/-!
# Certified denominator clearing for the physical second inward residue
Each positive denominator is a factor of one explicit common
product. Clearing the eight physical contributions separately
makes their final polynomial cancellation small and auditable.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorCombine
open MellinOddKKSecondRadialPrimaryFactor
open MellinOddKKSecondRadialClosedSource (reducedTwo)
noncomputable section
def common (A J:ℚ):ℚ:=128*A*(A+1)*(2*J+3)*(2*J+5)*(2*J+7)*(2*A+2*J-1)*(2*A+2*J+1)^2*(2*A+2*J+3)*(2*A+2*J+5)*(2*A+2*J+7)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)
theorem common_pos {A J:ℚ} (hA:5/2<A) (hJ:0≤J):0<common A J:=by
  have A0:0<A:=by linarith
  unfold common
  have D1:0<2*A+2*J-1:=by linarith
  have D2:0<4*A+2*J-1:=by linarith
  positivity

def factor0 (A J:ℚ):ℚ:=(2*J+3)*(2*J+5)*(2*J+7)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)
theorem clear0 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm0.term A J=MellinOddKKSecondRadialPrimaryFactorTerm0.num A J*factor0 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm0.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm0.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm0.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm0.den A J*factor0 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm0.den factor0;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factor1 (A J:ℚ):ℚ:=2*(2*J+3)*(2*J+5)*(2*J+7)*(2*A+2*J-1)*(2*A+2*J+7)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)
theorem clear1 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm1.term A J=MellinOddKKSecondRadialPrimaryFactorTerm1.num A J*factor1 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm1.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm1.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm1.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm1.den A J*factor1 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm1.den factor1;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factor2 (A J:ℚ):ℚ:=(2*J+3)*(2*J+5)*(2*J+7)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+5)*(2*A+2*J+7)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)
theorem clear2 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm2.term A J=MellinOddKKSecondRadialPrimaryFactorTerm2.num A J*factor2 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm2.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm2.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm2.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm2.den A J*factor2 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm2.den factor2;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factor3 (A J:ℚ):ℚ:=16*A*(A+1)*(2*J+3)*(2*J+5)*(2*J+7)*(2*A+2*J+5)*(2*A+2*J+7)*(4*A+2*J+3)
theorem clear3 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm3.term A J=MellinOddKKSecondRadialPrimaryFactorTerm3.num A J*factor3 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm3.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm3.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm3.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm3.den A J*factor3 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm3.den factor3;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factor4 (A J:ℚ):ℚ:=8*(A+1)*(2*J+5)*(2*J+7)*(2*A+2*J-1)*(2*A+2*J+7)*(4*A+2*J-1)*(4*A+2*J+1)
theorem clear4 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm4.term A J=MellinOddKKSecondRadialPrimaryFactorTerm4.num A J*factor4 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm4.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm4.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm4.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm4.den A J*factor4 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm4.den factor4;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factor5 (A J:ℚ):ℚ:=16*A*(A+1)*(2*J+3)*(2*A+2*J-1)*(2*A+2*J+1)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)
theorem clear5 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm5.term A J=MellinOddKKSecondRadialPrimaryFactorTerm5.num A J*factor5 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm5.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm5.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm5.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm5.den A J*factor5 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm5.den factor5;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factor6 (A J:ℚ):ℚ:=32*(A+1)*(2*J+5)*(2*J+7)*(2*A+2*J-1)*(2*A+2*J+5)*(2*A+2*J+7)*(4*A+2*J+1)
theorem clear6 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm6.term A J=MellinOddKKSecondRadialPrimaryFactorTerm6.num A J*factor6 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm6.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm6.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm6.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm6.den A J*factor6 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm6.den factor6;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factor7 (A J:ℚ):ℚ:=32*(A+1)*(2*J+5)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+7)*(4*A+2*J-1)*(4*A+2*J+1)
theorem clear7 {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*MellinOddKKSecondRadialPrimaryFactorTerm7.term A J=MellinOddKKSecondRadialPrimaryFactorTerm7.num A J*factor7 A J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm7.exact hA hJ]
  have D:0<MellinOddKKSecondRadialPrimaryFactorTerm7.den A J:=by
    unfold MellinOddKKSecondRadialPrimaryFactorTerm7.den
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=MellinOddKKSecondRadialPrimaryFactorTerm7.den A J*factor7 A J:=by unfold common MellinOddKKSecondRadialPrimaryFactorTerm7.den factor7;ring
  rw [H]
  field_simp [D.ne'] <;> ring

def factorFinal (A J:ℚ):ℚ:=8*(2*J+7)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+5)*(2*A+2*J+7)*(4*A+2*J-1)
theorem clearFinal {A J:ℚ} (hA:5/2<A) (hJ:0≤J):common A J*simplified A J=
  ((A-1)*(A+J)*(2*A-1)*(2*A+1)*(A+J+1)*poly A J)*factorFinal A J:=by
  unfold simplified
  have E:0<16*A*(A+1)*(2*J+3)*(2*J+5)*(2*A+2*J+1)*(2*A+2*J+3)*(4*A+2*J+1)*(4*A+2*J+3):=by
    have A0:0<A:=by linarith
    have D1:0<2*A+2*J-1:=by linarith
    have D2:0<4*A+2*J-1:=by linarith
    positivity
  have H:common A J=(16*A*(A+1)*(2*J+3)*(2*J+5)*(2*A+2*J+1)*(2*A+2*J+3)*(4*A+2*J+1)*(4*A+2*J+3))*factorFinal A J:=by
    unfold common factorFinal;ring
  rw [H]
  field_simp [E.ne'] <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem reduced {A J:ℚ} (hA:5/2<A) (hJ:0≤J):residue A J=simplified A J:=by
  apply (mul_right_inj' (common_pos hA hJ).ne').mp
  have H:residue A J=MellinOddKKSecondRadialPrimaryFactorTerm0.term A J+MellinOddKKSecondRadialPrimaryFactorTerm1.term A J+MellinOddKKSecondRadialPrimaryFactorTerm2.term A J+MellinOddKKSecondRadialPrimaryFactorTerm3.term A J+MellinOddKKSecondRadialPrimaryFactorTerm4.term A J+MellinOddKKSecondRadialPrimaryFactorTerm5.term A J+MellinOddKKSecondRadialPrimaryFactorTerm6.term A J+MellinOddKKSecondRadialPrimaryFactorTerm7.term A J:=by
    unfold residue rawSecond subLeading subFirst reducedTwo MellinOddKKSecondRadialPrimaryFactorTerm0.term MellinOddKKSecondRadialPrimaryFactorTerm1.term MellinOddKKSecondRadialPrimaryFactorTerm2.term MellinOddKKSecondRadialPrimaryFactorTerm3.term MellinOddKKSecondRadialPrimaryFactorTerm4.term MellinOddKKSecondRadialPrimaryFactorTerm5.term MellinOddKKSecondRadialPrimaryFactorTerm6.term MellinOddKKSecondRadialPrimaryFactorTerm7.term
    ring
  rw [H]
  simp only [mul_add]
  rw [clear0 hA hJ,clear1 hA hJ,clear2 hA hJ,clear3 hA hJ,clear4 hA hJ,clear5 hA hJ,clear6 hA hJ,clear7 hA hJ,clearFinal hA hJ]
  unfold MellinOddKKSecondRadialPrimaryFactorTerm0.num factor0 MellinOddKKSecondRadialPrimaryFactorTerm1.num factor1 MellinOddKKSecondRadialPrimaryFactorTerm2.num factor2 MellinOddKKSecondRadialPrimaryFactorTerm3.num factor3 MellinOddKKSecondRadialPrimaryFactorTerm4.num factor4 MellinOddKKSecondRadialPrimaryFactorTerm5.num factor5 MellinOddKKSecondRadialPrimaryFactorTerm6.num factor6 MellinOddKKSecondRadialPrimaryFactorTerm7.num factor7 poly factorFinal
  ring

#print axioms reduced
end
end AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorCombine
