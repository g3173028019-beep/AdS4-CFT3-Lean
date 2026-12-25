import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm0
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm1
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm2
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm3
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm4
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm5
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm6
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm7
/-!
# Specialized physical p=11 second-radial residue, without the large bivariate combine
Every original physical term is the checked exact rational term from the all-spin tree solver.
Only A=15/2 is specialized; the common polynomial denominator is factored exactly.
This gives the actual τ11 charge-eleven tree primary without replaying generic Combine.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeElevenSecondResidue
open MellinOddKKSecondRadialPrimaryFactor
open MellinOddKKSecondRadialClosedSource (reducedTwo)
noncomputable section
def den (J:ℚ):ℚ:=522240*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def factor0 (J:ℚ):ℚ:=(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem clear0 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm0.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm0.num (15/2) J*factor0 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm0.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm0.den (15/2) J*factor0 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm0.den factor0;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm0.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm0.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def factor1 (J:ℚ):ℚ:=8*(J + 7)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem clear1 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm1.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm1.num (15/2) J*factor1 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm1.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm1.den (15/2) J*factor1 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm1.den factor1;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm1.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm1.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def factor2 (J:ℚ):ℚ:=16*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem clear2 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm2.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm2.num (15/2) J*factor2 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm2.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm2.den (15/2) J*factor2 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm2.den factor2;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm2.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm2.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def factor3 (J:ℚ):ℚ:=4080*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 33)
theorem clear3 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm3.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm3.num (15/2) J*factor3 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm3.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm3.den (15/2) J*factor3 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm3.den factor3;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm3.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm3.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def factor4 (J:ℚ):ℚ:=272*(J + 7)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)
theorem clear4 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm4.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm4.num (15/2) J*factor4 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm4.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm4.den (15/2) J*factor4 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm4.den factor4;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm4.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm4.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def factor5 (J:ℚ):ℚ:=4080*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem clear5 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm5.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm5.num (15/2) J*factor5 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm5.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm5.den (15/2) J*factor5 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm5.den factor5;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm5.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm5.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def factor6 (J:ℚ):ℚ:=2176*(J + 7)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 31)
theorem clear6 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm6.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm6.num (15/2) J*factor6 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm6.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm6.den (15/2) J*factor6 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm6.den factor6;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm6.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm6.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def factor7 (J:ℚ):ℚ:=2176*(J + 7)*(J + 8)*(J + 11)*(2*J + 5)*(2*J + 29)*(2*J + 31)
theorem clear7 {J:ℚ} (H:0≤J):den J*MellinOddKKSecondRadialPrimaryFactorTerm7.term (15/2) J=MellinOddKKSecondRadialPrimaryFactorTerm7.num (15/2) J*factor7 J:=by
  rw [MellinOddKKSecondRadialPrimaryFactorTerm7.exact (by norm_num:5/2<(15/2:ℚ)) H]
  have E:den J=MellinOddKKSecondRadialPrimaryFactorTerm7.den (15/2) J*factor7 J:=by
    unfold den MellinOddKKSecondRadialPrimaryFactorTerm7.den factor7;ring
  have P:0<MellinOddKKSecondRadialPrimaryFactorTerm7.den (15/2) J:=by unfold MellinOddKKSecondRadialPrimaryFactorTerm7.den;ring_nf;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

def targetNum (J:ℚ):ℚ:=(15/2-1)*(15/2+J)*(2*(15/2)-1)*(2*(15/2)+1)*(15/2+J+1)*poly (15/2) J
def targetDen (J:ℚ):ℚ:=16*(15/2)*(15/2+1)*(2*J+3)*(2*J+5)*(2*(15/2)+2*J+1)*(2*(15/2)+2*J+3)*(4*(15/2)+2*J+1)*(4*(15/2)+2*J+3)
def targetFactor (J:ℚ):ℚ:=128*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 29)
theorem target_clear {J:ℚ} (H:0≤J):den J*simplified (15/2) J=targetNum J*targetFactor J:=by
  have E:den J=targetDen J*targetFactor J:=by unfold den targetDen targetFactor;ring
  have P:0<targetDen J:=by unfold targetDen;positivity
  have S:simplified (15/2) J=targetNum J/targetDen J:=rfl
  rw [S,E]
  field_simp [P.ne'] <;> ring

theorem pieces (J:ℚ):den J*residue (15/2) J=
    den J*MellinOddKKSecondRadialPrimaryFactorTerm0.term (15/2) J+
    den J*MellinOddKKSecondRadialPrimaryFactorTerm1.term (15/2) J+
    den J*MellinOddKKSecondRadialPrimaryFactorTerm2.term (15/2) J+
    den J*MellinOddKKSecondRadialPrimaryFactorTerm3.term (15/2) J+
    den J*MellinOddKKSecondRadialPrimaryFactorTerm4.term (15/2) J+
    den J*MellinOddKKSecondRadialPrimaryFactorTerm5.term (15/2) J+
    den J*MellinOddKKSecondRadialPrimaryFactorTerm6.term (15/2) J+
    den J*MellinOddKKSecondRadialPrimaryFactorTerm7.term (15/2) J:=by
  unfold residue rawSecond subLeading subFirst reducedTwo
  unfold MellinOddKKSecondRadialPrimaryFactorTerm0.term MellinOddKKSecondRadialPrimaryFactorTerm1.term MellinOddKKSecondRadialPrimaryFactorTerm2.term MellinOddKKSecondRadialPrimaryFactorTerm3.term MellinOddKKSecondRadialPrimaryFactorTerm4.term MellinOddKKSecondRadialPrimaryFactorTerm5.term MellinOddKKSecondRadialPrimaryFactorTerm6.term MellinOddKKSecondRadialPrimaryFactorTerm7.term
  ring

theorem exact {J:ℚ}(H:0≤J):residue (15/2) J=simplified (15/2) J:=by
  apply mul_left_cancel₀ (den_pos H).ne'
  rw [pieces,clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,target_clear H]
  unfold targetNum targetFactor poly MellinOddKKSecondRadialPrimaryFactorTerm0.num factor0 MellinOddKKSecondRadialPrimaryFactorTerm1.num factor1 MellinOddKKSecondRadialPrimaryFactorTerm2.num factor2 MellinOddKKSecondRadialPrimaryFactorTerm3.num factor3 MellinOddKKSecondRadialPrimaryFactorTerm4.num factor4 MellinOddKKSecondRadialPrimaryFactorTerm5.num factor5 MellinOddKKSecondRadialPrimaryFactorTerm6.num factor6 MellinOddKKSecondRadialPrimaryFactorTerm7.num factor7
  ring
#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddChargeElevenSecondResidue
