import AdS4CFT3.MellinOddKKFifthSpinTenRay
import AdS4CFT3.MellinOddKKPrimaryExactProfile
/-!
# Independent crossed-contour threshold versus radial descendant inversion

The two odd-charge Einstein contours give a Pochhammer ratio whose
product length grows with the external charge. The triangular Barnes/Mack
solver instead fits local primary coefficients at increasing physical
spin. Shifting the Pochhammer arguments gives an exact, charge-uniform
recursion *in spin*, then matches these two inputs at every even spin
through 10, not merely asymptotically or for a finite set of charges.
-/
namespace AdS4CFT3.MellinOddKKCrossedContourThreshold
open MellinOddKKPrimaryExactProfile (C R normalization normalization_ne)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFifthTriangle (table)
noncomputable section

theorem shift (n:ℕ) (z:ℚ):R n (z+1)*z=R n z*(z+n) := by
  induction n with
  | zero=>simp [R]
  | succ n h=>
    rw [R,R]
    push_cast
    linear_combination (z+1+n)*h

theorem rising_pos (n:ℕ) {z:ℚ} (hz:0<z):0<R n z := by
  induction n with
  | zero=>simp [R]
  | succ n ih=>exact mul_pos (add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg _)) ih

theorem contour_ne (b J:ℕ):C b J≠0 := by
  change normalization b*R (b+1) (J+1/2)/R (b+1) (J+1)≠0
  exact div_ne_zero (mul_ne_zero (normalization_ne _) (rising_pos _ (by positivity)).ne')
    (rising_pos _ (by positivity)).ne'

def step (p:ℚ) (J:ℕ):ℚ:=((2*(J:ℚ)+2)/(2*(J:ℚ)+1))*((p+2*(J:ℚ))/(p+(2*(J:ℚ)+1)))
def tower (p:ℚ):ℕ→ℚ
  | 0=>1
  | J+1=>tower p J * step p J

theorem contour_step (b J:ℕ):C b (J+1)=C b J*step (oddCharge b) J := by
  let n:=b+1
  let z:ℚ:=(J:ℚ)+1/2
  let w:ℚ:=(J:ℚ)+1
  have hz:0<z:=by dsimp [z];positivity
  have hw:0<w:=by dsimp [w];positivity
  have A:R n (z+1)=R n z*(z+n)/z:=(eq_div_iff hz.ne').2 (shift n z)
  have B:R n (w+1)=R n w*(w+n)/w:=(eq_div_iff hw.ne').2 (shift n w)
  have castShift:((J+1:ℕ):ℚ)+1/2=z+1:=by dsimp [z];push_cast;ring
  have castShift':((J+1:ℕ):ℚ)+1=w+1:=by dsimp [w];push_cast;ring
  have f:step (oddCharge b) J=w/z*((z+n)/(w+n)):=by
    dsimp [step,oddCharge,z,w,n]
    push_cast
    field_simp (disch:=positivity)
    ring
  change normalization b * R n (((J+1:ℕ):ℚ)+1/2) / R n (((J+1:ℕ):ℚ)+1) =
    normalization b * R n z / R n w * step (oddCharge b) J
  rw [castShift,castShift',A,B,f]
  field_simp [hz.ne',hw.ne',(rising_pos n hw).ne',(add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg n)).ne']
  <;> ring

theorem contour (b J:ℕ):C b J/C b 0=tower (oddCharge b) J := by
  induction J with
  | zero=>simp [tower,contour_ne]
  | succ J h=>rw [tower,←h,contour_step];ring

theorem table_agrees (p:ℚ) {l:ℕ} (small:l≤5):table p 0 l=tower p (2*l) := by
  rcases l with _|_|_|_|_|_|l
  any_goals omega
  all_goals
    norm_num [table,MellinOddKKFourthTriangle.table,MellinOddKKTriangularReplay.proposed,
      MellinOddKKFifthTriangle.spin10,MellinOddKKFourthTriangle.spin8,tower,step,
      div_eq_mul_inv,mul_inv_rev,add_assoc]
    <;> ring
theorem match_even (b l:ℕ) (small:l≤5):spectrum (oddCharge b) 0 l=C b (2*l)/C b 0 := by
  rw [contour,←table_agrees _ small]
  have hp:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  rcases lt_or_eq_of_le small with h|rfl
  · rw [MellinOddKKFifthTriangle.lower _ _ _ (by omega)]
    exact MellinOddKKFourthUniversalPrimary.complete hp _ _ (by omega)
  · exact MellinOddKKFifthSpinTenRay.primary hp

#print axioms match_even
end
end AdS4CFT3.MellinOddKKCrossedContourThreshold
