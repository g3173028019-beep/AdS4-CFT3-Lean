import AdS4CFT3.MellinOddKKFirstRadialWeightShifts
/-!
# Cancel the original absolute Ward head on the leading spin edge

The incoming collinear angular coefficient contains A=(p+4)/2,
whereas the independent ancillary's leading Einstein tower uses
p/2 and (p+1)/2. The two shifted endpoint factors in each
Pochhammer cancel the exact physical Ward head. This gives the
actual all-spin leading coefficient in the notebook's factorial
normalization, prior to applying the signed absolute gravity unit.
-/
namespace AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFirstRadialWeightShifts (poch_shift leading)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKChargeReadout (a₀ ward₀ head₀ spectrum)
noncomputable section

def closed (p:ℚ) (J:ℕ):ℚ:=
  ((J.factorial:ℚ)*poch (p/2) J)/(poch (1/2) J*poch ((p+1)/2) J)

theorem two_shift {a:ℚ} (ha:0<a) (J:ℕ):
    poch (a+2) J=poch a J*(a+J)*(a+J+1)/(a*(a+1)):=by
  rw [show a+2=a+1+1 by ring,poch_shift (by positivity:0<a+1),poch_shift ha]
  have E:a+1≠0:=by positivity
  field_simp [ha.ne',E] <;> ring

theorem head_cancel {p:ℚ} (hp:1<p) (J:ℕ):
    weight (a₀ p) J/head₀ p 0 J=closed p J:=by
  let a:=p/2
  have a0:0<a:=by unfold a;linarith
  have p0:0<p:=by linarith
  have p1:0<p-1:=by linarith
  have P:poch (1/2) J≠0:=(positive (by norm_num) _).ne'
  have Q:poch (a+1/2) J≠0:=(positive (by positivity) _).ne'
  have E:a₀ p=a+2:=by unfold a₀ a;ring
  have F:(p+1)/2=a+1/2:=by unfold a;ring
  unfold weight head₀ closed
  rw [E,F,show p+2*(0:ℕ)=p by norm_num]
  simp only [Nat.mul_zero,Nat.zero_add]
  rw [show a+2+1/2=(a+1/2)+2 by ring,two_shift a0,two_shift (by positivity:0<a+1/2)]
  unfold ward₀
  simp only [Nat.cast_zero,mul_zero,add_zero]
  unfold a at *
  field_simp [P,Q,p0.ne',p1.ne'] <;> ring

theorem actual (p l:ℕ) (hp:1<(p:ℚ)):spectrum p 0 l=closed p (2*l):=by
  rw [leading p l hp,head_cancel hp]

#print axioms head_cancel
#print axioms actual
end
end AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
