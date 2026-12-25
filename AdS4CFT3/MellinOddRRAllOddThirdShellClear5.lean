import AdS4CFT3.MellinOddRRAllOddThirdShellData
/-! Exact physical contribution 5 to the independent third odd shell. -/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

/-- Normalize the shifted quartic and all affine denominators
before clearing them, so repeated common factors cancel exactly. -/
def P₅ (J:ℚ):ℚ:=3*J^4+72*J^3+784*J^2+4224*J+7817

theorem shiftDelta (J:ℚ):deltaOne (J+2)=
    15*(J+7)*(2*J+11)*P₅ J/(28*(J+4)*(J+6)*(J+8)*(J+9)*(2*J+7)*(2*J+17)):=by
  unfold deltaOne P₅
  congr 1 <;> ring

theorem reduced5 {J:ℚ} (H:0≤J):term5 J=num5 J/den5 J:=by
  unfold term5
  rw [shiftDelta]
  have YS:Y (J+2)=-2*(J+2)*(J+1)/(2*J+3):=by unfold Y;congr 1 <;> ring
  rw [YS]
  unfold num5 den5 shapeShift
  change ((J+1)*(2*J+7)*(2*J+9)/(64*(J+3)*(J+4)*(J+7)))*
    (15*(J+7)*(2*J+11)*P₅ J/(28*(J+4)*(J+6)*(J+8)*(J+9)*(2*J+7)*(2*J+17)))*
    (-2*(J+2)*(J+1)/(2*J+3))=
    -15*(J+1)^2*(J+2)*(2*J+9)*(2*J+11)*P₅ J/
      (896*(J+3)*(J+4)^2*(J+6)*(J+8)*(J+9)*(2*J+3)*(2*J+17))
  let C:ℚ:=2*(J+7)*(2*J+7)
  let N:ℚ:=-15*(J+1)^2*(J+2)*(2*J+9)*(2*J+11)*P₅ J
  let D:ℚ:=896*(J+3)*(J+4)^2*(J+6)*(J+8)*(J+9)*(2*J+3)*(2*J+17)
  have HC:C≠0:=by unfold C;positivity
  change _=N/D
  calc
    _=((J+1)*(2*J+7)*(2*J+9)*(15*(J+7)*(2*J+11)*P₅ J)*(-2*(J+2)*(J+1)))/
      ((64*(J+3)*(J+4)*(J+7))*(28*(J+4)*(J+6)*(J+8)*(J+9)*(2*J+7)*(2*J+17))*(2*J+3)):=by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
    _=(N*C)/(D*C):=by
      congr 1 <;> simp only [N,D,C] <;> ring
    _=N/D:=mul_div_mul_right _ _ HC

theorem clear5 {J:ℚ} (H:0≤J):den J*term5 J=num5 J*factor5 J:=by
  rw [reduced5 H]
  have E:den J=den5 J*factor5 J:=by unfold den den5 factor5;ring
  have P:0<den5 J:=by unfold den5;positivity
  rw [E]
  calc
    _=factor5 J*((num5 J/den5 J)*den5 J):=by ring
    _=num5 J*factor5 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear5
end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
