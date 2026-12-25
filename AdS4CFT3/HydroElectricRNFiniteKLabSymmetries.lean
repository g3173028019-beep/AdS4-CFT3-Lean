import AdS4CFT3.HydroElectricRNFiniteKLabRetarded
/-!
# Charge conjugation and spatial reflection of the actual finite-k response

The electric-sign reversal leaves the symmetric diagonal master
responses invariant, reversing every charge/stress mixed entry.
Reflection in the Fourier momentum direction reverses the boundary
h_xy source and stress response, leaving h_ty and a_y unchanged.
These statements are about the exact fixed laboratory-source
response and include its real-frequency boundary values.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def chargeConjugate (J:LabSource):LabSource:=⟨J.ty,J.xy,-J.ay⟩
def spatialReflect (J:LabSource):LabSource:=⟨J.ty,-J.xy,J.ay⟩

lemma charge_conjugate_entries (a k n:ℝ) (s P M:ℂ) (J:LabSource):
    matrixTime a k (-n) s P M (chargeConjugate J)=matrixTime a k n s P M J ∧
    matrixSpace a k (-n) s P M (chargeConjugate J)=matrixSpace a k n s P M J ∧
    matrixElectric a k (-n) s P M (chargeConjugate J)= -matrixElectric a k n s P M J:=by
  have m:k*(-n)= -(k*n):=by ring
  unfold matrixTime matrixSpace matrixElectric chargeConjugate
  dsimp only;rw [m]
  unfold YA
  push_cast;refine ⟨by ring,by ring,by ring⟩

theorem actual_charge_conjugation (a k n:ℝ) (ha:0≤a) (hot:a<3) (J:LabSource) (s:ℂ):
    labTime a k (-n) ha hot (chargeConjugate J) s=labTime a k n ha hot J s ∧
    labSpace a k (-n) ha hot (chargeConjugate J) s=labSpace a k n ha hot J s ∧
    labElectric a k (-n) ha hot (chargeConjugate J) s= -labElectric a k n ha hot J s:=by
  exact charge_conjugate_entries a k n s (labPlus a k ha hot s) (labMinus a k ha hot s) J

lemma spatial_reflect_entries (a k n:ℝ) (s P M:ℂ) (J:LabSource):
    matrixTime a (-k) n s P M (spatialReflect J)=matrixTime a k n s P M J ∧
    matrixSpace a (-k) n s P M (spatialReflect J)= -matrixSpace a k n s P M J ∧
    matrixElectric a (-k) n s P M (spatialReflect J)=matrixElectric a k n s P M J:=by
  unfold matrixTime matrixSpace matrixElectric spatialReflect
  dsimp only;rw [show (-k)^2=k^2 by ring]
  unfold YA;push_cast
  refine ⟨by ring,by ring,by ring⟩

theorem actual_spatial_reflection (a k n:ℝ) (ha:0≤a) (hot:a<3) (J:LabSource) (s:ℂ):
    labTime a (-k) n ha hot (spatialReflect J) s=labTime a k n ha hot J s ∧
    labSpace a (-k) n ha hot (spatialReflect J) s= -labSpace a k n ha hot J s ∧
    labElectric a (-k) n ha hot (spatialReflect J) s=labElectric a k n ha hot J s:=by
  unfold labTime labSpace labElectric labPlus labMinus
  rw [show (-k)^2=k^2 by ring]
  exact spatial_reflect_entries a k n s (greenCurve a (k^2) (rootP a (k^2)) ha hot s)
    (greenCurve a (k^2) (rootM a (k^2)) ha hot s) J

end AdS4CFT3.Planar.Hydro.FiniteKStability
