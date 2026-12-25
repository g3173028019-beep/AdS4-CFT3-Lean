import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCoefficients
import AdS4CFT3.ThermalHairPolarFiniteTransfer
/-!
# Genuine finite-radius RN analytic Cauchy propagation matrix
On any x ∈ [r,1] with r>0 the nonextremal RN lapse F is
strictly positive, including the regular UV endpoint x=1.
The actual two physical variables (Y,Y_x) obey
Y'=D, D'=[V_h Y−(F_x+2s)D]/F.
This affine complex-frequency matrix is embedded in the
already proved finite-transfer five-slot carrier; the
three unused coordinates have exactly zero evolution.
No guessed frequency interpolation or independent source
kernel is introduced.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

def rnMatrixEntry (i j:Fin 5):Mat:=
  (ContinuousLinearMap.proj j).smulRight (Pi.single i (1:ℂ))

lemma rnMatrixEntry_apply (i j k:Fin 5) (v:Fin 5 → ℂ):rnMatrixEntry i j v k=(if k=i then v j else 0):=by
  unfold rnMatrixEntry
  simp [Pi.single_apply,mul_ite]

lemma horizon_poly_exterior_positive {a r:ℝ} (ha:0≤a) (hot:a<3) (R:0<r)
    (x:Icc r (1:ℝ)):0<horizonPoly a x:=by
  rw [←hot_horizon_poly_exact]
  apply exterior_positive ha hot
  exact ⟨by linarith [x.2.2],by linarith [x.2.1]⟩

def rnPolyField (a r:ℝ):Icc r (1:ℝ)→ℂ:=fun x=>(horizonPoly a x:ℂ)
def rnPolySlope (a r:ℝ):Icc r (1:ℝ)→ℂ:=fun x=>(horizonPolySlope a x:ℂ)
def rnPolyPotential (a K c r:ℝ):Icc r (1:ℝ)→ℂ:=fun x=>(horizonPotential a K c x:ℂ)

lemma rnPolyField_cont (a r:ℝ):Continuous (rnPolyField a r):=by
  unfold rnPolyField horizonPoly
  fun_prop
lemma rnPolySlope_cont (a r:ℝ):Continuous (rnPolySlope a r):=by
  unfold rnPolySlope horizonPolySlope
  fun_prop
lemma rnPolyPotential_cont (a K c r:ℝ):Continuous (rnPolyPotential a K c r):=by
  unfold rnPolyPotential horizonPotential
  fun_prop

def rnExteriorMatrix0 (a K c r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r):Coeff r 1:=
  ⟨fun x=>rnMatrixEntry 0 1+
      (rnPolyPotential a K c r x/rnPolyField a r x) • rnMatrixEntry 1 0-
      (rnPolySlope a r x/rnPolyField a r x) • rnMatrixEntry 1 1,by
    have NZ:∀x,rnPolyField a r x≠0:=fun x=>ofReal_ne_zero.mpr (horizon_poly_exterior_positive ha hot R x).ne'
    exact (continuous_const.add (((rnPolyPotential_cont a K c r).div (rnPolyField_cont a r) NZ).smul continuous_const)).sub
      (((rnPolySlope_cont a r).div (rnPolyField_cont a r) NZ).smul continuous_const)⟩

def rnExteriorMatrix1 (a r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r):Coeff r 1:=
  ⟨fun x=> (-(2:ℂ)/rnPolyField a r x) • rnMatrixEntry 1 1,by
    have NZ:∀x,rnPolyField a r x≠0:=fun x=>ofReal_ne_zero.mpr (horizon_poly_exterior_positive ha hot R x).ne'
    exact (continuous_const.div (rnPolyField_cont a r) NZ).smul continuous_const⟩

def rnExteriorMatrix (a K c r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r) (s:ℂ):Coeff r 1:=
  rnExteriorMatrix0 a K c r ha hot R+s • rnExteriorMatrix1 a r ha hot R

theorem rnExterior_row0 (a K c r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r)
    (s:ℂ) (x:Icc r (1:ℝ)) (v:Fin 5 → ℂ):rnExteriorMatrix a K c r ha hot R s x v 0=v 1:=by
  simp [rnExteriorMatrix,rnExteriorMatrix0,rnExteriorMatrix1,rnMatrixEntry_apply]

theorem rnExterior_row1 (a K c r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r)
    (s:ℂ) (x:Icc r (1:ℝ)) (v:Fin 5 → ℂ):rnExteriorMatrix a K c r ha hot R s x v 1=
      ((horizonPotential a K c x:ℂ)*v 0-
        ((horizonPolySlope a x:ℂ)+2*s)*v 1)/(horizonPoly a x:ℂ):=by
  simp [rnExteriorMatrix,rnExteriorMatrix0,rnExteriorMatrix1,rnMatrixEntry_apply,
    rnPolyPotential,rnPolyField,rnPolySlope]
  ring

theorem rnExterior_unused_rows (a K c r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r)
    (s:ℂ) (x:Icc r (1:ℝ)) (v:Fin 5 → ℂ) (i:Fin 5) (i0:i≠0) (i1:i≠1):
    rnExteriorMatrix a K c r ha hot R s x v i=0:=by
  simp [rnExteriorMatrix,rnExteriorMatrix0,rnExteriorMatrix1,rnMatrixEntry_apply,i0,i1]

theorem rnExterior_action_entire (a K c r:ℝ) (ha:0≤a) (hot:a<3) (R:0<r) (s₀:ℂ):
    AnalyticAt ℂ (fun s=>times (rnExteriorMatrix a K c r ha hot R s)) s₀:=by
  have E:(fun s=>times (rnExteriorMatrix a K c r ha hot R s))=
      (fun s=>times (rnExteriorMatrix0 a K c r ha hot R)+s • times (rnExteriorMatrix1 a r ha hot R)):=by
    funext s
    change multiplyMatrixLinear (rnExteriorMatrix0 a K c r ha hot R+s • rnExteriorMatrix1 a r ha hot R)=_
    rw [map_add,map_smul]
    rfl
  rw [E]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
