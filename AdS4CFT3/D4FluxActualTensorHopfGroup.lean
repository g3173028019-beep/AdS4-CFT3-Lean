import AdS4CFT3.D4FluxActualTensorNullHopfCharacter
import AdS4CFT3.D4FluxActualTensorHopfDifferential

/-! # True polynomial tensor circle group laws

The scalar action is the actual exterior grade-zero action
under its constant exterior embedding. Its group and period
laws, together with the null two-slot character identity,
give the corresponding laws for the full polynomial vector
and rank-two tensor actions. These prepare the finite
geometric Reynolds projection on the actual tensor kernel.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHopfGroup
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P A Form)
open D4FluxActualTensorPolynomialTT (Field VecField scalarEmbed scalarEmbed_apply scalarEmbed_inj)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualFormHopfPullback (polyRotate exteriorRotate circle_pullback pullback)
open D4FluxActualFormCircleCharacter (phase circle circle_add circle_zero circle_period
  phase_add_angle phase_zero_angle phase_period)
open D4FluxActualTensorHighestHopfCharacter (tensorTurn vTurn)
open D4FluxActualTensorNullCoordinates (read write read_write write_read VRead VWrite VRead_write VWrite_read)
open D4FluxActualTensorNullHopfCharacter (read_turn vread_turn tensorTurnLin vTurnLin)
open scoped TensorProduct

theorem scalar_circle (t:ℝ) (f:P):circle t (scalarEmbed f)=scalarEmbed (polyRotate t f):=by
  rw [circle_pullback,pullback,scalarEmbed_apply,TensorProduct.map_tmul,scalarEmbed_apply]
  simp
theorem poly_zero (f:P):polyRotate 0 f=f:=by
  apply scalarEmbed_inj
  rw [←scalar_circle,circle_zero]
theorem poly_add (t s:ℝ) (f:P):polyRotate t (polyRotate s f)=polyRotate (t+s) f:=by
  apply scalarEmbed_inj
  rw [←scalar_circle,←scalar_circle,circle_add,scalar_circle]
theorem poly_period (t:ℝ) (f:P):polyRotate (t+2*Real.pi) f=polyRotate t f:=by
  apply scalarEmbed_inj
  rw [←scalar_circle,←scalar_circle,circle_period]

theorem read_inj:Function.Injective read:=by
  intro T U E
  have G:=congrArg write E
  simpa only [write_read] using G
theorem VRead_inj:Function.Injective VRead:=by
  intro v w E
  have G:=congrArg VWrite E
  simpa only [VWrite_read] using G
theorem tensor_zero (T:Field):tensorTurn 0 T=T:=by
  apply read_inj
  rw [read_turn]
  simp [phase_zero_angle,poly_zero]
theorem tensor_add (t s:ℝ) (T:Field):tensorTurn t (tensorTurn s T)=tensorTurn (t+s) T:=by
  apply read_inj
  rw [read_turn,read_turn,read_turn]
  funext ij
  simp only [map_smul,smul_smul,poly_add,phase_add_angle]
theorem tensor_period (t:ℝ) (T:Field):tensorTurn (t+2*Real.pi) T=tensorTurn t T:=by
  apply read_inj
  rw [read_turn,read_turn]
  simp [phase_period,poly_period]
theorem vector_zero (v:VecField):vTurn 0 v=v:=by
  apply VRead_inj
  rw [vread_turn]
  simp [phase_zero_angle,poly_zero]
theorem vector_add (t s:ℝ) (v:VecField):vTurn t (vTurn s v)=vTurn (t+s) v:=by
  apply VRead_inj
  rw [vread_turn,vread_turn,vread_turn]
  funext i
  simp only [map_smul,smul_smul,poly_add,phase_add_angle]
theorem vector_period (t:ℝ) (v:VecField):vTurn (t+2*Real.pi) v=vTurn t v:=by
  apply VRead_inj
  rw [vread_turn,vread_turn]
  simp [phase_period,poly_period]
end D4FluxActualTensorHopfGroup
#print axioms AdS4CFT3.D4FluxActualTensorHopfGroup.tensor_add
