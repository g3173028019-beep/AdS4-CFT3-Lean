import AdS4CFT3.D4FluxActualTensorCartanReynolds

/-! # Four genuine commuting circles from faithful diagonal coordinates

For a specified actual linear action and jointly separating
linear coordinate functionals, an exact per-coordinate
phase formula proves the genuine circle laws and mutual
commutation. This elementary criterion does not assume an
abstract group representation; it certifies the concrete
polynomial actions already constructed on the actual fields.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanDiagonalAction
open D4FluxActualTensorCartanReynolds (FourCircle)
open D4FluxActualTensorExactReynolds (Circle)
open D4FluxActualFormCircleCharacter (phase phase_zero_angle phase_add_angle phase_period)
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
variable {ι:Type*}

def Faithful (c:ι→E→ₗ[ℂ]ℂ):Prop:=∀x y:E,(∀i:ι,c i x=c i y)→x=y

def fourOfDiagonal (turn:Fin 4→ℝ→E→ₗ[ℂ]E) (c:ι→E→ₗ[ℂ]ℂ)
    (w:Fin 4→ι→ℤ) (I:Faithful c)
    (D:∀a:Fin 4,∀t:ℝ,∀v:E,∀i:ι,c i (turn a t v)=phase (w a i) t*c i v):
    FourCircle E where
  plane a:=
    { turn:=turn a
      zero:=fun v=>I _ _ (fun i=>by rw [D,phase_zero_angle,one_mul])
      add:=fun t s v=>I _ _ (fun i=>by rw [D,D,D,phase_add_angle];ring)
      period:=fun t v=>I _ _ (fun i=>by rw [D,D,phase_period]) }
  commute a b t s v:=I _ _ (fun i=>by rw [D,D,D,D];ring)

theorem fourOfDiagonal_apply (turn:Fin 4→ℝ→E→ₗ[ℂ]E) (c:ι→E→ₗ[ℂ]ℂ)
    (w:Fin 4→ι→ℤ) (I:Faithful c)
    (D:∀a:Fin 4,∀t:ℝ,∀v:E,∀i:ι,c i (turn a t v)=phase (w a i) t*c i v)
    (a:Fin 4) (t:ℝ) (v:E):
    ((fourOfDiagonal turn c w I D).plane a).turn t v=turn a t v:=rfl

end D4FluxActualTensorCartanDiagonalAction
#print axioms AdS4CFT3.D4FluxActualTensorCartanDiagonalAction.fourOfDiagonal
