import AdS4CFT3.MellinOddKKThirdRadialInverseForm
/-!
# Explicit intermediate shell and full depth-three wave factors

The physical finite inverse and absolute radial factors simplify
to these rational functions. Each separate shell identity is
certified below in its own bounded module; the final sum is a
separate exact algebraic cancellation.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialIntermediateShellForms
noncomputable section
def read01 (A J:ℚ):ℚ:=-3*J*(A+J)^2*(2*A+J)*(J-1)*(A+J-3)*(A+J-2)*(A+J-1)*(A+J+1)*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)*(4*A+2*J+3)/(512*A^3*(A+1)^2*(A+2)^2*(2*A+2*J-5)*(2*A+2*J-3)^2*(2*A+2*J-1)^2*(2*A+2*J+1)*(2*A+2*J+3))

def shell01 (A J:ℚ):ℚ:=-J*(A+J)^2*(2*A+J)*(J-1)*(A+J+1)*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)/(16*A*(2*A+2*J-3)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+3)*(4*A+2*J-1)*(4*A+2*J+1))

def read11 (A J:ℚ):ℚ:=(A+J)^2*(2*A+J)*(A+J-3)*(A+J-2)*(A+J-1)^2*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)/(64*(A+1)^2*(A+2)^2*(2*A+2*J-5)*(2*A+2*J-3)^2*(2*A+2*J-1)^2*(2*A+2*J+1))

def shell11 (A J:ℚ):ℚ:=-J*(A+J)^2*(2*A-1)*(2*A+J)*(J-1)*(A+J-1)*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)/(16*A*(2*J-1)*(2*A+2*J-3)*(2*A+2*J-1)*(2*A+2*J+1)*(4*A+2*J-1)*(4*A+2*J+1))

def read02 (A J:ℚ):ℚ:=9*J*(A+J)*(2*A+J)*(J-3)*(J-2)*(J-1)*(A+J-3)*(A+J-2)*(2*A+J-1)*(4*A+2*J+1)*(4*A+2*J+3)/(512*A^3*(A+1)^3*(A+2)^2*(2*A+2*J-5)^2*(2*A+2*J-3)*(2*A+2*J-1)*(2*A+2*J+1))

def shell02 (A J:ℚ):ℚ:=3*J*(A+J)*(2*A+J)*(J-3)*(J-2)*(J-1)*(2*A+J-1)/(16*A*(A+1)*(A+J-1)*(2*A+2*J-5)*(2*A+2*J+1)*(4*A+2*J-1))

def read12 (A J:ℚ):ℚ:=-(2*A+J)*(J-3)*(J-2)*(A+J-3)*(A+J-2)*(A+J-1)*(2*A+J-1)*(4*A+2*J+1)/(32*(A+1)^3*(A+2)^2*(2*A+2*J-5)^2*(2*A+2*J-3)*(2*A+2*J-1))

def shell12 (A J:ℚ):ℚ:=J*(2*A-1)*(2*A+J)*(J-3)*(J-2)*(J-1)*(2*A+J-1)/(8*A*(A+1)*(2*J-1)*(2*A+2*J-5)*(4*A+2*J-1))

def read22 (A J:ℚ):ℚ:=(2*A+J)*(A+J-3)*(A+J-2)^2*(2*A+J-1)/(8*(A+2)^2*(2*A+2*J-5)^2*(2*A+2*J-3))

def shell22 (A J:ℚ):ℚ:=J*(2*A-1)*(2*A+1)*(2*A+J)*(J-3)*(J-2)*(J-1)*(A+J-2)*(2*A+J-1)*(2*A+2*J-1)/(16*A*(A+1)*(2*J-3)*(2*J-1)*(A+J-1)*(2*A+2*J-5)*(4*A+2*J-1))

def wave1 (A J:ℚ):ℚ:=-J*(A+J)^2*(2*A+J)*(J-1)*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)*(2*A^3+4*A^2*J+2*A*J^2-4*A+1)/(8*A*(2*J-1)*(2*A+2*J-3)*(2*A+2*J-1)*(2*A+2*J+1)*(2*A+2*J+3)*(4*A+2*J-1)*(4*A+2*J+1))

def wave2 (A J:ℚ):ℚ:=J*(2*A+J)*(J-3)*(J-2)*(J-1)*(2*A+J-1)*(2*A^3+4*A^2*J-4*A^2+2*A*J^2-4*A*J-2*A+1)/(2*A*(2*J-3)*(2*J-1)*(2*A+2*J-5)*(2*A+2*J+1)*(4*A+2*J-1))

end
end AdS4CFT3.MellinOddKKThirdRadialIntermediateShellForms
