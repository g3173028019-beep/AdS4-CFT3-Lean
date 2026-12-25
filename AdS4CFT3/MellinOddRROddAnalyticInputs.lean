import AdS4CFT3.MellinOddKKCenteredBetaMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!
# Precise historical analytic inputs for the independently extracted odd loop

The archived MellinOddGravityGauss.wall and .gauss theorems
are the elementary Wallis boundary and terminating-denominator
Gauss tower stated below in the common rising-factorial
coordinates. The archived MellinOddGravityBarnes.measure
is specialized to this first odd pole's actual positive
Gamma contour. None is an assumption of a loop OPE spectrum.
They are explicit premises because their historical modules
are not part of the currently restored minimal OLean closure.
-/
namespace AdS4CFT3.MellinOddRROddAnalyticInputs
open Real Filter MeasureTheory
open scoped Topology
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def WallisInput : Prop :=
  Tendsto (fun k:ℕ=>(k:ℝ)*(poch (1/2) k:ℝ)^2/
    ((k.factorial:ℝ)^2)) atTop (𝓝 (1/π))

def GaussInput : Prop :=
  ∀t:ℕ, HasSum (fun k:ℕ=>(poch (1/2) k:ℝ)^2/
    ((k.factorial:ℝ)*((k+t+1).factorial:ℝ)))
    (Gamma ((t:ℝ)+1)/Gamma ((t:ℝ)+3/2)^2)

def barnesKernel (n k:ℕ) (y:ℝ):ℂ:=
  Complex.Gamma ((7/4:ℂ)+y*Complex.I)*
  Complex.Gamma ((7/4:ℂ)+n+y*Complex.I)*
  Complex.Gamma ((7/4:ℂ)-y*Complex.I)^2/
    ((k:ℂ)+4-((7/4:ℂ)+y*Complex.I))

def BarnesInput : Prop :=
  ∀n k:ℕ,
    Summable (fun j:ℕ=>Gamma (7/2+(j:ℝ))^2*Gamma (7/2+(n:ℝ))^2/
      (Gamma (7+(n:ℝ)+j) * (poch ((k:ℚ)+4) (j+1):ℝ))) ∧
    (1/(2*π:ℂ))*(∫y:ℝ,barnesKernel n k y)=
      ((∑'j:ℕ,Gamma (7/2+(j:ℝ))^2*Gamma (7/2+(n:ℝ))^2/
        (Gamma (7+(n:ℝ)+j)*(poch ((k:ℚ)+4) (j+1):ℝ)):ℝ):ℂ)

end
end AdS4CFT3.MellinOddRROddAnalyticInputs
