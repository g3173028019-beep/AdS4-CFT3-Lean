import AdS4CFT3.DiskQESAngularWeakFourierHeightMoments
import AdS4CFT3.DiskQESAngularInfiniteCubicGreenSlices

/-!
# Genuine physical cubic radial and angular source moments

The nonlinear source currents are projected by actual
circle integration onto the cosine and sine phases.
This is the common measured definition used by both the
strong continuous source jets and weak modal equations.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.DiskQES.Angular

def cubicSourceRadialCosMoment (h : ℝ→ℝ→ℝ) (n : ℕ) (α t : ℝ) :=
  weakPointwiseCosMoment (fun x=>physicalCubicRadialCurrent h x.1 x.2) n α t

def cubicSourceAngularSinMoment (h : ℝ→ℝ→ℝ) (n : ℕ) (α t : ℝ) :=
  weakPointwiseSinMoment (fun x=>physicalCubicAngularCurrent h x.1 x.2) n α t

end AdS4CFT3.DiskQES.Angular
