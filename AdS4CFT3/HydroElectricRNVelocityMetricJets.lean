import AdS4CFT3.HydroElectricRNFluidGravityCurvature
/-!
# Curvature variation with off-diagonal coordinate derivatives at a rest point

A promoted velocity vanishes at the origin of the local fluid frame but its
spatial derivatives do not. The metric at that origin is diagonal for every
perturbation amplitude. Its connection and its differentiated connection
must nevertheless include *off-diagonal* first and second coordinate jets.
Here the spatial metric is not assumed diagonal off the origin. We differentiate
the full finite connection/Ricci contractions with respect to the amplitude.
-/
noncomputable section
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Ricci.Off
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

/-- First and second coordinate jets of a metric perturbation zero at the basepoint. -/
structure H where
  d : I→I→I→ℝ
  dd : I→I→I→I→ℝ

def lowerH (h:H) (i j k:I) := h.d j i k + h.d k i j - h.d i j k
def diffLowerH (h:H) (a i j k:I) := h.dd a j i k + h.dd a k i j - h.dd a i j k

/-- The coordinate derivative of the mixed inverse entry at zero amplitude. -/
def baseInvSlope (g:I→J) (a i m:I) := if i=m then di g a i else 0
def pertInvSlope (g:I→J) (h:H) (a i m:I) := -(inv g i*inv g m)*h.d a i m

/-- This is the matrix identity ∂G⁻¹=−G⁻¹(∂G)G⁻¹ at the rest point.
The full finite-amplitude metric value is the diagonal background there. -/
theorem metric_inverse_slope (g:I→J) (h:H) (e:ℝ) (a i m:I) :
    baseInvSlope g a i m+e*pertInvSlope g h a i m =
      -(inv g i*inv g m)*((if i=m then (g i).d a else 0)+e*h.d a i m) := by
  by_cases eq:i=m
  · subst m;simp [baseInvSlope,pertInvSlope,di,inv];ring
  · simp [eq,baseInvSlope,pertInvSlope];ring

def lower (g:I→J) (h:H) (e:ℝ) (i j k:I) := lo g i j k+e*lowerH h i j k
def connection (g:I→J) (h:H) (e:ℝ) (i j k:I) := inv g i*lower g h e i j k/2

def dConnection (g:I→J) (h:H) (e:ℝ) (a i j k:I) :=
  ((∑m,(baseInvSlope g a i m+e*pertInvSlope g h a i m)*lower g h e m j k)
    +inv g i*(dlo g a i j k+e*diffLowerH h a i j k))/2

def ricci (g:I→J) (h:H) (e:ℝ) (j k:I) :=
  (∑i,(dConnection g h e i i j k-dConnection g h e k i j i))+
    ∑i,∑m,(connection g h e i i m*connection g h e m j k-
      connection g h e i k m*connection g h e m j i)

def linearΓ (g:I→J) (h:H) (i j k:I) := inv g i*lowerH h i j k/2
def linearDΓ (g:I→J) (h:H) (a i j k:I) :=
  ((∑m,(pertInvSlope g h a i m*lo g m j k+baseInvSlope g a i m*lowerH h m j k))
     +inv g i*diffLowerH h a i j k)/2

def linearRicci (g:I→J) (h:H) (j k:I) :=
  (∑i,(linearDΓ g h i i j k-linearDΓ g h k i j i))+
  ∑i,∑m,((linearΓ g h i i m*Γ g m j k+Γ g i i m*linearΓ g h m j k)-
    (linearΓ g h i k m*Γ g m j i+Γ g i k m*linearΓ g h m j i))

@[simp] theorem connection_zero (g:I→J) (h:H) (i j k:I) :
    connection g h 0 i j k=Γ g i j k := by simp [connection,lower,Γ]

theorem dconnection_zero (g:I→J) (h:H) (a i j k:I) :
    dConnection g h 0 a i j k=DΓ g a i j k := by
  simp [dConnection,lower,baseInvSlope,DΓ,ite_mul]

theorem ricci_zero (g:I→J) (h:H) (j k:I) : ricci g h 0 j k=Ric g j k := by
  simp only [ricci,Ric,dconnection_zero,connection_zero]

theorem connection_derivative (g:I→J) (h:H) (i j k:I) :
    HasDerivAt (fun e=>connection g h e i j k) (linearΓ g h i j k) 0 :=
  ((lin (lo g i j k) (lowerH h i j k)).const_mul (inv g i)).div_const 2

theorem dconnection_derivative (g:I→J) (h:H) (a i j k:I) :
    HasDerivAt (fun e=>dConnection g h e a i j k) (linearDΓ g h a i j k) 0 := by
  unfold dConnection linearDΓ
  apply HasDerivAt.div_const;apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum;intro m _
    simpa only [lower,zero_mul,add_zero] using
      ((lin (baseInvSlope g a i m) (pertInvSlope g h a i m)).fun_mul (lin (lo g m j k) (lowerH h m j k)))
  · exact (lin (dlo g a i j k) (diffLowerH h a i j k)).const_mul (inv g i)

theorem actual_offdiagonal (g:I→J) (h:H) (j k:I) :
    HasDerivAt (fun e=>ricci g h e j k) (linearRicci g h j k) 0 := by
  unfold ricci linearRicci
  apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum;intro i _
    exact (dconnection_derivative g h i i j k).fun_sub (dconnection_derivative g h k i j i)
  · apply HasDerivAt.fun_sum;intro i _;apply HasDerivAt.fun_sum;intro m _
    simpa only [connection_zero] using
      (((connection_derivative g h i i m).fun_mul (connection_derivative g h m j k)).fun_sub
        ((connection_derivative g h i k m).fun_mul (connection_derivative g h m j i)))

end AdS4CFT3.Planar.Hydro.FluidGravity.Ricci.Off
