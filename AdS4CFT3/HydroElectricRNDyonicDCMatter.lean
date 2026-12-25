import AdS4CFT3.HydroElectricRNDyonicDCGeometry
import AdS4CFT3.HydroElectricRNDyonicTransportWard
/-!
# Actual dyonic Maxwell contractions in the driven Schwarzschild frame

H and L are the covariant metric vectors δg_ti and δg_ri at t=0;
X is the radial photon slope. The spatial reparametrization that
flattens the metric also changes BOTH vector components of F. Dropping
the induced magnetic terms spoils the force law and the Komar flow.
-/
noncomputable section
set_option maxHeartbeats 620000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCMatter
open DCGeometry Stationary Ricci AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def pair (a b i j:I):ℝ:=if i=a ∧ j=b then 1 else if i=b ∧ j=a then -1 else 0
def form (r n b e:ℝ) (R T:ℂ) (i j:I):ℝ:=
  n/r^2*pair 0 1 i j+b*pair 2 3 i j+
    e*(R.re*pair 0 2 i j+R.im*pair 0 3 i j+T.re*pair 1 2 i j+T.im*pair 1 3 i j)
def radialFlat (r b:ℝ) (L X:ℂ):ℂ:=X+(b/r^2:ℝ)*rot L
def temporalFlat (r b A:ℝ) (H E Z:ℂ):ℂ:= -E+(A:ℂ)*Z+(b/r^2:ℝ)*rot H
def flux (r U n b:ℝ) (H L X:ℂ):ℂ:= -(U:ℂ)*X-(n/r^2:ℝ)*H-(U*b/r^2:ℝ)*rot L

def mixed (r U n b e:ℝ) (R T:ℂ) (a i:I):ℝ:=
  let g:=Base.metric r U 0 0; inv g a*(∑j:I,form r n b e R T a j*form r n b e R T i j*inv g j)/2

theorem actual_form_projection {r U:ℝ} (rp:0<r) (up:0<U) (n b e:ℝ) (R T:ℂ) (i:I) (hi:i=2 ∨ i=3):
    2*U*r^2*mixed r U n b e R T 1 i=e*xy (-(n:ℂ)*U*R-(b:ℂ)*rot T) i ∧
    2*r^2*mixed r U n b e R T 0 i=e*xy ((n:ℂ)*T+(U:ℂ)*b*rot R) i:=by
  rcases hi with rfl|rfl <;>constructor <;>
    norm_num [mixed,form,pair,rot,xy,Base.metric,radial,inv,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im] <;>
    field_simp [rp.ne',up.ne'] <;>ring

theorem force_invariants {r U:ℝ} (rp:0<r) (up:0<U) (n b A:ℝ) (H L X E Z:ℂ):
    let J:=flux r U n b H L X
    let R:=radialFlat r b L X;let T:=temporalFlat r b A H E Z;
    -(n:ℂ)*U*R-(b:ℂ)*rot T=(n:ℂ)*J+(b:ℂ)*rot (E-(A:ℂ)*Z)+((n^2+b^2)/r^2:ℝ)*H ∧
    (n:ℂ)*T+(U:ℂ)*b*rot R= -((n:ℂ)*(E-(A:ℂ)*Z)+(b:ℂ)*rot J):=by
  dsimp only;unfold flux radialFlat temporalFlat rot;push_cast
  constructor
  · linear_combination (norm:=ring) (-(b:ℂ)^2/(r:ℂ)^2*H)*Complex.I_sq
  · ring

theorem physical_flux_source {r U:ℝ} (rp:0<r) (up:0<U) (n b A:ℝ) (H L X E Z:ℂ) (i:I) (hi:i=2 ∨ i=3):
    let J:=flux r U n b H L X;let R:=radialFlat r b L X;let T:=temporalFlat r b A H E Z
    HasDerivAt (fun e=>2*U*r^2*mixed r U n b e R T 1 i)
      (xy ((n:ℂ)*J+(b:ℂ)*rot (E-(A:ℂ)*Z)+((n^2+b^2)/r^2:ℝ)*H) i) 0 ∧
    HasDerivAt (fun e=>2*r^2*mixed r U n b e R T 0 i)
      (xy (-((n:ℂ)*(E-(A:ℂ)*Z)+(b:ℂ)*rot J)) i) 0:=by
  let R:=radialFlat r b L X;let T:=temporalFlat r b A H E Z
  obtain ⟨C,D⟩:=force_invariants rp up n b A H L X E Z
  have t (e:ℝ):=actual_form_projection rp up n b e R T i hi
  dsimp only;rw [funext (fun e=>(t e).1),funext (fun e=>(t e).2),C,D]
  constructor <;>simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const _

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCMatter
