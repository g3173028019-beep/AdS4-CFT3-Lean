import AdS4CFT3.HydroElectricRNDyonicSpinTwoCurvature
import AdS4CFT3.HydroElectricRNDyonicSpinTwoIngoing
/-!
# Charge-angle isospectrality of the homogeneous spin-two boundary problem

Electric and magnetic RN branes with the same h and n²+B² have identical
homogeneous shear operators, ingoing endpoint class, cutoff canonical
momentum and UV source. Consequently their *sets* of allowed Dirichlet
source-response pairs and normal modes are exactly equal. This does not
postulate existence or uniqueness: either property transfers from the
electric representative when it has been separately established. It is
not a statement about electrically charged vector fluctuations.
-/
noncomputable section
set_option maxHeartbeats 285000
open Filter Set Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
open Flow CompactDC.SpinTwo

def shell (h n b:ℝ) (z:ℂ) (K:ℝ→ℂ):Prop:=
  ∀r:ℝ,h<r→DifferentiableAt ℝ K r ∧ DifferentiableAt ℝ (deriv K) r ∧
    ef r (black h n b r) (U1 h n b r) z (K r) (deriv K r) (deriv (deriv K) r)=0
def ingoing (h:ℝ) (K:ℝ→ℂ):Prop:=
  ContinuousWithinAt K (Ici h) h ∧
    ∃D:ℂ,HasDerivWithinAt K D (Ici h) h ∧ Tendsto (deriv K) (𝓝[>] h) (𝓝 D)
def flux (h n b:ℝ) (z:ℂ) (K:ℝ→ℂ) (r:ℝ):ℂ:=
  (r:ℂ)^2*((black h n b r:ℂ)*deriv K r-z*K r)
def trace (h n b:ℝ) (z source:ℂ) (counter:ℝ→ℂ) (res:ℂ):Prop:=
  ∃K:ℝ→ℂ,ingoing h K ∧ shell h n b z K ∧ Tendsto K atTop (𝓝 source) ∧
    Tendsto (fun r=>flux h n b z K r-counter r) atTop (𝓝 res)
def normal (h n b:ℝ) (z:ℂ):Prop:=
  ∃K:ℝ→ℂ,ingoing h K ∧ shell h n b z K ∧ Tendsto K atTop (𝓝 0) ∧
    ∃r:ℝ,h<r ∧ K r≠0

theorem geometry_angle {n b m c:ℝ} (norm:n^2+b^2=m^2+c^2) (h r:ℝ):
    mass h n b=mass h m c ∧ black h n b r=black h m c r ∧
      U1 h n b r=U1 h m c r ∧ temperature h n b=temperature h m c:=by
  simp only [mass,black,U1,temperature,norm,true_and,and_self]

theorem same_shell {n b m c:ℝ} (H:n^2+b^2=m^2+c^2) (h:ℝ) (z:ℂ) (K:ℝ→ℂ):
    shell h n b z K ↔ shell h m c z K:=by
  unfold shell;constructor <;>intro s r hr
  · obtain ⟨_,f,p,_⟩:=geometry_angle H h r;simpa only [←f,←p] using s r hr
  · obtain ⟨_,f,p,_⟩:=geometry_angle H h r;simpa only [f,p] using s r hr

theorem same_flux {n b m c:ℝ} (H:n^2+b^2=m^2+c^2) (h:ℝ) (z:ℂ) (K:ℝ→ℂ):
    flux h n b z K=flux h m c z K:=by
  funext r;unfold flux;rw [(geometry_angle H h r).2.1]

theorem same_observations {n b m c:ℝ} (H:n^2+b^2=m^2+c^2) (h:ℝ) (z s q:ℂ) (counter:ℝ→ℂ):
    trace h n b z s counter q ↔ trace h m c z s counter q:=by
  constructor <;>rintro ⟨K,I,D,S,Q⟩
  · exact ⟨K,I,(same_shell H h z K).mp D,S,same_flux H h z K ▸ Q⟩
  · exact ⟨K,I,(same_shell H h z K).mpr D,S,same_flux H.symm h z K ▸ Q⟩

theorem equal_normal_spectrum {n b m c:ℝ} (H:n^2+b^2=m^2+c^2) (h:ℝ):
    {z:ℂ|normal h n b z}={z:ℂ|normal h m c z}:=by
  ext z;constructor <;>rintro ⟨K,I,D,S,N⟩
  · exact ⟨K,I,(same_shell H h z K).mp D,S,N⟩
  · exact ⟨K,I,(same_shell H h z K).mpr D,S,N⟩

theorem response_unique_transfer (h n b:ℝ) (z s:ℂ) (counter:ℝ→ℂ):
    (∃!q:ℂ,trace h (normCharge n b) 0 z s counter q) ↔ (∃!q:ℂ,trace h n b z s counter q):=by
  have N:(normCharge n b)^2+(0:ℝ)^2=n^2+b^2:=by simp [normCharge,Real.sq_sqrt (add_nonneg (sq_nonneg n) (sq_nonneg b))]
  constructor <;>rintro ⟨q,Q,U⟩
  · exact ⟨q,(same_observations N h z s q counter).mp Q,
      fun w H=>U w ((same_observations N h z s w counter).mpr H)⟩
  · exact ⟨q,(same_observations N h z s q counter).mpr Q,
      fun w H=>U w ((same_observations N h z s w counter).mp H)⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
