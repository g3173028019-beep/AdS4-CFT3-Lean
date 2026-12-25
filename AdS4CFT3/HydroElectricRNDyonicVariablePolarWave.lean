import AdS4CFT3.HydroElectricRNDyonicChargeMeasuredRobin
import AdS4CFT3.HydroElectricRNDyonicPolarIntertwiner
/-!
# The moving-charge boundary pair extends to genuine polar bulk waves

At each total charge both UV rows come from full regular-time even
Einstein–Maxwell master solutions. The frequency-dependent intertwiner
need not be inverted; its cleared equation is valid through an
apparent radial zero K+c u and at the algebraically special frequency.
Reconstruction precisely identifies the factors at which rank may fall.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation.Darboux
open DarbouxPhysical

def polarEq (a K c b s u Z W A:ℂ):ℂ:=
  shift K c u*(lapse a u*A+(ds a u-2*s)*W)-2*c*lapse a u*W+2*c*(s-b)*Z

theorem reconstruction (a K c b s u Y P:ℂ):
    lapse a u*DarbouxPhysical.slope K c b s u Y P-(s-b)*raw a K c b s u Y P=
      (s^2-b^2)*shift K c u*Y:=by
  unfold DarbouxPhysical.slope raw;ring

theorem equation {a K c b s u Y P D:ℂ} (root:c^2=3*(1+a)*c+4*a*K)
    (pair:2*c*b=K^2) (ode:lapse a u*D+(ds a u-2*s)*P-V a K c u*Y=0):
    polarEq a K c b s u (raw a K c b s u Y P) (DarbouxPhysical.slope K c b s u Y P)
      ((s-b)*shift K c u*D)=0:=by
  have driven:lapse a u*((s-b)*shift K c u*D)+(ds a u-2*s)*DarbouxPhysical.slope K c b s u Y P=
      2*c*(s^2-b^2)*Y:=by
    unfold DarbouxPhysical.slope shift V ds at *
    linear_combination (norm:=ring) (s-b)*(K+c*u)*ode-(s-b)*u^2*Y*root-(s-b)*Y*pair
  unfold polarEq;rw [driven]
  linear_combination (norm:=ring) -2*c*(reconstruction a K c b s u Y P)

theorem strong_polar {a K c b s:ℂ} {Y P:ℝ→ℂ} {u:ℝ} {d:ℂ}
    (root:c^2=3*(1+a)*c+4*a*K) (pair:2*c*b=K^2)
    (y:HasDerivAt Y (P u) u) (p:HasDerivAt P d u) (ode:lapse a u*d+(ds a u-2*s)*P u-V a K c u*Y u=0):
    let Z:=fun v:ℝ=>raw a K c b s v (Y v) (P v)
    let W:=fun v:ℝ=>DarbouxPhysical.slope K c b s v (Y v) (P v)
    ∃A:ℂ,HasDerivAt Z (W u) u ∧HasDerivAt W A u ∧polarEq a K c b s u (Z u) (W u) A=0:=
  ⟨_,polar_derivative root pair y p ode,DarbouxPhysical.slope_derivative y p,equation root pair ode⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation.Darboux

namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation

def root (p:Parameters) (t:ℂ):ℂ:=Fold.c p+t
def special (p:Parameters) (t:ℂ):ℂ:=mom p^2/(2*root p t)
def evenWave (p:Parameters) (t:ℂ) (u:ℝ):ℂ:=
  Darboux.raw (charge p) (mom p) (root p t) (special p t) (freq p) u (Y p t u) (N p t u)
def evenWavePrime (p:Parameters) (t:ℂ) (u:ℝ):ℂ:=
  DarbouxPhysical.slope (mom p) (root p t) (special p t) (freq p) u (Y p t u) (N p t u)

theorem physical_polar:∀ᶠp in 𝓝 (0:Parameters),∀t:ℂ,t^2=p.2.1→∀u∈Ioo (0:ℝ) 1,
    ∃D:ℂ,HasDerivAt (evenWave p t) (evenWavePrime p t u) u ∧HasDerivAt (evenWavePrime p t) D u ∧
      Darboux.polarEq (charge p) (mom p) (root p t) (special p t) (freq p) u (evenWave p t u) (evenWavePrime p t u) D=0:=by
  filter_upwards [strong,regular_gap] with p S G;intro t tt u hu
  obtain ⟨d,y,n,ode⟩:=S t tt u hu
  have c:root p t≠0:=by
    intro k;apply G.2;rw [←tt];change Fold.c p+t=0 at k;linear_combination (Fold.c p-t)*k
  have b:2*root p t*special p t=mom p^2:=by unfold special;field_simp [c]
  exact Darboux.strong_polar (a:=charge p) (K:=mom p) (c:=root p t) (b:=special p t)
    (s:=freq p) (coordinates G.1 tt) b y n ode

theorem actual_uv_fields:∀ᶠp in 𝓝 (0:Parameters),∀t:ℂ,t^2=p.2.1→
    evenWave p t 0=Fold.A p (moments p)+t*Fold.B p (moments p) ∧
    evenWavePrime p t 0-freq p*evenWave p t 0=Fold.D p (moments p)+t*Fold.F p (moments p):=physical_rows

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
