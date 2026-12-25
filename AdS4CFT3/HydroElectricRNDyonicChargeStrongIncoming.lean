import AdS4CFT3.HydroElectricRNDyonicChargePhysicalFamily
import AdS4CFT3.HydroElectricRNDyonicChargeSheetReconstruction
import AdS4CFT3.HydroElectricRNDyonicChargeSeedIdentities
import AdS4CFT3.HydroElectricRNDyonicForcedRadialInverse
/-!
# The variable-charge Fredholm pair solves the radial ODE

The wave is constructed at every physical reciprocal radius, relative
to the explicitly nonvanishing seed at a₀. Both roots obey the
strong, hot RN axial equation at the *varied* lapse and charge; there
is no perturbative truncation in charge. Smoothness of this fixed
future-horizon class is distinct from a statement about arbitrary
ultraviolet source determinants.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation ChargeKernel

def W (p:Parameters) (t:ℂ):X:=sheetField RN.actual data p t
def F (p:Parameters) (t:ℂ):X:=
  (driveX p+t • splitX p)*(1-primitive (W p t))+driftX p*W p t
def R (p:Parameters) (t:ℂ):ℝ→ℂ:=RN.Forced.relative (W p t)
def P (p:Parameters) (t:ℂ):ℝ→ℂ:=AdS4CFT3.Planar.DC.lift (W p t)
def Y (p:Parameters) (t:ℂ) (u:ℝ):ℂ:=(SeedMoment.seed u:ℂ)*R p t u
def N (p:Parameters) (t:ℂ) (u:ℝ):ℂ:=
  (SeedMoment.ratio u:ℂ)*Y p t u+(SeedMoment.seed u:ℂ)*P p t u

lemma wave_normalized (p:Parameters) (t:ℂ):Y p t 1=1:=by
  have E:SeedMoment.seed 1=1:=SeedMoment.actual.normalized
  simp [Y,R,RN.Forced.relative,E]

lemma wave_deriv (p:Parameters) (t:ℂ) {u:ℝ} (h:u∈Icc (0:ℝ) 1):
    HasDerivAt (Y p t) (N p t u) u:=by
  apply (((SeedMoment.actual_seed h).ofReal_comp).fun_mul (RN.Forced.primitiveD (W p t) u)).congr_deriv
  unfold N Y P R;push_cast;ring

lemma forcing_value:∀ᶠp in 𝓝 (0:Parameters),∀t:ℂ,∀u∈Icc (0:ℝ) 1,
    AdS4CFT3.Planar.DC.lift (F p t) u=
      (drive p u (SeedMoment.ratio u)+t*mixing p u)*R p t u+drift p u*P p t u:=by
  filter_upwards [coefficients] with p C;intro t u hu
  let v:=RN.Hrange u hu
  obtain ⟨d,a,b⟩:=C v
  rw [RN.liftEq _ hu];change (driveX p v+t*splitX p v)*(1-primitive (W p t) v)+
    driftX p v*W p t v=_
  rw [d,a,b,←RN.Forced.primitive_value];unfold P
  rw [RN.liftEq _ hu];rfl

theorem strong:∀ᶠp in 𝓝 (0:Parameters),∀t:ℂ,t^2=p.2.1→∀u∈Ioo (0:ℝ) 1,
    ∃Z:ℂ,HasDerivAt (Y p t) (N p t u) u ∧HasDerivAt (N p t) Z u ∧
      lapse (charge p) u*Z+(ds (charge p) u-2*freq p)*N p t u-pot p t u*Y p t u=0:=by
  filter_upwards [single_equation RN.actual data,actual_ratio,forcing_value] with p sheet mu force
  intro t tt u hu
  have hc:u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
  have w:W p t= -RN.actual.H (F p t):=sheet t tt
  have same:P p t=RN.Forced.slope (F p t):=congrArg AdS4CFT3.Planar.DC.lift w
  obtain ⟨acc,dP,E⟩:=RN.Forced.differential_inverse hu (F p t);rw [←same] at dP E
  rw [force t u hc] at E
  let v:=RN.Hrange u hc
  have seed:=log_seed hc
  have old:g a0 (u:ℂ)≠0:=by
    change g a0 (v:ℂ)≠0
    rw [old_g];exact Complex.ofReal_ne_zero.mpr (SeedMoment.positive hc).1.ne'
  have physical:=(common_kernel (t:=t) (R:=R p t u) (P:=P p t u) (Pp:=acc) (mu v).1 old seed).mpr
    (by rw [center_lapse,center_ds,initial_chi];push_cast at E;exact E)
  dsimp only [v,RN.Hrange] at physical
  have dY:=wave_deriv p t hc
  have dN:=((SeedMoment.ratioD hc).ofReal_comp.fun_mul dY).fun_add ((SeedMoment.actual_seed hc).ofReal_comp.fun_mul dP)
  refine ⟨_,dY,dN,?_⟩
  unfold N Y;push_cast
  linear_combination (norm:=ring) (SeedMoment.seed u:ℂ)*physical

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
