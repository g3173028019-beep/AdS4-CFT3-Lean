import AdS4CFT3.HydroElectricRNDyonicChargeAnalyticLapse
import AdS4CFT3.HydroElectricRNDyonicCompactMasterODE
/-!
# The physical reference seed in the variable charge coordinates

These identities keep the historical real seed, the new complex lapse
and the centered EJL discriminant in a single convention. Division by
the seed is justified at both endpoints; no divide by f₀ is used here.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation

lemma initial_charge:charge 0=a0:=by change a0+0=a0;ring
lemma initial_center:ChargeVariation.center a0=(SeedMoment.χ:ℂ):=by
  norm_num [ChargeVariation.center,a0,SeedMoment.χ]
lemma initial_chi:chi a0=(SeedMoment.χ:ℂ):=by
  norm_num [chi,a0,SeedMoment.χ]
lemma initial_momentum:mom 0= -(SeedMoment.χ:ℂ):=by
  unfold mom;rw [initial_charge,initial_center]
  change ((0:ℂ)-(SeedMoment.χ:ℂ)^2)/(4*a0)=_
  norm_num [SeedMoment.χ,a0]

lemma center_lapse (u:ℝ):lapse a0 (u:ℂ)=(SeedMoment.f u:ℂ):=by
  unfold lapse g a0 SeedMoment.f SeedMoment.g;push_cast;ring
lemma center_ds (u:ℝ):ds a0 (u:ℂ)=(SeedMoment.fp u:ℂ):=by
  unfold ds a0 SeedMoment.fp SeedMoment.gp SeedMoment.g;push_cast;ring
lemma center_potential (u:ℝ):pot 0 0 (u:ℂ)=(SeedMoment.potential u:ℂ):=by
  unfold pot;rw [initial_charge,initial_momentum,initial_center]
  unfold a0 SeedMoment.potential SeedMoment.alpha;push_cast;ring

theorem log_seed {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    lapse a0 (u:ℂ)*((SeedMoment.ratioPrime u:ℂ)+(SeedMoment.ratio u:ℂ)^2)+
    (ds a0 u-chi a0)*(SeedMoment.ratio u:ℂ)-pot 0 0 u=0:=by
  rw [center_lapse,center_ds,initial_chi,center_potential]
  have H:= (SeedMoment.solves_central hu).2.2
  have F: SeedMoment.f u*(SeedMoment.ratioPrime u+SeedMoment.ratio u^2)+
      (SeedMoment.fp u-SeedMoment.χ)*SeedMoment.ratio u-SeedMoment.potential u=0:=by
    apply (mul_eq_zero.mp (show (SeedMoment.f u*(SeedMoment.ratioPrime u+SeedMoment.ratio u^2)+
        (SeedMoment.fp u-SeedMoment.χ)*SeedMoment.ratio u-SeedMoment.potential u)*SeedMoment.seed u=0 by
        unfold SeedMoment.fp SeedMoment.potential;linear_combination (norm:=ring) H)).resolve_right (Real.exp_ne_zero _)
  exact_mod_cast F

/-- At a displaced charge the physical chaos section is not the
discriminant locus. Its active root nevertheless kills *both* polar
source and value irrespective of the spectator solution. -/
theorem active_algebra {v:ℂ} (q:a0+v≠0) (hot:chi (a0+v)≠0):
    let p:=chaos v;let t:=split (a0+v);let c:=ChargeVariation.center (charge p)+t
    t^2=p.2.1 ∧ mom p+c=0 ∧ freq p-mom p^2/(2*c)=0:=by
  obtain ⟨C,K,S,c,_⟩:=chaos_section v q
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · rw [K,C,c];ring
  · rw [S,K,C,c];field_simp [hot] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
