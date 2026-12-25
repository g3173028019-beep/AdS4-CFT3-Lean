import AdS4CFT3.HydroElectricRNDyonicChargeMeasuredMoments
import AdS4CFT3.HydroElectricRNDyonicChargeStrongIncoming
import AdS4CFT3.HydroElectricRNDyonicChargeDarboux
/-!
# Actual UV value and Robin source of both physical polar waves

At every point in the near-charge spectral neighborhood, and for each
root separately, apply the full-charge Einstein–Maxwell intertwiner
to the normalized infalling solution. Its two measured UV data equal
the holomorphic folded expressions, including along the rank-drop section.
-/
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Interval Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open AdS4CFT3.Planar ChargeVariation

lemma point_value (p:Parameters) (t:ℂ) {u:ℝ} (h:u∈Icc (0:ℝ) 1):
    Y p t u=form p t (RN.Hrange u h) ∧N p t u=formP p t (RN.Hrange u h):=by
  let v:=RN.Hrange u h
  have a:Y p t u=form p t v:=by
    rw [(compact_form p t).1]
    change (SeedMoment.seed u:ℂ)*R p t u=(SeedMoment.seed u:ℂ)*(1-primitive (W p t) v)
    exact congrArg (fun w:ℂ=>(SeedMoment.seed u:ℂ)*w) (RN.Forced.primitive_value (W p t) v)
  refine ⟨a,?_⟩;rw [(compact_form p t).2];unfold N;rw [a];unfold P
  rw [RN.liftEq _ h];rfl

theorem measured (p:Parameters) (t:ℂ):
    Y p t 0=(moments p).ve+t*(moments p).vo ∧N p t 0=(moments p).pe+t*(moments p).po ∧
      (∫v in (0:ℝ)..1,Y p t v)=(moments p).ie+t*(moments p).io:=by
  obtain ⟨a,b⟩:=point_value p t (u:=0) (by norm_num)
  have integral:(∫v in (0:ℝ)..1,Y p t v)=primitive (form p t) RN.Lab.u0:=by
    rw [integral_substitution];apply intervalIntegral.integral_congr
    intro v hv;have hc:v∈Icc (0:ℝ) 1:=by simpa only [RN.Lab.u0,uIcc_of_le zero_le_one] using hv
    rw [RN.liftEq _ hc];exact (point_value p t hc).1
  unfold form at integral;rw [map_add,map_smul] at integral
  exact ⟨a,b,integral⟩

lemma regular_gap:∀ᶠp in 𝓝 (0:Parameters),charge p≠0 ∧Fold.c p^2-p.2.1≠0:=by
  have c0:Fold.c 0=(12/5:ℂ):=by norm_num [Fold.c,ChargeVariation.center,charge,a0]
  have eta:ContinuousAt (fun p:Parameters=>p.2.1) 0:=continuousAt_fst.comp continuousAt_snd
  have cc:ContinuousAt (fun p:Parameters=>Fold.c p^2-p.2.1) 0:=(centerA.continuousAt.pow 2).sub eta
  exact (chargeA.continuousAt.eventually_ne (by norm_num [charge,a0])).and
    (cc.eventually_ne (by change Fold.c 0^2-0≠0;rw [c0];norm_num))

def polarValue (p:Parameters) (t:ℂ):ℂ:=
  let c:=Fold.c p+t
  Darboux.raw (charge p) (mom p) c (mom p^2/(2*c)) (freq p) 0 (Y p t 0) (N p t 0)
def polarSource (p:Parameters) (t:ℂ):ℂ:=
  let c:=Fold.c p+t
  DarbouxPhysical.slope (mom p) c (mom p^2/(2*c)) (freq p) 0 (Y p t 0) (N p t 0)-
    freq p*polarValue p t

set_option maxHeartbeats 350000 in
theorem physical_rows:∀ᶠp in 𝓝 (0:Parameters),∀t:ℂ,t^2=p.2.1→
    polarValue p t=Fold.A p (moments p)+t*Fold.B p (moments p) ∧
    polarSource p t=Fold.D p (moments p)+t*Fold.F p (moments p):=by
  filter_upwards [strong,regular_gap] with p phys ok;intro t tt
  have nz:Fold.c p+t≠0:=by
    intro h;apply ok.2;rw [←tt];linear_combination (Fold.c p-t)*h
  have alg:2*(Fold.c p+t)*(mom p^2/(2*(Fold.c p+t)))=mom p^2:=by field_simp [nz]
  have ccY:ContinuousOn (Y p t) (Icc 0 1):=fun u h=>(wave_deriv p t h).continuousAt.continuousWithinAt
  have ccN:ContinuousOn (N p t) (Icc 0 1):=by
    have A:ContinuousOn (fun u:ℝ=>(SeedMoment.ratio u:ℂ)) (Icc 0 1):=
      fun u h=>(SeedMoment.ratioD h).ofReal_comp.continuousAt.continuousWithinAt
    have B:ContinuousOn (fun u:ℝ=>(SeedMoment.seed u:ℂ)) (Icc 0 1):=
      fun u h=>(SeedMoment.actual_seed h).ofReal_comp.continuousAt.continuousWithinAt
    exact (A.mul ccY).add (B.mul (DC.liftC _).continuousOn)
  have EQ:=phys t tt
  obtain ⟨v,j⟩:=Darboux.endpoint (a:=charge p) (K:=mom p) (c:=Fold.c p+t)
    (b:=mom p^2/(2*(Fold.c p+t))) (s:=freq p) (Y:=Y p t) (P:=N p t)
    (coordinates ok.1 tt) alg ccY ccN (wave_normalized p t) EQ
  obtain ⟨y,n,i⟩:=measured p t
  obtain ⟨a,b⟩:=Fold.rows tt ok.2 (moments p)
  have eqv:polarValue p t=Fold.A p (moments p)+t*Fold.B p (moments p):=by
    unfold polarValue
    exact v.trans ((by rw [y,i]: _ = -2*freq p*(mom p+(Fold.c p+t))+
      (freq p-mom p^2/(2*(Fold.c p+t)))*(mom p*((moments p).ve+t*(moments p).vo)+
       2*(Fold.c p+t)*((moments p).ie+t*(moments p).io))).trans a.symm)
  refine ⟨eqv,?_⟩
  unfold polarSource;dsimp only;rw [j,y,n,eqv,b]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
