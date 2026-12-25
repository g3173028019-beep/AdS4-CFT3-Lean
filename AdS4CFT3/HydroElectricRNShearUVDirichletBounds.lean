import AdS4CFT3.HydroElectricRNShearUVCompetitors
/-!
# Two-sided bounds on the actual cutoff Dirichlet variational value

The upper trial stops before the horizon; the lower proof applies to
every piecewise-smooth competitor with finite action there. Fluxes
match at b and vanish at c, so the cutoff gluing never assumes unknown
matching data at the inner end of the near-boundary slab.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

theorem lower_for_competitor {a k δ E:ℝ} (an:0≤a) (hot:a<3) (kp:0<k)
    (dp:0<δ) (db:δ≤b) (mem:E∈candidates a k δ):
    -(2*flux k δ*vac k δ)-(∫x in δ..b,costate a k (flux k) (fluxD k) x)-dualCost a k≤E :=by
  obtain ⟨v,w,e,g,t,A,B,C,rfl⟩:=mem
  have bc:b≤c:=by norm_num [b,c]
  have lo:=calibration_on_chain kp (vacuumCalibration k an hot dp bc) A (le_refl _) (le_refl _)
  have hi:=calibration_on_chain kp (linearCalibration k (flux k b) an hot) B (le_refl _) (le_refl _)
  change 2*(flux k b*v-flux k δ*vac k δ)-(∫x in δ..b,costate a k (flux k) (fluxD k) x)≤e at lo
  change 2*(ramp (flux k b) c*w-ramp (flux k b) b*v)-dualCost a k≤g at hi
  rw [(ramp_ends _).1,(ramp_ends _).2] at hi
  have tail:=C.positive (fun x h=>(Tensor.black_positive hot ⟨(show 0<c by norm_num [c]).trans h.1|>.le,h.2⟩).le)
  linarith only [lo,hi,tail]

theorem cutoff_action_bracket {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b):
    -(2*flux k δ*vac k δ)-(∫x in δ..b,costate a k (flux k) (fluxD k) x)-dualCost a k≤value a k δ ∧
    value a k δ≤(∫x in δ..b,density a k (vac k) (vacD k) x)+trialCost a k :=by
  have trial:=vacuum_competitor (k:=k) an hot dp db
  exact ⟨le_csInf ⟨_,trial⟩ (fun _ E=>lower_for_competitor an hot kp dp db E),
    csInf_le ⟨0,positive_candidates hot dp db⟩ trial⟩

def pure (k z:ℝ):ℝ:=energy 1 k z (vac k z) (vacD k z)
def primalError (a k z:ℝ):ℝ:=linearTerm a k z+upperGap a k z
def dualError (a k z:ℝ):ℝ:=linearTerm a k z-lowerGap a k z

theorem pure_reg {k δ:ℝ} (dp:0<δ):ContinuousOn (pure k) (Icc δ b):=by
  have co:=native_continuity 0 k
  change ContinuousOn (fun x:ℝ=>(1*(vacD k x)^2+k^2*(vac k x)^2/1)/x^2) _
  exact (((continuousOn_const.mul (co.2.2.continuousOn.pow 2)).add
    ((continuousOn_const.mul (co.2.1.continuousOn.pow 2)).div_const 1))).div
    (continuousOn_id.pow 2) (fun _ h=>pow_ne_zero 2 (dp.trans_le h.1).ne')

theorem vacuum_primitive {k δ:ℝ} (dp:0<δ) (db:δ≤b):
    (∫x in δ..b,pure k x)=flux k b*vac k b-flux k δ*vac k δ:=by
  have P:ContinuousOn (flux k) (Icc δ b):=by
    have A:Continuous (fun z:ℝ=> -k^2*Real.exp (-k*z)):=by fun_prop
    exact A.continuousOn.div continuousOn_id (fun _ h=>(dp.trans_le h.1).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le db
    (P.mul (native_continuity 0 k).2.1.continuousOn)
    (fun _ h=>vacuum_action_boundary (dp.trans h.1)) ((pure_reg dp).intervalIntegrable_of_Icc db)

theorem cutoff_differences {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b):
    (∫x in δ..b,density a k (vac k) (vacD k) x)-(∫x in δ..b,pure k x)=(∫x in δ..b,primalError a k x) ∧
    (∫x in δ..b,pure k x)-(∫x in δ..b,costate a k (flux k) (fluxD k) x)=(∫x in δ..b,dualError a k x):=by
  have hb:b≤c:=by norm_num [b,c]
  have D:= (vacuumPiece (a:=a) k an hot dp db hb).finite
  have P:=(pure_reg (k:=k) dp).intervalIntegrable_of_Icc (μ:=volume) db
  have C:=(vacuumCalibration (a:=a) (l:=δ) (u:=b) k an hot dp hb).continuousCost.intervalIntegrable_of_Icc (μ:=volume) db
  change IntervalIntegrable (density a k (vac k) (vacD k)) volume δ b at D
  change IntervalIntegrable (costate a k (flux k) (fluxD k)) volume δ b at C
  constructor
  · rw [←intervalIntegral.integral_sub D P]
    apply intervalIntegral.integral_congr;intro x hx;rw [uIcc_of_le db] at hx
    have h:=positive_slab an hot dp hb hx
    exact (two_vacuum_bounds h.1 kp h.2).1
  · rw [←intervalIntegral.integral_sub P C]
    apply intervalIntegral.integral_congr;intro x hx;rw [uIcc_of_le db] at hx
    have h:=positive_slab an hot dp hb hx
    exact (two_vacuum_bounds h.1 kp h.2).2

theorem subtracted_action_bracket {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b):
    (∫x in δ..b,dualError a k x)-flux k b*vac k b-dualCost a k ≤ renormalized a k δ ∧
    renormalized a k δ ≤ (∫x in δ..b,primalError a k x)+flux k b*vac k b+trialCost a k:=by
  obtain ⟨L,U⟩:=cutoff_action_bracket an hot kp dp db
  obtain ⟨A,B⟩:=cutoff_differences an hot kp dp db
  have v:=vacuum_primitive (k:=k) dp db
  unfold renormalized;constructor <;>linarith only [L,U,A,B,v]

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
