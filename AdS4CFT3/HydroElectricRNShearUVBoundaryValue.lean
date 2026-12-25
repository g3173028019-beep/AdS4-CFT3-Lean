import AdS4CFT3.HydroElectricRNShearUVRegularErrors
/-!
# Existence of the genuine UV-cutoff-removed shear action

Extending a competitor outward by the vacuum wave leaves its inner
endpoint and all its horizon conditions unchanged. After subtracting
the action of the outer vacuum trial the variational infima are
monotone in the cutoff. The dual lower bound prevents escape to −∞,
so a finite continuum limit exists without assuming a minimizing
classical solution or interchanging the cutoff and large-k limits.
-/
noncomputable section
set_option maxHeartbeats 360000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def anchored (a k δ:ℝ):ℝ:=value a k δ-∫x in δ..b,density a k (vac k) (vacD k) x
def boundaryValue (a k:ℝ):ℝ:=
  sInf (anchored a k '' Ioo 0 b)+(∫x in (0:ℝ)..b,primalError a k x)+flux k b*vac k b

theorem identity_anchored {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b):
    renormalized a k δ=anchored a k δ+(∫x in δ..b,primalError a k x)+flux k b*vac k b:=by
  have U:=(cutoff_differences an hot kp dp db).1
  have V:=vacuum_primitive (k:=k) dp db
  unfold renormalized anchored;linarith only [U,V]

theorem extend {a k δ η E:ℝ} (an:0≤a) (hot:a<3) (dp:0<δ) (de:δ≤η) (eb:η≤b)
    (mem:E∈candidates a k η):
    (∫x in δ..η,density a k (vac k) (vacD k) x)+E∈candidates a k δ:=by
  obtain ⟨v,w,e,g,t,L,M,H,rfl⟩:=mem
  have f:=Chain.single de (vacuumPiece (a:=a) k an hot dp de (eb.trans (by norm_num [b,c])))
  change Chain a k δ (vac k δ) η (vac k η) (∫x in δ..η,density a k (vac k) (vacD k) x) at f
  exact ⟨v,w,_,g,t,f.glue L,M,H,by ring⟩

theorem anchored_monotone {a k:ℝ} (an:0≤a) (hot:a<3):
    MonotoneOn (anchored a k) (Ioo 0 b):=by
  intro δ d η h de
  let I:=fun (l u:ℝ)=>∫x in l..u,density a k (vac k) (vacD k) x
  have bd:BddBelow (candidates a k δ):=⟨0,positive_candidates hot d.1 d.2.le⟩
  have A:value a k δ-I δ η≤value a k η:=by
    apply le_csInf ⟨_,vacuum_competitor an hot h.1 h.2.le⟩
    intro e mem;have Z:=csInf_le bd (extend an hot d.1 de h.2.le mem)
    change value a k δ≤I δ η+e at Z;linarith
  have bc:b≤c:=by norm_num [b,c]
  have J:=intervalIntegral.integral_add_adjacent_intervals
    (vacuumPiece (a:=a) k an hot d.1 de (h.2.le.trans bc)).finite
    (vacuumPiece (a:=a) k an hot h.1 h.2.le bc).finite
  change I δ η+I η b=I δ b at J
  change value a k δ-I δ b≤value a k η-I η b
  linarith only [A,J]

theorem error_integral_difference {a k δ:ℝ} (an:0≤a) (hot:a<3) (dn:0≤δ) (db:δ≤b):
    (∫x in δ..b,dualError a k x)-(∫x in δ..b,primalError a k x)=
      -(∫x in δ..b,lowerGap a k x)-(∫x in δ..b,upperGap a k x):=by
  have L:Continuous (linearTerm a k):=by unfold linearTerm;fun_prop
  have G:=extended_gap (k:=k) an hot
  have U:=(G.1.mono (Icc_subset_Icc_left dn)).intervalIntegrable_of_Icc (μ:=volume) db
  have D:=(G.2.mono (Icc_subset_Icc_left dn)).intervalIntegrable_of_Icc (μ:=volume) db
  unfold dualError primalError
  rw [intervalIntegral.integral_sub (L.intervalIntegrable ..) D,
    intervalIntegral.integral_add (L.intervalIntegrable ..) U];ring

theorem anchored_bounded {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    BddBelow (anchored a k '' Ioo 0 b):=by
  use -(2*flux k b*vac k b)-2*(324/k^3)-dualCost a k
  rintro _ ⟨δ,h,rfl⟩
  have d:=error_integral_difference (k:=k) an hot h.1.le h.2.le
  have g:=integrate_gaps an hot kp h.1.le h.2.le
  have L:=(subtracted_action_bracket an hot kp h.1 h.2.le).1
  have R:=identity_anchored an hot kp h.1 h.2.le
  linarith only [g.1,g.2,d,L,R]

theorem renormalized_limit {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    Tendsto (renormalized a k) (𝓝[>]0) (𝓝 (boundaryValue a k)) :=by
  have bp:0<b:=by norm_num [b]
  have B:=(anchored_monotone (k:=k) an hot).tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.mpr bp) (anchored_bounded an hot kp)
  have G:=integral_to_origin (extended_errors (k:=k) an hot).1
  apply ((B.add G).add_const (flux k b*vac k b)).congr'
  filter_upwards [Ioo_mem_nhdsGT bp] with δ h using (identity_anchored an hot kp h.1 h.2.le).symm

theorem continuum_bracket {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    (∫x in (0:ℝ)..b,dualError a k x)-flux k b*vac k b-dualCost a k ≤ boundaryValue a k ∧
    boundaryValue a k ≤ (∫x in (0:ℝ)..b,primalError a k x)+flux k b*vac k b+trialCost a k:=by
  have R:=renormalized_limit an hot kp
  have G:=extended_errors (k:=k) an hot
  have L:=((integral_to_origin G.2).sub_const (flux k b*vac k b)).sub_const (dualCost a k)
  have U:=((integral_to_origin G.1).add_const (flux k b*vac k b)).add_const (trialCost a k)
  constructor
  · apply le_of_tendsto_of_tendsto L R
    filter_upwards [Ioo_mem_nhdsGT (show 0<b by norm_num [b])] with δ h using
      (subtracted_action_bracket an hot kp h.1 h.2.le).1
  · apply le_of_tendsto_of_tendsto R U
    filter_upwards [Ioo_mem_nhdsGT (show 0<b by norm_num [b])] with δ h using
      (subtracted_action_bracket an hot kp h.1 h.2.le).2

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
