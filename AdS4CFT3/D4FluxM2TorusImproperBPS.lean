import AdS4CFT3.D4FluxM2TorusSmoothSheets

/-! # Vanishing BPS surplus for the actual folded M2, without endpoint regularity assumptions

The graph charts θ(x) end vertically at the two equatorial radii.
Apply the fundamental theorem only on a compact subarc where all
velocities are regular. The sum of the canonically computed Noether
surpluses on the two correctly oriented sheets equals a boundary
difference of 4w eˣ cos θ. At BOTH equatorial radii that primitive
vanishes continuously. Consequently the symmetric improper integral of
E−S−J/2 is zero. This does not assume individual absolute convergence
of integrals of E,J, and S or interchange singular endpoint limits. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusImproperBPS
open Real MeasureTheory Filter Set
open D4FluxM2TorusCalibration
open D4FluxM2TorusFirstIntegral
open D4FluxM2TorusMeridian
open D4FluxM2TorusSmoothSheets
open D4FluxM2TorusNoether (E J S density_relation)
open D4FluxM2TorusTopology (Window)
def localSurplus (r θ u h w:ℝ):ℝ:=
  E r θ u h w (w+1/2)-S r θ u h w (w+1/2)-J r θ u h w (w+1/2)/2
def total (w C x:ℝ) := localSurplus (exp x) (northAngle w C x) (exp x) (speed w C x) w+
  localSurplus (exp x) (southAngle w C x) (-exp x) (speed w C x) w
def zheight (w C x:ℝ):ℝ:=exp x*cos (northAngle w C x)
def dz (w C x:ℝ):ℝ:=primitiveSlope (exp x) (northAngle w C x) (exp x) (speed w C x)
theorem z_jet {w C x:ℝ} (h:0<w) (i:shape w x<C) : HasDerivAt (zheight w C) (dz w C x) x :=
  D4FluxM2TorusNoether.primitive_jet (Real.hasDerivAt_exp x) (jets h i).1
theorem actual {w C x:ℝ} (h:0<w) (i:shape w x<C) : total w C x=4*w*dz w C x := by
  obtain ⟨a,b⟩:=both_regular h i
  have n:=(density_relation a ⟨north_eq h i,(positive_north h i).le⟩)
  have s:=(density_relation b ⟨south_eq h i,(reflected i).symm ▸ (positive_north h i).le⟩)
  change localSurplus _ _ _ _ _=_ at n s
  rw [total,n,s,dz];unfold primitiveSlope
  obtain ⟨A,B,A',B'⟩:=latitude i;rw [A,B,A',B'];ring
theorem speed_cont {w C:ℝ} (h:0<w) : ContinuousOn (speed w C) {x|shape w x<C} := by
  have amp:Continuous (amplitude w C):=Real.continuous_exp.comp ((shape_continuous w).sub continuous_const)
  have sl:Continuous (D4FluxM2TorusFirstIntegral.slope w):=by
    have e:Continuous (fun x:ℝ=>exp (2*x)):=continuous_exp.comp (continuous_const.mul continuous_id)
    exact (e.sub continuous_const).div (continuous_const.mul (continuous_const.add e))
      (fun x=>by change 2*w*(1+exp (2*x))≠0;positivity)
  have ht:Continuous (height w C):=Real.continuous_sqrt.comp (continuous_const.sub (amp.pow 2))
  exact (amp.mul sl).continuousOn.div ht.continuousOn fun x hx=>(height_pos hx).ne'
theorem dz_cont {w C:ℝ} (h:0<w) : ContinuousOn (dz w C) {x|shape w x<C} := by
  have amp:Continuous (amplitude w C):=Real.continuous_exp.comp ((shape_continuous w).sub continuous_const)
  have N:Continuous (northAngle w C):=Real.continuous_arcsin.comp amp
  exact ((continuous_exp.mul (continuous_cos.comp N)).continuousOn).sub
    ((continuous_exp.continuousOn.mul (speed_cont h)).mul (continuous_sin.comp N).continuousOn)
theorem primitive_continuous (w C:ℝ):Continuous (zheight w C) := by
  have amp:Continuous (amplitude w C):=Real.continuous_exp.comp ((shape_continuous w).sub continuous_const)
  exact continuous_exp.mul (continuous_cos.comp (Real.continuous_arcsin.comp amp))
theorem ends {w C:ℝ} (W:Window w C):zheight w C W.lo=0 ∧ zheight w C W.hi=0 := by
  have lo:=(amplitude_eq ..).mpr W.low;have hi:=(amplitude_eq ..).mpr W.high
  simp [zheight,northAngle,lo,hi]
theorem truncated {w C:ℝ} (h:0<w) (W:Window w C) {l u:ℝ} (sl:W.lo<l) (lu:l≤u) (su:u<W.hi) :
    (∫x:ℝ in l..u,total w C x)=4*w*(zheight w C u-zheight w C l) := by
  have full:Set.uIcc l u⊆{x|shape w x<C}:=by
    rw [uIcc_of_le lu];intro x hx;exact (W.inside x).mpr ⟨sl.trans_le hx.1,hx.2.trans_lt su⟩
  have intg:IntervalIntegrable (dz w C) volume l u:=((dz_cont h).mono full).intervalIntegrable
  calc
    _=∫x:ℝ in l..u,4*w*dz w C x:=intervalIntegral.integral_congr fun x hx=>actual h (full hx)
    _=4*w*(∫x:ℝ in l..u,dz w C x):=intervalIntegral.integral_const_mul ..
    _=_:=by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>z_jet h (full hx)) intg]

theorem zero_surplus {w C:ℝ} (h:0<w) (W:Window w C) :
    Tendsto (fun ε:ℝ=>∫x:ℝ in (W.lo+ε)..(W.hi-ε),total w C x) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have z:=ends W
  have p:Continuous (fun ε:ℝ=>4*w*(zheight w C (W.hi-ε)-zheight w C (W.lo+ε))):=by
    apply continuous_const.mul
    exact ((primitive_continuous w C).comp (continuous_const.sub continuous_id)).sub
      ((primitive_continuous w C).comp (continuous_const.add continuous_id))
  have bound:0<(W.hi-W.lo)/2:=by linarith [W.gap]
  have y:Tendsto (fun ε:ℝ=>4*w*(zheight w C (W.hi-ε)-zheight w C (W.lo+ε))) (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
    simpa only [sub_zero,add_zero,z.1,z.2,sub_self,mul_zero] using (p.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds)
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds bound)] with ε pos small
  exact (truncated h W (by change 0<ε at pos;linarith) (by change ε<(W.hi-W.lo)/2 at small;linarith)
    (by change 0<ε at pos;linarith)).symm
end AdS4CFT3.D4FluxM2TorusImproperBPS
#print axioms AdS4CFT3.D4FluxM2TorusImproperBPS.zero_surplus
