import AdS4CFT3.ThermalHairPolarMovingSlabIsometricRebase
import AdS4CFT3.ThermalHairPolarJointCompactSlabProfiles
import AdS4CFT3.ThermalHairPolarJointClosedMovingTip

/-! # Physical closed moving slabs inherit their true joint coefficient limits

The actual continuous closed-radius profile is uniquely
fixed by its exterior data, including its continuous
value at the tip. A mere pointwise family of original
closed paths becomes jointly sup-norm continuous after
translation when its physical exterior data have the
joint tip limit and are jointly continuous in the open
exterior. No separate joint tip extension hypothesis
on a family of chosen path witnesses is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

theorem movingSlab_concrete_boundary_limit {R a:ℝ} (ap:0<a) (F:C(Icc R (R+a),ℂ))
    (f:ℝ→ℂ) (E:∀t:Icc (0:ℝ) a,0<t.val→movingSlabPullback R a F t=f t):
    Tendsto f (𝓝[>](0:ℝ)) (𝓝 (movingSlabPullback R a F ⟨0,⟨le_rfl,ap.le⟩⟩)):=by
  let T:=fun t:ℝ=>projIcc 0 a ap.le t
  have C:Continuous (fun t=>movingSlabPullback R a F (T t)):=(movingSlabPullback R a F).continuous.comp continuous_projIcc
  have H:∀ᶠ t in 𝓝[>](0:ℝ),t∈Ioo 0 a:=Ioo_mem_nhdsGT ap
  have CT:Tendsto (fun t:ℝ=>movingSlabPullback R a F (T t)) (𝓝 (0:ℝ)) (𝓝 (movingSlabPullback R a F (T 0))) := C.continuousAt.tendsto
  have T0:T 0=⟨0,⟨le_rfl,ap.le⟩⟩:=projIcc_of_mem _ ⟨le_rfl,ap.le⟩
  rw [T0] at CT
  apply (CT.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [H] with t ht
  let h:Icc (0:ℝ) a:=⟨t,Ioo_subset_Icc_self ht⟩
  have e:T t=h:=projIcc_of_mem _ h.property
  rw [e]
  exact E h ht.1

theorem movingSlab_closed_profile_joint_norm
    {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ} (ap:0<a)
    (R:X→ℝ) (F:∀x,C(Icc (R x) (R x+a),ℂ))
    (f:X×ℝ→ℂ) {c:ℂ}
    (phys:∀x,∀t:Icc (0:ℝ) a,0<t.val→movingSlabPullback (R x) a (F x) t=f (x,t))
    (tip:Tendsto f (𝓝 x0 ×ˢ 𝓝[>](0:ℝ)) (𝓝 c))
    (interior:∀t∈Ioc (0:ℝ) a,ContinuousAt f (x0,t)):
    ContinuousAt (fun x=>movingSlabPullback (R x) a (F x)) x0:=by
  let A:=fun x=>movingSlabPullback (R x) a (F x)
  let b:=fun x=>A x ⟨0,⟨le_rfl,ap.le⟩⟩
  have ind:∀ᶠ x in 𝓝 x0,Tendsto (fun t=>f (x,t)) (𝓝[>](0:ℝ)) (𝓝 (b x)):=
    Eventually.of_forall fun x=>movingSlab_concrete_boundary_limit ap (F x) (fun t=>f (x,t)) (phys x)
  have B:=joint_tip_boundary_values_tendsto tip ind
  have bc:b x0=c:=tendsto_nhds_unique (tendsto_pure_nhds b x0) (B.mono_left (pure_le_nhds x0))
  rw [←bc] at tip
  have J:=joint_closed_moving_tip_tendsto tip ind
  have ph(w:X×Icc (0:ℝ) a):A w.1 w.2=closedMovingTip b f (w.1,w.2.val):=by
    rcases eq_or_lt_of_le w.2.property.1 with e|e
    · have v:w.2=⟨0,⟨le_rfl,ap.le⟩⟩:=Subtype.ext e.symm
      simp [closedMovingTip,v,b]
    · simp [closedMovingTip,e.ne',phys w.1 w.2 e,A]
  apply joint_compact_profile_norm_continuity A
  intro t
  rcases eq_or_lt_of_le t.property.1 with e|e
  · have q:t=⟨0,⟨le_rfl,ap.le⟩⟩:=Subtype.ext e.symm
    subst t
    have L:Tendsto (fun w:X×Icc (0:ℝ) a=>(w.1,w.2.val)) (𝓝 (x0,⟨0,⟨le_rfl,ap.le⟩⟩)) (𝓝 x0 ×ˢ 𝓝[≥](0:ℝ)):=by
      rw [nhds_prod_eq]
      exact tendsto_fst.prodMk (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtypeVal.continuousAt.tendsto.comp tendsto_snd,Eventually.of_forall fun w=>w.2.property.1⟩)
    exact ((J.comp L).congr' (Eventually.of_forall fun w=>(ph w).symm))
  · have C:ContinuousAt (fun w:X×Icc (0:ℝ) a=>(w.1,w.2.val)) (x0,t):=
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt
    have D:ContinuousAt (fun w:X×Icc (0:ℝ) a=>f (w.1,w.2.val)) (x0,t):=
      (interior t.val ⟨e,t.property.2⟩).tendsto.comp C.tendsto
    apply D.congr_of_eventuallyEq
    have C2:ContinuousAt (fun w:X×Icc (0:ℝ) a=>w.2.val) (x0,t):=(continuous_subtypeVal.comp continuous_snd).continuousAt
    have H:∀ᶠ w:X×Icc (0:ℝ) a in 𝓝 (x0,t),0<w.2.val:=
      C2.tendsto.eventually (Ioi_mem_nhds e)
    filter_upwards [H] with w hw
    exact phys w.1 w.2 hw

#print axioms movingSlab_closed_profile_joint_norm
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
