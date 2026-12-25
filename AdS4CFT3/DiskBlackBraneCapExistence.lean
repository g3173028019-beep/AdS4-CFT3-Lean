import AdS4CFT3.DiskBlackBraneAxisEvolution

/-!
# Genuine cap solutions parameterized by their bulk position

For every proposed turning log radius U strictly outside the horizon,
there is a rotational solution of the unexpanded area Euler equation
on a one-sided neighborhood of the axis. Its slope reaches the cap
continuously with u'(1)=−m exp(3U). This is complementary to the UV
existence result: no connection between the two local germs is assumed.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

/-- A cap closing on the symmetry axis, with no boundary anchoring
condition at t=0 (the chart has not been continued that far). -/
structure LocalCap (m U e : ℝ) (u p : ℝ→ℝ) : Prop where
  radius : 0<e
  length : e≤1/2
  tip : u 1=U
  slope : p 1= -load m 1 U
  continuous : ContinuousOn u (Icc (1-e) 1)
  regular : ContinuousOn p (Icc (1-e) 1)
  exterior : ∀ t∈Icc (1-e) 1, load m t (u t)<1
  tangent : ∀ t∈Ioo (1-e) 1, HasDerivAt u (p t) t
  equation : ∀ t∈Ioo (1-e) 1, HasDerivAt (radialFlux m u p) (force t (load m t (u t)) (p t)) t

theorem exists_local_cap {m U : ℝ} (ex : load m 1 U<1) :
    ∃ (e : ℝ) (u p : ℝ→ℝ), LocalCap m U e u p := by
  obtain ⟨A,C,A0,e,e0,eh,Dom,D⟩ := local_axis_evolution ex
  let u (t : ℝ) := (A (1-t)).1
  let Y (t : ℝ) := (A (1-t)).2
  let K (t : ℝ) := load m t (u t)
  let p (t : ℝ) := axisVelocity t (K t) (Y t)
  have cu : Continuous u := C.fst.comp (continuous_const.sub continuous_id)
  have cy : Continuous Y := C.snd.comp (continuous_const.sub continuous_id)
  have ck : Continuous K := by unfold K load; fun_prop
  have cT : Continuous (fun t=>taper t (K t)) := by unfold taper ang; fun_prop
  have cG : Continuous (fun t=>axisGap t (K t) (Y t)) := by unfold axisGap taper ang; fun_prop
  have rev {t : ℝ} (ht : t∈Icc (1-e) 1) : 1-t∈Icc (0:ℝ) e := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have revI {t : ℝ} (ht : t∈Ioo (1-e) 1) : 1-t∈Ioo (0:ℝ) e := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have ray {t : ℝ} (ht : t∈Ioo (1-e) 1) : t∈Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have k {t : ℝ} (ht : t∈Icc (1-e) 1) : K t<1 := by
    simpa only [sub_sub_cancel,u,K] using (Dom (1-t) (rev ht)).1
  have g {t : ℝ} (ht : t∈Icc (1-e) 1) : 0<axisGap t (K t) (Y t) := by
    simpa only [sub_sub_cancel,u,K,Y] using (Dom (1-t) (rev ht)).2
  have tau {t : ℝ} (ht : t∈Icc (1-e) 1) : 0<taper t (K t) := by
    have tp : 0<t := by linarith [ht.1]
    rw [taper_alt]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos tp) (mul_nonneg
      (sub_nonneg.mpr (pow_le_one₀ tp.le ht.2)) (sub_pos.mpr (k ht)).le)
  have cn : ContinuousOn (fun t=>axisNorm t (K t) (Y t)) (Icc (1-e) 1) :=
    continuous_sqrt.comp_continuousOn (continuousOn_const.div cG.continuousOn (fun _ h=>(g h).ne'))
  have cp : ContinuousOn p (Icc (1-e) 1) :=
    (((((continuousOn_const.sub ck.continuousOn).mul (continuousOn_id.pow 2)).mul cy.continuousOn).mul cn).sub
        (continuousOn_id.mul ck.continuousOn)).div cT.continuousOn (fun _ h=>(tau h).ne')
  have slope : p 1= -load m 1 U := by simp [p,Y,K,u,A0,axis_velocity_value]
  refine ⟨e,u,p,e0,eh,by simp [u,A0],slope,cu.continuousOn,cp,fun _ ht=>k ht,?_,?_⟩
  · intro t ht
    have H := ((D (1-t) (revI ht)).1).comp t ((hasDerivAt_id' t).const_sub 1)
    apply H.congr_deriv
    simp [axisField,sub_sub_cancel,p,K,u,Y]
  · intro t ht
    have H := ((D (1-t) (revI ht)).2).comp t ((hasDerivAt_id' t).const_sub 1)
    apply H.congr_of_eventuallyEq ?_ |>.congr_deriv
    · simp only [axisField,sub_sub_cancel,neg_one_mul,mul_neg,neg_mul,one_mul,mul_one,neg_neg]
      rw [axis_force_chart (ray ht) (k (Ioo_subset_Icc_self ht)) (g (Ioo_subset_Icc_self ht)),weight_ray,sub_sub_cancel]
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t h
      change momentum t (K t) (axisVelocity t (K t) (Y t))=axisWeight (1-t)*Y t
      rw [axis_momentum_chart (ray h) (k (Ioo_subset_Icc_self h)) (g (Ioo_subset_Icc_self h)),weight_ray,sub_sub_cancel]

theorem LocalCap.tip_derivative {m U e : ℝ} {u p : ℝ→ℝ} (c : LocalCap m U e u p) :
    HasDerivWithinAt u (-load m 1 U) (Iic 1) 1 := by
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo (1-e) 1)
  · intro t ht; exact (c.tangent t ht).differentiableAt.differentiableWithinAt
  · exact (c.continuous 1 ⟨by linarith [c.radius],le_rfl⟩).mono Ioo_subset_Icc_self
  · exact Ioo_mem_nhdsLT (by linarith [c.radius])
  · have h := c.regular 1 ⟨by linarith [c.radius],le_rfl⟩
    have L := h.mono_of_mem_nhdsWithin (mem_of_superset
      (Ioo_mem_nhdsLT (by linarith [c.radius] : 1-e<1)) Ioo_subset_Icc_self)
    rw [←c.slope]
    apply L.tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT (by linarith [c.radius] : 1-e<1)] with t ht
    exact (c.tangent t ht).deriv.symm

#print axioms exists_local_cap
#print axioms LocalCap.tip_derivative
end AdS4CFT3.DiskThermal.BlackBrane
