import AdS4CFT3.DiskBlackBraneShooting

/-!
# Local nonlinear disk solutions with prescribed normalizable mode

We construct genuine exterior solutions of the area Euler equation near
the conformal boundary. Both the anchor and the cubic coefficient are
prescribed freely; the finite momentum is three times this coefficient.
This does not assert that every local solution closes on the axis:
the regular cap is a separate global shooting condition.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

local notation "UV" => 𝓝[>] (0:ℝ)

/-- The regularized ratio of the radial velocity to squared ray coordinate. -/
def velocityRatio (m : ℝ) (x : Phase) : ℝ :=
  (x.2.2*sqrt (dualGram x.1 (load m x.1 x.2.1) x.2.2) -
    ang x.1*x.1^2*m*exp (3*x.2.1)/(1-load m x.1 x.2.1))/coeffA x.1 (load m x.1 x.2.1)

theorem velocityRatio_at_zero (m U P : ℝ) : velocityRatio m (0,U,P)=P := by
  simp [velocityRatio,load,dualGram,ang,margin,coeffA,taper]

theorem velocityRatio_eq {m t u P : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : load m t u < 1) :
    velocityRatio m (t,u,P)=velocity t (load m t u) P/t^2 := by
  have B : coeffB t (load m t u) = t^2*(ang t*t^2*m*exp (3*u)/(1-load m t u)) := by
    unfold coeffB load
    ring
  unfold velocityRatio velocity
  dsimp only
  rw [B]
  field_simp [ht.1.ne',(coeffA_pos ht hk).ne',(sub_pos.mpr hk).ne'] <;> ring

theorem velocityRatio_cont (m U P : ℝ) : ContinuousAt (velocityRatio m) (0,U,P) := by
  let x : Phase := (0,U,P)
  have h := phase_boundary m U P
  have V := (phaseDual_smooth h).continuousAt.sqrt
  have A := (phaseA_smooth h.1).continuousAt
  have C : ContinuousAt (fun y:Phase=>ang y.1*y.1^2*m*exp (3*y.2.1)/(1-load m y.1 y.2.1)) x := by
    unfold ang load
    fun_prop (disch:=norm_num [x])
  have N : ContinuousAt (fun y:Phase=>y.2.2*sqrt (dualGram y.1 (load m y.1 y.2.1) y.2.2)) x :=
    (show ContinuousAt (fun y : Phase=>y.2.2) x by fun_prop).mul V
  apply (N.sub C).div A
  norm_num [x,load,coeffA,taper,ang]

theorem germ_scaled_velocity {m : ℝ} {u P : ℝ→ℝ} (h : CanonicalGerm m 0 u P) :
    Tendsto (fun t=>velocity t (load m t (u t)) (P t)/t^2) UV (𝓝 (P 0)) := by
  have h0 := h.flow.self_of_nhds
  have C : ContinuousAt (fun t:ℝ=>(t,u t,P t)) 0 :=
    continuousAt_id.prodMk (h0.2.1.continuousAt.prodMk h0.2.2.continuousAt)
  have L := (velocityRatio_cont m (u 0) (P 0)).tendsto.comp (C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  rw [velocityRatio_at_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    h.flow.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with t ht H
  exact velocityRatio_eq ht H.1.1

theorem germ_shape_cubic {m : ℝ} {u P : ℝ→ℝ} (h : CanonicalGerm m 0 u P) :
    Tendsto (fun t=>(u t-u 0)/t^3) UV (𝓝 (P 0/3)) := by
  let p (t : ℝ) := velocity t (load m t (u t)) (P t)
  have E := h.flow.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=p) (g':=fun t:ℝ=>3*t^2)
  · filter_upwards [E] with t H
    exact H.2.1.sub_const (u 0)
  · exact Eventually.of_forall fun t => by
      convert (hasDerivAt_id' t).fun_pow 3 using 1 <;> norm_num
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht.1.ne')
  · simpa using (h.flow.self_of_nhds.2.1.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).sub_const (u 0)
  · simpa using uv_id.pow 3
  · apply ((germ_scaled_velocity h).div_const 3).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    dsimp only [p]; field_simp [ht.1.ne'] <;> ring

/-- The local chart solution satisfies the actual second-order
Euler–Lagrange equation, including the equality of canonical and
geometric momentum on each positive ray. -/
theorem germ_euler_interval {m : ℝ} {u P : ℝ→ℝ} (h : CanonicalGerm m 0 u P) :
    ∃ e>0, e≤1 ∧ ∀ t ∈ Ioo 0 e,
      let p (x : ℝ) := velocity x (load m x (u x)) (P x)
      load m t (u t) < 1 ∧ HasDerivAt u (p t) t ∧ radialFlux m u p t = P t ∧
        HasDerivAt (radialFlux m u p) (force t (load m t (u t)) (p t)) t := by
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp h.flow
  let e := min r 1
  have he : 0<e := lt_min hr zero_lt_one
  have ele : e ≤ 1 := min_le_right _ _
  let p (x : ℝ) := velocity x (load m x (u x)) (P x)
  have Hd {t : ℝ} (ht : t∈Ioo 0 e) := H (y:=t) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left _ _))
  have I {t : ℝ} (ht : t ∈ Ioo 0 e) : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le ele⟩
  have MM {t : ℝ} (ht : t ∈ Ioo 0 e) : radialFlux m u p t=P t :=
    momentum_velocity (I ht) (Hd ht).1.1 (Hd ht).1.2.2
  refine ⟨e,he,ele,?_⟩
  intro t ht
  have Lt : radialFlux m u p =ᶠ[𝓝 t] P := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy; exact MM hy
  have E := (Hd ht).2.2.congr_of_eventuallyEq Lt
  exact ⟨(Hd ht).1.1,(Hd ht).2.1,MM ht,E.congr_deriv (pressure_force (I ht) (Hd ht).1.1 (Hd ht).1.2.2)⟩

/-- Actual local exterior disk extremals for *any* finite mass, boundary
anchor and desired normalizable coefficient. No global solution is input. -/
theorem exists_local_disk {m U a : ℝ} :
    ∃ (u p P : ℝ→ℝ) (e : ℝ), 0<e ∧ e≤1 ∧ u 0=U ∧ P 0=3*a ∧ CanonicalGerm m 0 u P ∧
      Tendsto (fun t=>(u t-U)/t^3) UV (𝓝 a) ∧
      (∀ t∈Ioo 0 e, load m t (u t)<1 ∧ HasDerivAt u (p t) t ∧
        radialFlux m u p t=P t ∧ HasDerivAt (radialFlux m u p) (force t (load m t (u t)) (p t)) t) := by
  obtain ⟨u,P,hU,hP,h⟩ := exists_canonical_germ (phase_boundary m U (3*a))
  obtain ⟨e,he,e1,E⟩ := germ_euler_interval h
  refine ⟨u,(fun t=>velocity t (load m t (u t)) (P t)),P,e,he,e1,hU,hP,h,?_,E⟩
  simpa only [hU,hP,show 3*a/3=a by ring] using germ_shape_cubic h

#print axioms germ_euler_interval
#print axioms exists_local_disk
end AdS4CFT3.DiskThermal.BlackBrane
