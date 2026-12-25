import AdS4CFT3.HydroElectricRNChargedReferenceFront

/-!
# A global, finite-amplitude charged RN shock in laboratory coordinates

Both stress and electric transport are allowed to backreact on the
spatial profile through the local charged radius. The proper laboratory
map is obtained from the ratio of the two viscosities, with a positive
lower bound proven on the physical charge slab. This solves the
stationary first-gradient Landau-frame fluid equations. It does not
solve the untruncated four-dimensional Einstein--Maxwell PDE.
-/
noncomputable section
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

structure PhysicalFront (A B L R lo hi j qL qR:ℝ) (v q:ℝ→ℝ) : Prop where
  v_range : ∀x,v x∈Ioo R L
  q_range : ∀x,q x∈Icc lo hi
  v_left : Tendsto v atBot (𝓝 L)
  v_right : Tendsto v atTop (𝓝 R)
  q_left : Tendsto q atBot (𝓝 qL)
  q_right : Tendsto q atTop (𝓝 qR)
  left_equilibrium : normalizedNumber qL=driveUnits j (pressureAt A B L) L
  right_equilibrium : normalizedNumber qR=driveUnits j (pressureAt A B R) R
  v_ode : ∀x,let V:=v x;let p:=pressureAt A B V
    HasDerivAt v (restFactor V*stressAt A B V/(localRadius p (q x))^2) x
  q_ode : ∀x,let V:=v x;let Q:=q x;let p:=pressureAt A B V
    HasDerivAt q ((normalizedNumber Q-driveUnits j p V)/mobilitySlope Q*clock p V/(deformation Q)^2) x
  stress_flux : ∀x,let V:=v x;let p:=pressureAt A B V;let b:=stressAt A B V
    energyFlux p b V=A ∧ normalFlux p b V=B
  shear_negative : ∀x,stressAt A B (v x)<0
  pointwise_current : ∀x,let V:=v x;let Q:=q x;let p:=pressureAt A B V;let r:=localRadius p Q
    RN.numberDensity Q r*drift V-heatMobility p V Q*deriv (forceOfQ ∘ q) x=j

theorem laboratory_from_reference {A B L R lo hi M j qL qR:ℝ} {v q:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (loP:0<lo) (sl:lo≤hi) (cap:hi<M) (hot:M^2<3)
    (S:IsStressFront A B L R (Neutral.ηOf ∘ pressureAt A B) v) (Q:ReferenceCharge A B L R lo hi j v q qL qR)
    (middle:v 0=(L+R)/2) (decreasing:StrictAnti v) :
    ∃V F:ℝ→ℝ,PhysicalFront A B L R lo hi j qL qR V F ∧ V 0=(L+R)/2 ∧ StrictAnti V := by
  let h:=fun y:ℝ=>(deformation y)^2
  have hc:Continuous h := deform_cont.pow 2;have hq:Continuous q := continuous_iff_continuousAt.mpr (fun x=>(Q.ode x).continuousAt)
  obtain ⟨w,_,floor⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr sl) (hc.continuousOn (s:=Icc lo hi))
  obtain ⟨Ψ,chart,_,inv⟩:=full_length_chart (hc.comp hq) (sq_pos_of_pos (def_positive w)) (fun x=>floor (Q.range x))
  let V:=v ∘ Ψ.symm;let F:=q ∘ Ψ.symm
  have pos:=Neutral.pressure_positive_closed ap rp rl lp rootL
  have loc (x:ℝ):0<pressureAt A B (V x) := pos _ (Ioo_subset_Icc_self (S.interior _))
  have hv (x:ℝ):HasDerivAt V (restFactor (V x)*stressAt A B (V x)/(localRadius (pressureAt A B (V x)) (F x))^2) x := by
    apply ((S.ode (Ψ.symm x)).comp x (inv x)).congr_deriv
    let p:=pressureAt A B (V x)
    change restFactor (V x)*stressAt A B (V x)/Neutral.ηOf p*((deformation (F x))^2)⁻¹=_
    rw [←(radius_units (loc x) (F x)).2.2.2];ring
  have qder (x:ℝ):let p:=pressureAt A B (V x)
      HasDerivAt F ((normalizedNumber (F x)-driveUnits j p (V x))/mobilitySlope (F x)*clock p (V x)/(deformation (F x))^2) x := by
    apply ((Q.ode (Ψ.symm x)).comp x (inv x)).congr_deriv;change _*(h (F x))⁻¹=_;rfl
  have C:PhysicalFront A B L R lo hi j qL qR V F := by
    refine ⟨fun x=>S.interior _,fun x=>Q.range _,S.left.comp Ψ.symm.tendsto_atBot,S.right.comp Ψ.symm.tendsto_atTop,
      Q.left.comp Ψ.symm.tendsto_atBot,Q.right.comp Ψ.symm.tendsto_atTop,Q.left_reservoir,Q.right_reservoir,hv,qder,
      fun x=>S.flux _,fun x=>S.compressive _,?_⟩
    intro x;have qh:=Q.range (Ψ.symm x)
    have ht: (F x)^2<3 := hot_slab hot ⟨loP.le.trans qh.1,qh.2.trans cap.le⟩
    rw [((force_deriv ht).comp x (qder x)).deriv]
    exact physical_charge_current (loc x) (rp.trans (S.interior _).1) ((S.interior _).2.trans lp) ht
  have z:Ψ 0=0 := by rw [chart];simp [lengthOf]
  have zz:Ψ.symm 0=0 := (congrArg Ψ.symm z.symm).trans (Ψ.symm_apply_apply 0)
  exact ⟨V,F,C,by change v (Ψ.symm 0)=_;rw [zz,middle],decreasing.comp_strictMono Ψ.symm.strictMono⟩

theorem charged_viscous_front {A B L R lo hi M j:ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (rootR:stressAt A B R=0)
    (loP:0<lo) (sl:lo≤hi) (cap:hi<M) (hot:M^2<3)
    (budget:∀t∈Icc R L,driveUnits j (pressureAt A B t) t∈Icc (normalizedNumber lo) (normalizedNumber hi)) :
    ∃qL∈Icc lo hi,∃qR∈Icc lo hi,∃v q:ℝ→ℝ,
      PhysicalFront A B L R lo hi j qL qR v q ∧ v 0=(L+R)/2 ∧ StrictAnti v := by
  obtain ⟨v,S,mid,anti,_⟩:=Neutral.front_exists ap rp rl lp rootL rootR
  obtain ⟨qL,ql,qR,qr,q,Q⟩:=solve_reference_charge ap rp rl lp rootL S loP sl cap hot budget
  exact ⟨qL,ql,qR,qr,laboratory_from_reference ap rp rl lp rootL loP sl cap hot S Q mid anti⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
