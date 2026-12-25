import AdS4CFT3.HydroElectricRNReservoirEntropyJump
/-! # Separability of shear and conduction entropy on the physical shock
There is no conditional cancellation of two divergent components in the
global second law. The shear term is itself continuous on the realized
trajectory, and is pointwise dominated by the integrable total production.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem split_integrals {f g:ℝ→ℝ} (c:Continuous f) (fpos:∀x,0≤f x) (gpos:∀x,0≤g x)
    (sum:Integrable (fun x=>f x+g x)) :
    Integrable f ∧ Integrable g ∧ (∫x:ℝ,f x+g x)=(∫x:ℝ,f x)+(∫x:ℝ,g x) := by
  have F:Integrable f:=sum.mono' c.aestronglyMeasurable (ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (fpos x)];exact le_add_of_nonneg_right (gpos x))
  have G:Integrable g:=by
    have D:=sum.sub F
    apply D.congr (ae_of_all _ fun x=>?_);change f x+g x-f x=g x;ring
  exact ⟨F,G,integral_add F G⟩

theorem shear_heating_continuous {A B L R lo hi M j qL qR:ℝ} {v q:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (loP:0<lo) (hm:hi≤M) (hot:M^2<3)
    (F:PhysicalFront A B L R lo hi j qL qR v q) : Continuous (shearHeating A B v q) := by
  apply continuous_iff_continuousAt.mpr;intro x
  let p:=pressureAt A B ∘ v;let r:=fun z=>localRadius (p z) (q z)
  have vp:=rp.trans (F.v_range x).1
  have pp:0<p x:=Neutral.pressure_positive_closed ap rp rl lp rootL _ (Ioo_subset_Icc_self (F.v_range x))
  have ht:=hot_slab hot (show q x∈Icc 0 M from ⟨loP.le.trans (F.q_range x).1,(F.q_range x).2.trans hm⟩)
  have v':DifferentiableAt ℝ v x:=(F.v_ode x).differentiableAt
  have q':DifferentiableAt ℝ q x:=(F.q_ode x).differentiableAt
  have p':DifferentiableAt ℝ p x:=(pressure_slope (A:=A) (B:=B) vp.ne').differentiableAt.comp x v'
  have r':DifferentiableAt ℝ r x:=local_radius_differentiable p' q' pp
  have rpos:0<r x:=(radius_units pp _).1
  have β:ContinuousAt (fun y=>inverseTemperature (q y) (r y)) x:=
    (inverse_path q'.hasDerivAt r'.hasDerivAt rpos ht).continuousAt
  have st:ContinuousAt (fun y=>stressAt A B (v y)) x:=by
    have vs:=v'.continuousAt;unfold stressAt;fun_prop (disch := positivity)
  exact (β.mul (st.pow 2)).div (r'.continuousAt.pow 2) (pow_ne_zero 2 rpos.ne')

theorem two_entropy_integrals {A B L R lo hi M j qL qR:ℝ} {v q:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (loP:0<lo) (hm:hi≤M) (hot:M^2<3)
    (jp:0<j) (qLeft:qL∈Icc lo hi) (qRight:qR∈Icc lo hi) (F:PhysicalFront A B L R lo hi j qL qR v q) :
    Integrable (shearHeating A B v q) ∧ Integrable (electricHeating A B v q) ∧
      (∫x:ℝ,shearHeating A B v q x)+(∫x:ℝ,electricHeating A B v q x)=2*Real.pi*j*(1/qR-1/qL) := by
  have total:Integrable (fun x=>shearHeating A B v q x+electricHeating A B v q x):=
    (charged_entropy_sum (M:=M) ap rp rl lp rootL loP hm hot qLeft qRight F).1
  have c:=shear_heating_continuous ap rp rl lp rootL loP hm hot F
  have P (x:ℝ):0<shearHeating A B v q x ∧ 0≤electricHeating A B v q x:=by
    have vh:=F.v_range x
    have pp:=Neutral.pressure_positive_closed ap rp rl lp rootL _ (Ioo_subset_Icc_self vh)
    have ht:=hot_slab hot (show q x∈Icc 0 M from ⟨loP.le.trans (F.q_range x).1,(F.q_range x).2.trans hm⟩)
    exact nonnegative_terms (A:=A) (B:=B) (V:=v x) (Q:=q x) (d:=deriv (forceOfQ ∘ q) x)
      (rp.trans vh.1) (vh.2.trans lp) pp ht (F.shear_negative x)
  obtain ⟨s,k,add⟩:=split_integrals c (fun x=>(P x).1.le) (fun x=>(P x).2) total
  exact ⟨s,k,add.symm.trans (entropy_orders_reservoirs ap rp rl lp rootL loP hm hot jp qLeft qRight F).2⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
