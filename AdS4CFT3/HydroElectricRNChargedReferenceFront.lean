import AdS4CFT3.HydroElectricRNFiniteChargeUnits

/-!
# Nonlinear charged solution in the neutral front's reference length

The neutral stress orbit is a convenient parametrization, not an
assumption of neutral transport inside the final charged front. Each
positive, regularized charge state develops its own proper spatial
length. First solve its true nonlinear charge evolution in a finite
reference coordinate with explicitly selected reservoirs.
-/
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Real Set Filter MeasureTheory BoundedContinuousFunction
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem reference_continuity {A B z:ℝ} (zp:0<z) (zl:z<1) (pp:0<pressureAt A B z) (j:ℝ) :
    ContinuousAt (fun v=>clock (pressureAt A B v) v) z ∧
    ContinuousAt (fun v=>driveUnits j (pressureAt A B v) v) z ∧
    ContinuousAt (fun v=>convectiveScale (pressureAt A B v) v) z := by
  have p:ContinuousAt (pressureAt A B) z := (pressure_slope zp.ne').continuousAt
  have r:ContinuousAt (fun v=>neutralRadius (pressureAt A B v)) z := p.rpow_const (Or.inl pp.ne')
  have d:ContinuousAt drift z := (drift_deriv zp zl).continuousAt
  have s:ContinuousAt (fun v=>convectiveScale (pressureAt A B v) v) z := (r.pow 2).mul d
  refine ⟨(r.mul d).mul (continuousAt_const.sub (continuousAt_id.pow 2)),?_,s⟩
  exact continuousAt_const.div s (rate_positive pp zp zl).2.ne'

structure ReferenceCharge (A B L R lo hi j : ℝ) (v q : ℝ→ℝ) (qL qR:ℝ) : Prop where
  range : ∀x,q x∈Icc lo hi
  left : Tendsto q atBot (𝓝 qL)
  right : Tendsto q atTop (𝓝 qR)
  left_reservoir : normalizedNumber qL=driveUnits j (pressureAt A B L) L
  right_reservoir : normalizedNumber qR=driveUnits j (pressureAt A B R) R
  ode : ∀x,let p:=pressureAt A B (v x)
    HasDerivAt q ((normalizedNumber (q x)-driveUnits j p (v x))/mobilitySlope (q x)*clock p (v x)) x

theorem solve_reference_charge {A B L R lo hi M j:ℝ} {v:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (leftRoot:stressAt A B L=0)
    (S:IsStressFront A B L R (Neutral.ηOf ∘ pressureAt A B) v)
    (loP:0<lo) (sl:lo≤hi) (cap:hi<M) (hot:M^2<3)
    (budget:∀t∈Icc R L,driveUnits j (pressureAt A B t) t∈Icc (normalizedNumber lo) (normalizedNumber hi)) :
    ∃qL∈Icc lo hi,∃qR∈Icc lo hi,∃q:ℝ→ℝ,ReferenceCharge A B L R lo hi j v q qL qR := by
  let p:=pressureAt A B;let w:=fun t:ℝ=>clock (p t) t;let b:=fun t:ℝ=>driveUnits j (p t) t
  have pos:=Neutral.pressure_positive_closed ap rp rl lp leftRoot
  have range (x:ℝ):v x∈Icc R L := Ioo_subset_Icc_self (S.interior x)
  have c (t:ℝ) (ht:t∈Icc R L):ContinuousAt w t ∧ ContinuousAt b t := by
    have a:=reference_continuity (rp.trans_le ht.1) (ht.2.trans_lt lp) (pos t ht) j;exact ⟨a.1,a.2.1⟩
  have vC:Continuous v := continuous_iff_continuousAt.mpr (fun x=>(S.ode x).continuousAt)
  have wc:Continuous (w ∘ v) := continuous_iff_continuousAt.mpr (fun x=>(c _ (range x)).1.comp vC.continuousAt)
  have bc:Continuous (b ∘ v) := continuous_iff_continuousAt.mpr (fun x=>(c _ (range x)).2.comp vC.continuousAt)
  obtain ⟨t,ht,floor⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr rl.le) (show ContinuousOn w (Icc R L) from
    fun z h=>(c z h).1.continuousWithinAt)
  have positive:0<w t := (rate_positive (pos t ht) (rp.trans_le ht.1) (ht.2.trans_lt lp)).1
  obtain ⟨Φ,_,der,_⟩:=full_length_chart wc positive (fun x=>floor (range x))
  obtain ⟨K,bound⟩:=isCompact_Icc.exists_bound_of_continuousOn (show ContinuousOn b (Icc R L) from fun z h=>(c z h).2.continuousWithinAt)
  let d:Trace:=BoundedContinuousFunction.ofNormedAddCommGroup ((b ∘ v) ∘ Φ.symm) (bc.comp Φ.symm.continuous)
    K (fun x=>bound _ (range _))
  have Lm:L∈Icc R L := ⟨rl.le,le_rfl⟩;have Rm:R∈Icc R L := ⟨le_rfl,rl.le⟩
  have nc:Continuous normalizedNumber := continuous_iff_continuousAt.mpr (fun _=>(normalized_deriv _).continuousAt)
  obtain ⟨qL,ql,E⟩:=intermediate_value_Icc sl nc.continuousOn (budget L Lm)
  obtain ⟨qR,qr,H⟩:=intermediate_value_Icc sl nc.continuousOn (budget R Rm)
  have dl:Tendsto d atBot (𝓝 (normalizedNumber qL)) := by rw [E];exact ((c L Lm).2.tendsto.comp S.left).comp Φ.symm.tendsto_atBot
  have dr:Tendsto d atTop (𝓝 (normalizedNumber qR)) := by rw [H];exact ((c R Rm).2.tendsto.comp S.right).comp Φ.symm.tendsto_atTop
  obtain ⟨Q,G⟩:=finite_charge_drift loP sl cap hot d (fun z=>budget _ (range (Φ.symm z))) ql qr dl dr
  refine ⟨qL,ql,qR,qr,Q ∘ Φ,fun x=>G.range _,G.left.comp Φ.tendsto_atBot,G.right.comp Φ.tendsto_atTop,E,H,?_⟩
  intro x;apply ((G.ode (Φ x)).comp x (der x)).congr_deriv
  change (normalizedNumber (Q (Φ x))-b (v (Φ.symm (Φ x))))/mobilitySlope (Q (Φ x))*w (v x)=_
  rw [Φ.symm_apply_apply];rfl

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
