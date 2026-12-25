import AdS4CFT3.HydroNonlinearRNWeakCompression

/-!
# Near-extremal crossover of the charged shock adiabat

The cubic weak-shock coefficient at fixed charge diverges at
extremality. This is not a divergent observable: the charge
composition has a quadratic maximum at Q²=3. Its exact gap identity
replaces singular fixed-state linearization by a regular double
scaling limit, entirely along positive-temperature, subextremal states.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def chargeGap (Q : ℝ) := 3-Q^2
def gapWeight (Q : ℝ) := (27*Q^4+14*Q^2+3)/(4*(1+Q^2)^4)

theorem composition_factor (Q : ℝ) :
    27/4-horizonComposition Q=(chargeGap Q)^2*gapWeight Q := by
  unfold horizonComposition chargeGap gapWeight
  field_simp [show 1+Q^2≠0 by positivity]; ring

theorem extremal_values :
    horizonComposition (Real.sqrt 3)=27/4 ∧ gapWeight (Real.sqrt 3)=9/32 := by
  unfold horizonComposition gapWeight
  rw [show Real.sqrt 3^6=(Real.sqrt 3^2)^3 by ring,
    show Real.sqrt 3^4=(Real.sqrt 3^2)^2 by ring, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  norm_num

theorem gapWeight_positive (Q : ℝ) : 0<gapWeight Q := by unfold gapWeight; positivity
theorem gapWeight_continuous : Continuous gapWeight := by unfold gapWeight; fun_prop (disch:=intro x; positivity)
theorem composition_continuous : Continuous horizonComposition :=
  continuous_iff_continuousAt.mpr (fun x=>(composition_deriv x).continuousAt)

theorem closed_composition_order : StrictMonoOn horizonComposition (Icc 0 (Real.sqrt 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) composition_continuous.continuousOn
  intro x h; rw [interior_Icc] at h
  have A:=h.1; have B:=sub_pos.mpr ((Real.lt_sqrt A.le).mp h.2)
  rw [(composition_deriv x).deriv]; positivity

/-- No expansion in either parameter: the positive defect is the
sum of incoming gap energy and a shock-generated loss. -/
theorem exact_gap_balance {Q P z : ℝ}
    (e : horizonComposition P=horizonComposition Q*compositionLoss z) :
    chargeGap P^2*gapWeight P=chargeGap Q^2*gapWeight Q+horizonComposition Q*(1-compositionLoss z) := by
  rw [←composition_factor,←composition_factor,e]; ring

theorem near_extremal_recovery {Q P z : ℕ → ℝ}
    (qt : Tendsto Q atTop (𝓝 (Real.sqrt 3))) (zt : Tendsto z atTop (𝓝 1))
    (pp : ∀n,0<P n) (hot : ∀n,P n^2<3)
    (e : ∀n,horizonComposition (P n)=horizonComposition (Q n)*compositionLoss (z n)) :
    Tendsto P atTop (𝓝 (Real.sqrt 3)) := by
  have target:Tendsto (fun n=>horizonComposition (P n)) atTop (𝓝 (horizonComposition (Real.sqrt 3))) := by
    have a:=composition_continuous.continuousAt.tendsto.comp qt
    have b:=loss_continuousAt.tendsto.comp zt
    have one:compositionLoss 1=1 := by norm_num [compositionLoss]
    rw [one] at b
    simpa only [mul_one] using ((a.mul b).congr (fun n=>(e n).symm))
  have D:0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  apply Metric.tendsto_nhds.mpr; intro ε ep
  let δ:=min (ε/2) (Real.sqrt 3/2)
  have dp:0<δ := lt_min (by linarith) (by linarith)
  have de:δ<ε := (min_le_left _ _).trans_lt (by linarith)
  have d:δ≤Real.sqrt 3/2 := min_le_right ..
  have M:Real.sqrt 3-δ∈Icc 0 (Real.sqrt 3) := ⟨by linarith,by linarith⟩
  have b:=closed_composition_order M (right_mem_Icc.mpr D.le) (sub_lt_self _ dp)
  filter_upwards [target.eventually_const_lt b] with n hn
  have q: P n∈Ioo 0 (Real.sqrt 3) := hot_mem (pp n) (hot n)
  have c:= (closed_composition_order.lt_iff_lt M ⟨q.1.le,q.2.le⟩).mp hn
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr q.2)]; linarith

/-- Universal additional 16/9 in squared nonextremality, independent
of the incoming near-extremal path or of the radius scale. -/
theorem crossover_squared {Q P z : ℕ → ℝ} {L : ℝ}
    (qt : Tendsto Q atTop (𝓝 (Real.sqrt 3))) (zt : Tendsto z atTop (𝓝 1))
    (zp : ∀n,1<z n) (pp : ∀n,0<P n) (hot : ∀n,P n^2<3)
    (e : ∀n,horizonComposition (P n)=horizonComposition (Q n)*compositionLoss (z n))
    (input : Tendsto (fun n=>chargeGap (Q n)^2/(z n-1)^3) atTop (𝓝 L)) :
    Tendsto (fun n=>chargeGap (P n)^2/(z n-1)^3) atTop (𝓝 (L+16/9)) := by
  have pt:=near_extremal_recovery qt zt pp hot e
  have A:=(gapWeight_continuous.continuousAt.tendsto.comp qt)
  have B:=(gapWeight_continuous.continuousAt.tendsto.comp pt)
  have J:=(composition_continuous.continuousAt.tendsto.comp qt)
  rw [extremal_values.2] at A B; rw [extremal_values.1] at J
  have raw:=((input.mul A).add (J.mul (normalized_loss zp zt))).div B (by norm_num)
  have c:(L*(9/32)+27/4*(2/27))/(9/32)=L+16/9 := by ring
  rw [c] at raw; apply raw.congr; intro n
  change ((chargeGap (Q n)^2/(z n-1)^3*gapWeight (Q n)+
    horizonComposition (Q n)*((1-compositionLoss (z n))/(z n-1)^3))/gapWeight (P n))=_
  field_simp [(gapWeight_positive (P n)).ne',(sub_pos.mpr (zp n)).ne']
  linear_combination (norm:=ring) -(exact_gap_balance (e n))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
