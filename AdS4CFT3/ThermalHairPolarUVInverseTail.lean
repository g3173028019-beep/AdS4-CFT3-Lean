import AdS4CFT3.ThermalHairPolarUVPowerTerminal

/-!
# Anchoring a radial gauge primitive at the conformal boundary

If r²j tends to a complex L, the unique primitive normalized at infinity
has first term −L/r. Controlling its derivative by a fixed constant only
gives big-O; here the terminal estimate is applied to j−L/r² with an
arbitrarily small constant, giving the coefficient itself. No differentiability
of an asymptotic expansion is invoked.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter MeasureTheory
open scoped Topology Interval

def basePrimitive (R : ℝ) (j : ℝ→ℂ) (r : ℝ) := ∫ x in R+1..r,j x
def anchoredPrimitive (R : ℝ) (j : ℝ→ℂ) (r : ℝ) := basePrimitive R j r-limUnder atTop (basePrimitive R j)

lemma basePrimitive_jet {R : ℝ} {j : ℝ→ℂ} (C : ContinuousOn j (Ioi R)) {r : ℝ} (e : R<r) :
    HasDerivAt (basePrimitive R j) (j r) r := by
  apply intervalIntegral.integral_hasDerivAt_right _ _ (C.continuousAt (Ioi_mem_nhds e))
  · apply (C.mono ?_).intervalIntegrable
    intro t h;exact (lt_min (lt_add_one _) e).trans_le h.1
  · exact ⟨Ioi R,Ioi_mem_nhds e,C.aestronglyMeasurable measurableSet_Ioi⟩

lemma tail_envelope {j : ℝ→ℂ} {r K : ℝ} (rp : 0<r) (H : ‖(r:ℂ)^2*j r‖≤K) :
    ‖j r‖≤K*r^(-1-(1:ℝ)) := by
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at H
  rw [show (-1-(1:ℝ))= -2 by norm_num,Real.rpow_neg rp.le,Real.rpow_two,←div_eq_mul_inv]
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  simpa only [mul_comm] using H

theorem anchored_primitive_limit {R : ℝ} {j : ℝ→ℂ} {L : ℂ} (C : ContinuousOn j (Ioi R))
    (T : Tendsto (fun r : ℝ=>(r:ℂ)^2*j r) atTop (𝓝 L)) :
    Tendsto (anchoredPrimitive R j) atTop (𝓝 0) ∧
    (∀r,R<r → HasDerivAt (anchoredPrimitive R j) (j r) r) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*anchoredPrimitive R j r) atTop (𝓝 (-L)) := by
  let P:=anchoredPrimitive R j
  obtain ⟨d,B⟩:=eventually_atTop.mp (T.norm.eventually (Iio_mem_nhds (lt_add_one ‖L‖)))
  let c:=max (max d 1) (R+1)
  have dc:d≤c:=(le_max_left ..).trans (le_max_left ..)
  have rc:R<c:=(lt_add_one _).trans_le (le_max_right ..)
  have cp:0<c:=zero_lt_one.trans_le ((le_max_right ..).trans (le_max_left ..))
  have Q:=terminal_power cp (show 0≤‖L‖+1 by positivity) zero_lt_one
    (fun t h=>basePrimitive_jet C (rc.trans_le h)) (fun t h=>tail_envelope (cp.trans_le h) (B t (dc.trans h)).le)
  have PL:Tendsto P atTop (𝓝 0):=by
    change Tendsto (fun x=>basePrimitive R j x-limUnder atTop (basePrimitive R j)) atTop (𝓝 0)
    simpa only [sub_self] using Q.1.sub_const (limUnder atTop (basePrimitive R j))
  have PJ (t : ℝ) (h : R<t) : HasDerivAt P (j t) t:=(basePrimitive_jet C h).sub_const _
  refine ⟨PL,PJ,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  have err:=Metric.tendsto_nhds.mp T (ε/2) (by positivity)
  obtain ⟨s,es⟩:=eventually_atTop.mp err
  let b:=max s c
  have cb:c≤b:=le_max_right ..
  have bp:=cp.trans_le cb
  let N:=fun t : ℝ=>P t+L/(t:ℂ)
  let w:=fun t : ℝ=>j t-L/(t:ℂ)^2
  have J (t : ℝ) (h : b≤t) : HasDerivAt N (w t) t:=by
    have tp:=bp.trans_le h
    have x:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 t:=by simpa using (hasDerivAt_id' t).ofReal_comp
    apply ((PJ t (rc.trans_le (cb.trans h))).fun_add ((hasDerivAt_const t L).fun_div x (Complex.ofReal_ne_zero.mpr tp.ne'))).congr_deriv
    dsimp only [w];ring
  have cap (t : ℝ) (h : b≤t) : ‖w t‖≤ε/2*t^(-1-(1:ℝ)):=by
    apply tail_envelope (bp.trans_le h)
    have p:=es t ((le_max_left ..).trans h)
    rw [dist_eq_norm] at p
    have eq:(t:ℂ)^2*w t=(t:ℂ)^2*j t-L:=by
      dsimp [w];field_simp [Complex.ofReal_ne_zero.mpr (bp.trans_le h).ne'] <;> ring
    rw [eq];exact p.le
  have Tn:=terminal_power bp (show 0≤ε/2 by positivity) zero_lt_one J cap
  have z:Tendsto N atTop (𝓝 0):=by
    have inv:=((Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_mul L
    simpa only [N,div_eq_mul_inv,Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero,mul_zero,add_zero] using PL.add inv
  have ln:limUnder atTop N=0:=tendsto_nhds_unique Tn.1 z
  filter_upwards [eventually_ge_atTop b] with t h
  have p:=bp.trans_le h
  have hn:=Tn.2.1 t h
  simp only [ln,sub_zero,div_one,Real.rpow_one] at hn
  rw [dist_eq_norm,sub_neg_eq_add]
  have eq:(t:ℂ)*P t+L=(t:ℂ)*N t:=by dsimp [N];field_simp [Complex.ofReal_ne_zero.mpr p.ne'] <;> ring
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  calc
    _ ≤ t*((ε/2)/t):=mul_le_mul_of_nonneg_left hn p.le
    _ = ε/2:=by field_simp [p.ne']
    _ < ε:=by linarith

theorem anchored_primitive_unique {R : ℝ} {j p q : ℝ→ℂ}
    (P : ∀r,R<r → HasDerivAt p (j r) r) (Q : ∀r,R<r → HasDerivAt q (j r) r)
    (U : Tendsto p atTop (𝓝 0)) (V : Tendsto q atTop (𝓝 0)) :
    EqOn p q (Ioi R) := by
  have h (r : ℝ) (e : r∈Ioi R) :HasDerivAt (fun t=>p t-q t) 0 r:=by
    simpa only [sub_self] using (P r e).fun_sub (Q r e)
  obtain ⟨k,K⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r e=>(h r e).differentiableAt.differentiableWithinAt) (fun r e=>(h r e).deriv)
  have Y:=((tendsto_const_nhds (x:=k) (f:=atTop)).congr' (show (fun _ : ℝ=>k)=ᶠ[atTop](fun t=>p t-q t) by
    filter_upwards [eventually_gt_atTop R] with r e using (K r e).symm))
  have k0:k=0:=tendsto_nhds_unique Y (by simpa only [sub_zero] using U.sub V)
  exact fun r e=>sub_eq_zero.mp ((K r e).trans k0)

#print axioms anchored_primitive_limit
#print axioms anchored_primitive_unique
end AdS4CFT3.Scalar.Thermal.Polar.UV
