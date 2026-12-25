import AdS4CFT3.ThermalHairPolarMellinMetricLimits

/-! # Select one true common reference slab with strict normal margins

At a closed-causal frequency both actual indicial roots
are admissible. Shrink the actual regular coefficient
paths to one-quarter of the reference indicial real
parts, leaving a strict half-variation margin. Then use
the original true coupled horizon smallness argument,
whose constant is the actual normal inverse cap, to
choose a single shorter reference slab. The actual
Mellin inverse for each row satisfies its true reference
representation and the actual horizon operator is
strictly contractive on that very same slab.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b k:ℝ} {d s:ℝ→ℝ}

theorem actual_joint_reference_short_slab (G:HorizonMetric R b k d s) (H:MatterChart (Icc R b))
    {γ lam z:ℂ} (hz:0≤z.re)
    (n:∀x,schur H.toChart γ lam z x≠0) (sh:H.speed ⟨R,⟨le_rfl,G.interval.le⟩⟩=0):
    ∃t:ℝ,∃rt:R<t,∃tb:t≤b,
      let K:=G.cut rt tb
      ‖(K.kg z).variation‖<(K.kg z).index.re/2∧
      ‖(K.longitudinal z).variation‖<(K.longitudinal z).index.re/2∧
      ‖horizonOperator (restrictChart tb H) (integralOp rt.le)
        (fun _=>perturbedMellin (K.kg z) ((K.indices_admissible hz).1))
        (fun _=>perturbedMellin (K.longitudinal z) ((K.indices_admissible hz).2)) γ lam z‖<1:=by
  obtain ⟨p,q⟩:=G.indices_admissible hz
  let F:Bool→SlabPath R b:=fun j=>if j then (G.kg z).variation else (G.longitudinal z).variation
  let ε:=min ((G.kg z).index.re/4) ((G.longitudinal z).index.re/4)
  have ep:0<ε:=lt_min (by positivity) (by positivity)
  obtain ⟨u,ru,ub,_,margin⟩:=common_small_tip G.interval F (fun j=>by cases j <;> exact SimpleReduction.variation_tip _) ep zero_lt_one
  let H':=restrictChart ub H
  have n':∀x,schur H'.toChart γ lam z x≠0:=fun x=>n (restrictPoint ub x)
  have sh':H'.speed ⟨R,⟨le_rfl,ru.le⟩⟩=0:=sh
  obtain ⟨t,rt,tu,small⟩:=true_center_contraction ru n' sh' (show 1≤G.inverseCap z from le_max_left ..)
  let tb:=tu.trans ub
  let K:=G.cut rt tb
  have hp:0<(K.kg z).index.re:=(K.indices_admissible hz).1
  have hq:0<(K.longitudinal z).index.re:=(K.indices_admissible hz).2
  have kg0:‖(K.kg z).variation‖≤(K.kg z).index.re/4:=by
    rw [G.cut_variations rt tb z |>.1]
    exact (restrict_bound tu (restrictPath ub (F true))).trans ((margin true).trans (min_le_left ..))
  have sh0:‖(K.longitudinal z).variation‖≤(K.longitudinal z).index.re/4:=by
    rw [G.cut_variations rt tb z |>.2]
    exact (restrict_bound tu (restrictPath ub (F false))).trans ((margin false).trans (min_le_right ..))
  have kg:‖(K.kg z).variation‖<(K.kg z).index.re/2:=kg0.trans_lt (by linarith)
  have sg:‖(K.longitudinal z).variation‖<(K.longitudinal z).index.re/2:=sh0.trans_lt (by linarith)
  let U:=perturbedMellin (K.kg z) hp
  let Y:=perturbedMellin (K.longitudinal z) hq
  have U0:=((K.kg z).reference_inverse hp kg.le).2
  have Y0:=((K.longitudinal z).reference_inverse hq sg.le).2
  have Ucap:‖U‖≤G.inverseCap z:=by
    apply U0.trans
    apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
    exact mul_le_mul_of_nonneg_left (by rw [G.cut_scales rt tb z |>.1];exact restrict_bound tb _) (div_nonneg (by norm_num) hp.le)
  have Ycap:‖Y‖≤G.inverseCap z:=by
    apply Y0.trans
    apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
    exact mul_le_mul_of_nonneg_left (by rw [G.cut_scales rt tb z |>.2];exact restrict_bound tb _) (div_nonneg (by norm_num) hq.le)
  exact ⟨t,rt,tb,kg,sg,small U Y Ucap Ycap⟩

#print axioms actual_joint_reference_short_slab
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
