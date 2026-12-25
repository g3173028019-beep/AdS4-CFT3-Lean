import AdS4CFT3.TwistedABJMActualGlobalRadialWorkKernel
import AdS4CFT3.TwistedABJMQuantitativeRadialEdge
/-! Exact all-phase original matter force. For large-side ratios, all
four common log-radius terms cancel in the actual two-plus/two-minus
logarithm after literal reciprocal letter normalization. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem actual_global_radial_edge_real_bound (Y:Flavors)(r:ℂ)(U:∀a,‖Y a‖=1)(nr:r≠0)
    (R:regular Y r)(T:Real.log ‖r‖≠0):
    |(actualAllPhaseEdgeLog Y r).re|≤4/(Real.exp |Real.log ‖r‖|-1):=by
  let t:=Real.log ‖r‖
  let u:=|t|
  let z(a:Fin 4):ℂ:=normalizedLetter Y r a
  let M:=1/(Real.exp u-1)
  have p:0<‖r‖:=norm_pos_iff.mpr nr
  have up:0<u:=abs_pos.mpr T
  have mod(a:Fin 4):‖z a‖=‖r‖:=normalizedLetter_unit_modulus Y r U a
  have nz(a:Fin 4):z a≠0:=norm_ne_zero_iff.mp ((mod a).trans_ne p.ne')
  have ny:∀a,Y a≠0:=fun a=>norm_ne_zero_iff.mp (by rw [U a];norm_num)
  have safe(a:Fin 4):1-z a≠0:=actual_normalized_matter_factor_nonzero Y r ny R a
  have target (q:Fin 4→ℝ)(H:∀a,|q a|≤M):|q 2+q 3-q 0-q 1|≤4/(Real.exp u-1):=by
    have E:=four_signed_abs_bound (q 2) (q 3) (q 0) (q 1) M (H 2) (H 3) (H 0) (H 1)
    dsimp [M] at E
    convert E using 1 <;>ring
  by_cases tn:t<0
  · let q(a:Fin 4):ℝ:=Real.log ‖1-z a‖
    have H(a:Fin 4):|q a|≤M:=by
      have A:‖z a‖=Real.exp (-u):=by rw [mod,show -u=t by dsimp [u];rw [abs_of_neg tn];ring];exact (Real.exp_log p).symm
      exact small_side_radial_log_norm _ up A
    unfold actualAllPhaseEdgeLog
    simp only [Complex.add_re,Complex.sub_re,Complex.log_re]
    exact target q H
  · have tp:0<t:=lt_of_le_of_ne (le_of_not_gt tn) (Ne.symm T)
    let q(a:Fin 4):ℝ:=Real.log ‖1-(z a)⁻¹‖
    have H(a:Fin 4):|q a|≤M:=by
      have A:‖(z a)⁻¹‖=Real.exp (-u):=by
        rw [norm_inv,mod,Real.exp_neg,show u=t by exact abs_of_pos tp,Real.exp_log p]
      exact small_side_radial_log_norm _ up A
    have eq(a:Fin 4):Real.log ‖normalizedMatterFactor Y r a‖=t+q a:=by
      change Real.log ‖1-z a‖=t+Real.log ‖1-(z a)⁻¹‖
      rw [reciprocal_normalized_log_norm _ (nz a) (safe a),mod]
    unfold actualAllPhaseEdgeLog
    simp only [Complex.add_re,Complex.sub_re,Complex.log_re,eq]
    rw [show t+q 2+(t+q 3)-(t+q 0)-(t+q 1)=q 2+q 3-q 0-q 1 by ring]
    exact target q H

theorem actual_global_radial_edge_work (Y:Flavors)(r:ℂ)(U:∀a,‖Y a‖=1)(nr:r≠0)(R:regular Y r):
    |(Real.log ‖r‖)*(actualAllPhaseEdgeLog Y r).re|≤4*actualGlobalRadialWorkKernel |Real.log ‖r‖|:=by
  by_cases H:Real.log ‖r‖=0
  · simp [H,actualGlobalRadialWorkKernel]
  · rw [abs_mul,actualGlobalRadialWorkKernel,if_neg (abs_ne_zero.mpr H)]
    calc
      _≤|Real.log ‖r‖| * (4/(Real.exp |Real.log ‖r‖|-1)):=
        mul_le_mul_of_nonneg_left (actual_global_radial_edge_real_bound Y r U nr R H) (abs_nonneg _)
      _=_:=by ring

#print axioms actual_global_radial_edge_work
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
