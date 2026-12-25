import AdS4CFT3.HydroSpectralGlobalRNShortTime

/-!
# Uniform hydrodynamic relaxation does not determine a short-time derivative

The exact metric-metric slope is of order q⁴. Extending the three resolved
hydrodynamic packets to all frequencies predicts a slope of order q²,
even though their summed cosine transform is uniformly correct in
absolute value over the entire time axis as q tends to zero. In the
mixed channel the latter extension even predicts a spurious cusp.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def envelopeCoefficient (a ν : ℝ) (u v : Source) :=
  centralVertex a u v+2*RN.soundWidth a*acousticResidue a ν u v

theorem envelope_right_deriv {a ν c q : ℝ} (ap : 0<a) (u v : Source) :
    HasDerivWithinAt (timeEnvelope a ν c u v q) (-Real.pi*q^2*envelopeCoefficient a ν u v)
      (Ici 0) 0 := by
  let d:=RN.diffWidth a; let g:=RN.soundWidth a; let H:=centralVertex a u v; let A:=acousticResidue a ν u v
  let E (t:ℝ):=Real.pi*(H/d)*Real.exp ((-d*q^2)*t)+
    (2*Real.pi*A*Real.exp ((-g*q^2)*t))*Real.cos ((c*q)*t)
  have rn (k:ℝ) : HasDerivAt (fun t:ℝ=>k*t) k 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul k
  have h:=(((rn (-d*q^2)).exp.const_mul (Real.pi*(H/d))).add
    (((rn (-g*q^2)).exp.const_mul (2*Real.pi*A)).mul ((rn (c*q)).cos)))
  have e:HasDerivAt E (-Real.pi*q^2*envelopeCoefficient a ν u v) 0 := by
    apply h.congr_deriv
    simp only [mul_zero,Real.exp_zero,Real.cos_zero,Real.sin_zero,one_mul,mul_one,neg_zero,
      zero_mul,add_zero]
    change _= -Real.pi*q^2*(H+2*g*A)
    have z:d≠0 := (RN.diff_width_pos ap).ne'
    field_simp [z]; ring
  apply e.hasDerivWithinAt.congr_of_mem _ (by simp)
  intro t ht
  unfold timeEnvelope E
  rw [abs_of_nonneg ht]
  rw [mul_assoc (-d),mul_assoc (-g)]

theorem metric_envelope_coefficient {a ν : ℝ} (ap : 0<a) (vn : ν≠0) :
    envelopeCoefficient a ν metric metric=a/(16*ν^2) := by
  have p:1+a≠0 := by linarith
  unfold envelopeCoefficient centralVertex acousticResidue acousticCharge metric RN.soundWidth RN.soundWeight
  dsimp; field_simp [vn,p]; ring

theorem mixed_envelope_coefficient {a ν : ℝ} (ap : 0<a) (vn : ν≠0) :
    envelopeCoefficient a ν metric electricSource= -a/(6*ν*(1+a)) := by
  have p:1+a≠0 := by linarith
  unfold envelopeCoefficient centralVertex acousticResidue acousticCharge metric electricSource RN.soundWidth RN.soundWeight
  dsimp; field_simp [vn,p]; ring

/-- At every nonzero physical momentum the ratio of the true to the
three-packet initial right slope in the stress channel is exactly q². -/
theorem metric_slope_ratio {a ν c q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0) :
    let C:=kernelTime ha ν metric metric q; let M:=timeEnvelope a ν c metric metric q
    derivWithin C (Ici 0) 0/derivWithin M (Ici 0) 0=q^2 := by
  dsimp only
  rw [(measured_cusp ap ha vn qn metric metric).2.1.derivWithin (uniqueDiffWithinAt_Ici 0),
    (envelope_right_deriv ap metric metric).derivWithin (uniqueDiffWithinAt_Ici 0),metric_envelope_coefficient ap vn]
  simp [uvMatrix,metric]
  field_simp [ap.ne',vn,qn,Real.pi_ne_zero]

/-- The actual cross detector is differentiable with vanishing slope,
but the spectrally matched three-packet model has a nonzero right slope. -/
theorem mixed_spurious_cusp {a ν c q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0) :
    derivWithin (kernelTime ha ν metric electricSource q) (Ici 0) 0=0 ∧
      derivWithin (timeEnvelope a ν c metric electricSource q) (Ici 0) 0=
      Real.pi*a*q^2/(6*ν*(1+a)) ∧ Real.pi*a*q^2/(6*ν*(1+a))≠0 := by
  rw [(measured_cusp ap ha vn qn metric electricSource).2.1.derivWithin (uniqueDiffWithinAt_Ici 0),
    (envelope_right_deriv ap metric electricSource).derivWithin (uniqueDiffWithinAt_Ici 0),
    mixed_envelope_coefficient ap vn]
  have p:1+a≠0 := by linarith
  refine ⟨by simp [uvMatrix,metric,electricSource],by ring,?_⟩
  exact div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero ap.ne') (pow_ne_zero 2 qn))
    (mul_ne_zero (mul_ne_zero (by norm_num) vn) p)

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
