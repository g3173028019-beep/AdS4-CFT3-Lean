import AdS4CFT3.ThermalHairPolarActualJointReferenceSlab
import AdS4CFT3.ThermalHairPolarMellinBackreaction

/-! # The genuine canonical horizon admits the needed reference slab

For the actual KG/Einstein horizon limits and a compact
positive harmonic, the true Schur determinant is nonzero
at the physical tip on the closed causal frequency plane.
Shrink to an actual nonsingular chart, and then choose
the same shorter genuine reference slab with strict
normal margins and true coupled contraction. This
justifies the physical small slab premises of the joint
normalized incoming construction, including z=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {R b k d₀ p₀ p₁ l B₀ U₀:ℝ} {d s p pot mass:ℝ→ℝ}

theorem actual_canonical_joint_reference_slab
    (H:HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot mass) (G:HorizonMetric R b k d s)
    {γ lam:ℝ} (lp:0<lam) {z:ℂ} (hz:0≤z.re):
    ∃t:ℝ,∃rt:R<t,∃tb:t≤b,
      let K:=G.cut rt tb
      let C:=restrictChart tb (canonicalSlab H G)
      (∀x,schur C.toChart γ lam z x≠0)∧
      ‖(K.kg z).variation‖<(K.kg z).index.re/2∧
      ‖(K.longitudinal z).variation‖<(K.longitudinal z).index.re/2∧
      ‖horizonOperator C (integralOp rt.le)
        (fun _=>perturbedMellin (K.kg z) ((K.indices_admissible hz).1))
        (fun _=>perturbedMellin (K.longitudinal z) ((K.indices_admissible hz).2)) γ lam z‖<1:=by
  let C:=canonicalSlab H G
  have s0:C.speed (horizonPoint G.interval.le)=0:=G.speedTip
  have z0:C.redshift (horizonPoint G.interval.le)=(k:ℂ):=by
    change G.speedPrime _+G.speed _*G.densitySlope _=(k:ℂ)
    unfold horizonPoint
    rw [G.primeTip,G.speedTip,zero_mul,add_zero]
  have N:=true_schur_horizon H.radius H.gravity H.lapseTipPos lp hz C G.interval.le γ
    rfl (realClosed_tip H.lapseTip H.lapseCont) s0 z0
  obtain ⟨u,ru,ub,U⟩:=shrink_nonzero G.interval N
  let C':=restrictChart ub C
  let G':=G.cut ru ub
  have n':∀x,schur C'.toChart γ lam z x≠0:=U
  have sh':C'.speed (horizonPoint G'.interval.le)=0:=s0
  obtain ⟨t,rt,tu,kg,shift,small⟩:=actual_joint_reference_short_slab G' C' hz n' sh'
  let tb:=tu.trans ub
  refine ⟨t,rt,tb,?_,kg,shift,small⟩
  exact fun x=>n' (restrictPoint tu x)

#print axioms actual_canonical_joint_reference_slab
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
