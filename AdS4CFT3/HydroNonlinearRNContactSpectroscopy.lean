import AdS4CFT3.HydroNonlinearRNMeasuredEntropyAtoms

/-!
# A pressure-invisible contact remains visible in charge and temperature

Two arbitrary charged reservoirs at the same pressure can differ
thermally. Their isobaric collision preserves the ordering of charge
tags through the shocks. Consequently spectra on opposite sides of
the resultant *pressure-matched* contact show exactly ordered
temperatures and number densities, even though its normal energy,
carrier and area fluxes all balance.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

theorem isobar_order {Q r P R : ℝ} (qp : 0<Q) (rp : 0<r) (pp : 0<P) (Rp : 0<R) (Hot : P^2<3)
    (eq : RN.pressure Q r=RN.pressure P R) (ord : Q<P) :
    R<r ∧ RN.horizonTemp P R<RN.horizonTemp Q r ∧ RN.numberDensity Q r<RN.numberDensity P R := by
  have sq:Q^2<P^2 := (sq_lt_sq₀ qp.le pp.le).mpr ord
  have radius:R<r := by
    by_contra! le
    have c:(1+Q^2)*r^3<(1+P^2)*r^3 := mul_lt_mul_of_pos_right (by linarith) (pow_pos rp _)
    have d:(1+P^2)*r^3≤(1+P^2)*R^3 := by gcongr
    exact (ne_of_lt (c.trans_le d)) eq
  have T:RN.horizonTemp P R<RN.horizonTemp Q r := by
    unfold RN.horizonTemp; rw [div_lt_div_iff_of_pos_right (by positivity)]
    exact (mul_lt_mul_of_pos_right radius (sub_pos.mpr Hot)).trans (mul_lt_mul_of_pos_left (by linarith) rp)
  have p0:0<RN.pressure P R := by unfold RN.pressure; positivity
  have bound:=composition_strict (hot_mem qp (sq.trans Hot)) (hot_mem pp Hot) ord
  rw [←eos_composition rp Q,←eos_composition Rp P,eq,div_lt_div_iff_of_pos_right (pow_pos p0 4)] at bound
  have nq:0<RN.numberDensity Q r := by unfold RN.numberDensity; positivity
  have np:0<RN.numberDensity P R := by unfold RN.numberDensity; positivity
  exact ⟨radius,T,by by_contra! le; exact (not_lt.mpr (pow_le_pow_left₀ np.le le 6)) bound⟩

theorem spectral_contact_contrast {Q r X s u P R Y S K H : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (xp : 0<X) (sp : 0<s) (Hot : X^2<3) (up : 0<u) (kn : K≠0) (hn : H≠0)
    (ord : Q<X) (C : Collision Q r X s u P R Y S) :
    let L:=dimensionalAxis C.left_rest.subextremal R K
    let D:=dimensionalAxis C.right_rest.subextremal S H
    pressureReading K L=pressureReading H D ∧ temperatureReading H D<temperatureReading K L ∧
      densityReading K L<densityReading H D := by
  have q:=(charge_memory qp rp hot up xp sp Hot C).2.mpr ord
  have A:=C.left_rest; have B:=C.right_rest
  obtain ⟨_,t,n⟩:=isobar_order A.positive_charge A.positive_radius B.positive_charge B.positive_radius
    B.subextremal C.equal_pressure q
  obtain ⟨lp,ln⟩:=one_point_readback A.positive_charge A.positive_radius A.subextremal kn
  obtain ⟨rp,rn⟩:=one_point_readback B.positive_charge B.positive_radius B.subextremal hn
  dsimp only; rw [lp,rp,ln,rn,temperature_readback A.positive_charge A.positive_radius A.subextremal kn,
    temperature_readback B.positive_charge B.positive_radius B.subextremal hn]
  exact ⟨C.equal_pressure,t,n⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
