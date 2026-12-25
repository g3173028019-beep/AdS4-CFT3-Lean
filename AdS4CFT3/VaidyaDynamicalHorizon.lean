import AdS4CFT3.VaidyaNullCongruence

/-!
# Future outer marginally trapped plane and its dynamical first law

For positive mass the unique positive zero of the outgoing expansion
is r_A(v)=m(v)^(1/3), while the ingoing expansion is negative there.
The world tube is spacelike for positive influx and null when the
influx vanishes. The exact balance T_A s'_A=ε' uses the local trapping
horizon surface gravity; none of these statements identifies a global
event horizon from time-local data.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.VaidyaGeometry
open Axis

def trappingRadius (m : ℝ) := m^((3:ℝ)⁻¹)
def areaEntropy (L G r : ℝ) := (L*r)^2/(4*G)
def localTemperature (m r : ℝ) := nonaffinity m r/(2*π)
def tubeTangent (speed : ℝ) : Axis→ℝ | time=>1 | radial=>speed | _=>0

theorem positive_radius {m : ℝ} (M : 0<m) : 0<trappingRadius m := rpow_pos_of_pos M _

theorem radius_cubed {m : ℝ} (M : 0≤m) : (trappingRadius m)^3=m :=
  rpow_inv_natCast_pow (n:=3) M (by norm_num)

theorem unique_marginal_radius {m r : ℝ} (M : 0<m) (R : 0<r) :
    thetaPlus m r=0 ↔ r=trappingRadius m := by
  rw [(expansion_sign R m).2.1]
  constructor
  · intro h; have eq := h.trans (radius_cubed M.le).symm
    rcases lt_trichotomy r (trappingRadius m) with l|e|g
    · exact False.elim ((pow_lt_pow_left₀ l R.le (by norm_num : (3:ℕ)≠0)).ne eq)
    · exact e
    · exact False.elim ((pow_lt_pow_left₀ g (positive_radius M).le (by norm_num : (3:ℕ)≠0)).ne eq.symm)
  · intro h; rw [h,radius_cubed M.le]

theorem horizon_lapse {m : ℝ} (M : 0<m) : lapse m (trappingRadius m)=0 := by
  have p := positive_radius M; have eq := radius_cubed M.le
  unfold lapse; field_simp [p.ne']; linarith only [eq]

theorem positive_outer_horizon {m : ℝ} (M : 0<m) :
    thetaPlus m (trappingRadius m)=0 ∧ thetaMinus (trappingRadius m)<0 ∧
      0<nonaffinity m (trappingRadius m) := by
  have r := positive_radius M
  refine ⟨(unique_marginal_radius M r).mpr rfl,div_neg_of_neg_of_pos (by norm_num) r,?_⟩
  unfold nonaffinity lapseR; positivity

theorem horizon_temperature {m : ℝ} (M : 0<m) :
    localTemperature m (trappingRadius m)=3*trappingRadius m/(4*π) := by
  have r := positive_radius M
  unfold localTemperature nonaffinity lapseR; field_simp [r.ne',pi_ne_zero]
  nlinarith only [radius_cubed M.le]

theorem radius_velocity {m : ℝ→ℝ} {v d : ℝ} (M : 0<m v) (D : HasDerivAt m d v) :
    HasDerivAt (fun w=>trappingRadius (m w)) (d/(3*(trappingRadius (m v))^2)) v := by
  obtain ⟨u,U⟩ : ∃u,HasDerivAt (fun w=>trappingRadius (m w)) u v :=
    ⟨_,D.rpow_const (p:=((3:ℝ)⁻¹)) (Or.inl M.ne')⟩
  have Q : m=ᶠ[𝓝 v] (fun w=>trappingRadius (m w)^3) := by
    filter_upwards [D.continuousAt.eventually (Ioi_mem_nhds M)] with w (V : 0<m w)
    exact (radius_cubed V.le).symm
  have Vel : 3*trappingRadius (m v)^2*u=d := by convert ((U.pow 3).congr_of_eventuallyEq Q).unique D using 1 <;> norm_num
  apply U.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 (positive_radius M).ne'))).mpr
  linarith only [Vel]

theorem tube_signature {m : ℝ} (M : 0<m) (d : ℝ) :
    pair (metric (lapse m (trappingRadius m)) (trappingRadius m))
      (tubeTangent (d/(3*trappingRadius m^2))) (tubeTangent (d/(3*trappingRadius m^2)))=
      2*d/(3*trappingRadius m^2) := by
  rw [horizon_lapse M]; simp [pair,contract,metric,tubeTangent]; ring

theorem trapped_tube_grows {m : ℝ} (M : 0<m) {d : ℝ} (P : 0<d) :
    0<pair (metric (lapse m (trappingRadius m)) (trappingRadius m))
      (tubeTangent (d/(3*trappingRadius m^2))) (tubeTangent (d/(3*trappingRadius m^2))) := by
  rw [tube_signature M]; have p := positive_radius M; positivity

theorem entropy_velocity (L G : ℝ) {m : ℝ→ℝ} {v d : ℝ} (M : 0<m v) (D : HasDerivAt m d v) :
    HasDerivAt (fun w=>areaEntropy L G (trappingRadius (m w))) (L^2*d/(6*G*trappingRadius (m v))) v := by
  have V := radius_velocity M D
  apply (((V.const_mul L).pow 2).div_const (4*G)).congr_deriv
  have p := positive_radius M; field_simp [p.ne']; ring

theorem dynamical_first_law (L G : ℝ) {m : ℝ→ℝ} {v d r : ℝ} (M : 0<m v) (D : HasDerivAt m d v) (R : r≠0) :
    localTemperature (m v) (trappingRadius (m v))*deriv (fun w=>areaEntropy L G (trappingRadius (m w))) v=
      incomingPower L G d r ∧ incomingPower L G d r=deriv (fun w=>cftDensity L G (m w)) v := by
  refine ⟨?_,(boundary_energy_balance L G D R).deriv.symm⟩
  rw [(entropy_velocity L G M D).deriv,horizon_temperature M,conserved_radial_power L G d R]
  unfold cftDensity; have p := positive_radius M; field_simp [p.ne',pi_ne_zero]; ring

#print axioms radius_velocity
#print axioms dynamical_first_law
end AdS4CFT3.VaidyaGeometry
