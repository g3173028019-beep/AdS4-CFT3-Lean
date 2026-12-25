import AdS4CFT3.ThermofieldHRTTubeOffset

/-!
# The Hartman–Maldacena growth rate and its CFT₃ normalization

The connected, real Lorentzian half-space saddle has renormalized
area/time tending to v_E after the UV cutoff has been removed. In
physical units the *two*-sided entropy per equal future boundary
time grows at 2 s_thermal L_y v_E. With t=t_L+t_R the corresponding
coefficient is s_thermal L_y v_E. v_E is identified with the
independently obtained membrane tension and is below the shock speed.
These are statements about the connected homogeneous classical saddle,
not a universal finite-G entropy or a classification of other fillings.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT
open AdS4CFT3.VaidyaMembrane AdS4CFT3.VaidyaMembrane.Charged

theorem regulated_removed_rate {α : ℝ} (A : 0≤α) (S : α<3) :
    Tendsto (fun r=>physicalArea α r/physicalTime α r) (𝓝[<] (maxDepth α)) (𝓝 (vEnt α)) := by
  have T:=physical_time_late A S
  have K:=(subtracted_tube_limit A S).mul (tendsto_inv_atTop_zero.comp T)
  rw [mul_zero] at K
  have F:=(turn_energy_limit A S).add K
  rw [add_zero] at F
  apply F.congr'
  filter_upwards [T.eventually_gt_atTop (0:ℝ)] with r H
  change turnEnergy α r+(physicalArea α r-turnEnergy α r*physicalTime α r)*(physicalTime α r)⁻¹=_
  field_simp [H.ne'] <;> ring

def tempEntropyDensity (L G zh : ℝ) := L^2/(4*G*zh^2)
def entropyTFD (L G zh Ly α r : ℝ) := L^2*Ly/(2*G*zh)*physicalArea α r
def timeEach (zh α r : ℝ) := zh*physicalTime α r
def timeSum (zh α r : ℝ) := 2*timeEach zh α r

theorem thermal_horizon_density (α : ℝ) :
    sqrt (rnInner α 1 (vector 0 1 0 0) (vector 0 1 0 0)*rnInner α 1 (vector 0 0 1 0) (vector 0 0 1 0)-
      rnInner α 1 (vector 0 1 0 0) (vector 0 0 1 0)^2)=1 := by simp [rnInner,vector]

theorem two_sided_rate {α : ℝ} (A : 0≤α) (S : α<3) (L G zh Ly : ℝ) :
    Tendsto (fun r=>entropyTFD L G zh Ly α r/timeEach zh α r) (𝓝[<] (maxDepth α))
      (𝓝 (2*tempEntropyDensity L G zh*Ly*vEnt α)) := by
  have K:=(regulated_removed_rate A S).const_mul (2*tempEntropyDensity L G zh*Ly)
  apply K.congr
  intro r; unfold tempEntropyDensity entropyTFD timeEach
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  simp only [mul_inv_rev,inv_pow]; ring

theorem summed_time_rate {α : ℝ} (A : 0≤α) (S : α<3) (L G zh Ly : ℝ) :
    Tendsto (fun r=>entropyTFD L G zh Ly α r/timeSum zh α r) (𝓝[<] (maxDepth α))
      (𝓝 (tempEntropyDensity L G zh*Ly*vEnt α)) := by
  have K:=(two_sided_rate A S L G zh Ly).div_const 2
  rw [show 2*tempEntropyDensity L G zh*Ly*vEnt α/2=tempEntropyDensity L G zh*Ly*vEnt α by ring] at K
  apply K.congr; intro r; unfold timeSum; ring

theorem neutral_magnitude : vEnt 0=sqrt 3/(AdS4CFT3.VaidyaGeometry.trappingRadius 4)^2 ∧ vEnt 0^6=27/256 := by
  have H : vEnt 0=entanglementSpeed := by
    unfold vEnt tension critical entanglementSpeed membraneTension criticalDepth
    norm_num only [zero_pow (by decide : 2≠0),sub_zero,add_zero,mul_one,div_one]
    exact neutral_limit _ _
  rw [H]; exact neutral_vE

theorem hierarchy_at_fixed_charge {α : ℝ} (A : 0≤α) (S : α<3) :
    0<vEnt α ∧ vEnt α<vShock α ∧ vShock α=sqrt (3-α)/2 :=
  ⟨(strict_speed_hierarchy A S).1,(strict_speed_hierarchy A S).2,shock_speed_formula S⟩

#print axioms regulated_removed_rate
#print axioms two_sided_rate
#print axioms hierarchy_at_fixed_charge
end AdS4CFT3.ThermofieldHRT
