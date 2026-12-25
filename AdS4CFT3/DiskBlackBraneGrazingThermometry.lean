import AdS4CFT3.DiskBlackBraneGrazingInverseCharge
import AdS4CFT3.DiskBlackBraneChargeLimits

/-!
# An inverse thermal observable from the deepest point of two RT disks

The first state-dependent coefficient in the boundary grazing limit is
the complete dimensionless response −m dA/dm. It is strictly decreasing
from zero to minus infinity. At known R every strictly negative measured
coefficient therefore determines one positive black-brane mass, not just
a small-temperature approximation. The same coefficient fixes the exact
radius derivative of the renormalized disk entropy.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def grazingResponse (m : ℝ) := shapeCharge m/3

theorem grazingResponse_from_geometry {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun ε=>(grazingDepth M R ε-sqrt (R*ε))/ε) (𝓝[>] (0:ℝ)) (𝓝 (grazingResponse (M*R^3))) := by
  have J := grazing_depth_subleading_charge hM hr
  have E : R^2*dimensionalShapeCharge M R=grazingResponse (M*R^3) := by
    unfold dimensionalShapeCharge grazingResponse; field_simp [hr.ne']
  rwa [E] at J

theorem grazingResponse_uv (m : ℝ) : grazingResponse m= -(ultravioletResponse m)/3 := by
  simp [grazingResponse,shapeCharge,ultravioletResponse]

theorem grazingResponse_mass_first_law {m : ℝ} (hm : 0<m) : grazingResponse m= -(m*deriv onShellArea m) := by
  rw [grazingResponse_uv,uv_response_eq hm]; ring

theorem grazingResponse_entropy_radius {M R L G : ℝ} (hM : 0<M) (hr : 0<R) :
    3*(2*π*L^2/(4*G))*grazingResponse (M*R^3) = -R*deriv (fun r=>onShellEntropy L G (M*r^3)) R := by
  have E := mul_pos hM (pow_pos hr 3)
  rw [grazingResponse_mass_first_law E,(onShellArea_mass_deriv E).deriv,(disk_radius_first_law hM hr).deriv]
  ring

theorem grazingResponse_negative {m : ℝ} (hm : 0<m) : grazingResponse m<0 := by
  rw [grazingResponse_mass_first_law hm]
  exact neg_neg_of_pos (mul_pos hm (onShellArea_mass_positive hm))

theorem grazingResponse_strictAnti : StrictAntiOn grazingResponse (Ioi 0) := by
  intro a ha b hb ab
  rw [grazingResponse_uv,grazingResponse_uv,←logResponse_at_mass ha,←logResponse_at_mass hb]
  have l := logResponse_strictMono (div_lt_div_of_pos_right (strictMonoOn_log ha hb ab) (show (0:ℝ)<3 by norm_num))
  linarith

theorem grazingResponse_cold : Tendsto (fun m=>grazingResponse m/m) (𝓝[>] (0:ℝ)) (𝓝 (-(1/8:ℝ))) := by
  have H := cold_uv_response.neg.div_const 3
  norm_num at H
  apply H.congr'; apply Eventually.of_forall; intro m
  change -(ultravioletResponse m/m)/3=grazingResponse m/m; rw [grazingResponse_uv]; ring

theorem grazingResponse_hot : Tendsto (fun m=>grazingResponse m/m^(2/3:ℝ)) atTop (𝓝 (-(1/3:ℝ))) := by
  have H := hot_uv_response.neg.div_const 3
  rw [neg_div] at H
  apply H.congr'; apply Eventually.of_forall; intro m
  change -(ultravioletResponse m/m^(2/3:ℝ))/3=grazingResponse m/m^(2/3:ℝ); rw [grazingResponse_uv]; ring

theorem logResponse_cold_zero : Tendsto logResponse atBot (𝓝 0) := by
  have E := expMass_cold.mono_right nhdsWithin_le_nhds
  have H := cold_log_charge.mul E
  rw [mul_zero] at H
  exact H.congr (fun x=>div_mul_cancel₀ _ (expMass_pos x).ne')

theorem logResponse_hot_unbounded : Tendsto logResponse atTop atTop := by
  have E : Tendsto (fun x:ℝ=>exp (2*x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have H := hot_log_charge.pos_mul_atTop zero_lt_one E
  exact H.congr (fun x=>div_mul_cancel₀ _ (exp_pos _).ne')

theorem grazingResponse_inverse_exists_unique {c : ℝ} (hc : c<0) :
    ∃! m,0<m ∧ grazingResponse m=c := by
  let k := -3*c
  have kp : 0<k := by dsimp [k]; linarith
  obtain ⟨a,L⟩ := (logResponse_cold_zero.eventually_lt_const kp).exists
  obtain ⟨b,H⟩ := (logResponse_hot_unbounded.eventually_gt_atTop k).exists
  have ab := logResponse_strictMono.lt_iff_lt.mp (L.trans H)
  obtain ⟨x,_,e⟩ := intermediate_value_Icc ab.le logResponse_continuous.continuousOn (show k∈Icc (logResponse a) (logResponse b) from ⟨L.le,H.le⟩)
  have gc : grazingResponse (expMass x)=c := by
    rw [grazingResponse_uv]
    change -logResponse x/3=c
    rw [e]; dsimp [k]; ring
  refine ⟨expMass x,⟨expMass_pos x,gc⟩,?_⟩
  intro m p
  exact grazingResponse_strictAnti.injOn p.1 (expMass_pos x) (p.2.trans gc.symm)

theorem physical_mass_from_grazing {R c : ℝ} (hr : 0<R) (hc : c<0) :
    ∃! M,0<M ∧ Tendsto (fun ε=>(grazingDepth M R ε-sqrt (R*ε))/ε) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  obtain ⟨m,⟨mp,e⟩,uniq⟩ := grazingResponse_inverse_exists_unique hc
  have Rp := pow_pos hr 3
  have pp := div_pos mp Rp
  refine ⟨m/R^3,⟨pp,?_⟩,?_⟩
  · simpa only [div_mul_cancel₀ m Rp.ne',e] using grazingResponse_from_geometry pp.le hr
  · rintro M ⟨P,T⟩
    have x := tendsto_nhds_unique (grazingResponse_from_geometry P.le hr) T
    exact (eq_div_iff Rp.ne').mpr (uniq (M*R^3) ⟨mul_pos P Rp,x⟩)

#print axioms physical_mass_from_grazing
#print axioms grazingResponse_entropy_radius
end AdS4CFT3.DiskThermal.BlackBrane
