import AdS4CFT3.VaidyaMembraneRNDepth

/-!
# Low-temperature scrambling and entanglement speeds of RN–AdS₄

The neutral/charged saddle permits an exact nonsingular factorization
at extremality. In the horizon-normalized radial units δ=3−α,
v_E/δ→√6/12, whereas the independently computed horizon-front speed
is √δ/2, hence v_E/v_B→0. This is the classical holographic membrane
speed in the large-region limit, not an OTOC or a finite-size bound.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.VaidyaMembrane.Charged
open AdS4CFT3.VaidyaGeometry

def chi (α : ℝ) := trappingRadius ((1+α)/4)
def vEnt (α : ℝ) := tension α 0
def vShock (α : ℝ) := AdS4CFT3.Planar.Hor.kap α/AdS4CFT3.Planar.Hor.screening α
def regularRatio (x : ℝ) := sqrt (3*x^2+2*x+1)/(4*(1+x+x^2))

theorem chi_range {α : ℝ} (A : 0≤α) (S : α<3) : 0<chi α ∧ chi α<1 ∧ 4*chi α^3=1+α := by
  have x0 : 0<(1+α)/4 := by linarith only [A]
  have p : 0<chi α := positive_radius x0
  have Q : chi α^3=(1+α)/4 := radius_cubed x0.le
  refine ⟨p,?_,by linarith only [Q]⟩
  by_contra H; have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (le_of_not_gt H) 3
  norm_num at z; linarith only [Q,z,S]

theorem inverse_waist {α : ℝ} (A : 0≤α) : critical α 0=(chi α)⁻¹ := by
  unfold critical chi trappingRadius
  have e : 4*(1-(0:ℝ)^2)/(1+α)=((1+α)/4)⁻¹ := by rw [inv_div]; norm_num
  rw [e,inv_rpow (show 0≤(1+α)/4 by positivity)]

theorem entanglement_factorization {α : ℝ} (A : 0≤α) (S : α<3) :
    vEnt α=(1-chi α)*sqrt (3*chi α^2+2*chi α+1) := by
  obtain ⟨p,b,Q⟩ := chi_range A S
  have H := (charged_speed_sq (critical_spacelike A (by norm_num : (0:ℝ)^2<1))).trans (attained_squared_value A (by norm_num : (0:ℝ)^2<1))
  change vEnt α^2=_ at H; rw [inverse_waist A] at H
  have J : vEnt α^2=(1-chi α)^2*(3*chi α^2+2*chi α+1) := by
    rw [H]; field_simp [p.ne']; linear_combination (norm:=ring_nf) (4-3*chi α)*Q
  have W : 0≤3*chi α^2+2*chi α+1 := by positivity
  have left : 0≤vEnt α := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  have right : 0≤(1-chi α)*sqrt (3*chi α^2+2*chi α+1) := mul_nonneg (sub_nonneg.mpr b.le) (sqrt_nonneg _)
  apply (sq_eq_sq₀ left right).mp
  rw [mul_pow,sq_sqrt W,J]

theorem shock_speed_formula {α : ℝ} (S : α<3) : vShock α=sqrt (3-α)/2 := by
  unfold vShock AdS4CFT3.Planar.Hor.kap AdS4CFT3.Planar.Hor.screening
  have p := sqrt_pos.mpr (sub_pos.mpr S)
  field_simp [p.ne']; nlinarith only [sq_sqrt (sub_nonneg.mpr S.le)]

theorem strict_speed_hierarchy {α : ℝ} (A : 0≤α) (S : α<3) : 0<vEnt α ∧ vEnt α<vShock α := by
  obtain ⟨p,b,Q⟩ := chi_range A S
  have E := entanglement_factorization A S; rw [E,shock_speed_formula S]
  have D : 0<1-chi α := sub_pos.mpr b
  have G : 0<3*chi α^2+2*chi α+1 := by positivity
  have gap : (sqrt (3-α)/2)^2-((1-chi α)*sqrt (3*chi α^2+2*chi α+1))^2=3*chi α^3*(1-chi α) := by
    rw [div_pow,sq_sqrt (sub_nonneg.mpr S.le),mul_pow,sq_sqrt G.le]; linear_combination (norm:=ring_nf) Q/4
  have J : 0<3*chi α^3*(1-chi α) := by positivity
  have K := mul_pos D (sqrt_pos.mpr G)
  refine ⟨K,?_⟩; nlinarith only [gap,J,K,sqrt_nonneg (3-α)]

theorem ratio_exact {α : ℝ} (A : 0≤α) (S : α<3) : vEnt α/(3-α)=regularRatio (chi α) := by
  obtain ⟨p,b,Q⟩ := chi_range A S
  have eq : 3-α=4*(1-chi α)*(1+chi α+chi α^2) := by linear_combination (norm:=ring_nf) Q
  rw [entanglement_factorization A S,eq]
  unfold regularRatio
  field_simp [(sub_pos.mpr b).ne',show 1+chi α+chi α^2≠0 by positivity] <;> ring

theorem near_extremal_speed :
    Tendsto (fun α=>vEnt α/(3-α)) (𝓝[<] (3:ℝ)) (𝓝 (sqrt 6/12)) := by
  have C : Continuous chi := by unfold chi trappingRadius; fun_prop
  have H : chi 3=1 := by norm_num [chi,trappingRadius]
  have den : 4*(1+(1:ℝ)+1^2)≠0 := by norm_num
  have a : Continuous (fun x:ℝ=>sqrt (3*x^2+2*x+1)) := by fun_prop
  have b : Continuous (fun x:ℝ=>4*(1+x+x^2)) := by fun_prop
  have U : ContinuousAt regularRatio 1 := a.continuousAt.div b.continuousAt den
  have val : regularRatio 1=sqrt 6/12 := by norm_num [regularRatio]
  have F' : Tendsto (fun α=>regularRatio (chi α)) (𝓝[<] (3:ℝ)) (𝓝 (sqrt 6/12)) := by
    have K := ((C.continuousAt (x:=(3:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (3:ℝ))))
    rw [H] at K; exact val ▸ U.tendsto.comp K
  apply F'.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<3))] with α (S : α∈Iio 3) (A : α∈Ioi 0)
  exact (ratio_exact (show 0<α from A).le S).symm

theorem near_extremal_hierarchy :
    Tendsto (fun α=>vEnt α/vShock α) (𝓝[<] (3:ℝ)) (𝓝 0) := by
  have C : Continuous (fun α:ℝ=>2*sqrt (3-α)) := by fun_prop
  have K : Tendsto (fun α:ℝ=>2*sqrt (3-α)) (𝓝[<] 3) (𝓝 0) := by
    simpa using (C.continuousAt (x:=(3:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (3:ℝ)))
  have T := near_extremal_speed.mul K
  simp only [mul_zero] at T; apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with α (S : α∈Iio 3)
  have p := sqrt_pos.mpr (sub_pos.mpr (show α<3 from S))
  rw [shock_speed_formula S]; field_simp [p.ne',(sub_pos.mpr (show α<3 from S)).ne']
  rw [sq_sqrt (sub_nonneg.mpr (show α<3 from S).le)]

#print axioms strict_speed_hierarchy
#print axioms near_extremal_speed
#print axioms near_extremal_hierarchy
end AdS4CFT3.VaidyaMembrane.Charged
