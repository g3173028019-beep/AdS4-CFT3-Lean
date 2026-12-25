import AdS4CFT3.DistantDiskFLMDiracBesselSecondBandPhysical

/-!
# The two physical source counterterms on any regular solution

The second counterterm is −p³s/[2(2m−1)(2m−3)] in the
subtracted expression, where s is the original fixed chiral source.
This follows from the Gamma-step normalization and uniqueness of
the regular solution, without choosing source s equal to one.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel
open DiracRadial (Pair)

theorem secondLocal_as_amplitude {p m : ℝ} (P : 0<p) :
    secondLocal p m=p*amplitude (m-3/2) p/2 := by
  unfold secondLocal amplitude leadingCoeff
  have H : p^(5/2-m)*p^(m-3/2)=p := by
    rw [←rpow_add P,show 5/2-m+(m-3/2)=1 by ring,rpow_one]
  have P0 : p^(m-3/2)≠0:=(rpow_pos_of_pos P _).ne'
  apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).mpr
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  rw [show p^(5/2-m)=p/p^(m-3/2) from (eq_div_iff P0).mpr H]
  ring

theorem secondLocal_source {p m : ℝ} (P : 0<p) (M : 3/2<m) :
    secondLocal p m= -(p^3/(2*(2*m-1)*(2*m-3)))*source p m := by
  have D:=amplitude_step (show 0<m-3/2 by linarith only [M]) P
  rw [show m-3/2+1=m-1/2 by ring,local_source_coefficient P (by linarith only [M])] at D
  rw [secondLocal_as_amplitude P]
  have C1 : 2*m-1≠0 := by linarith only [M]
  have C2 : 2*m-3≠0 := by linarith only [M]
  rw [show 2*(m-3/2)=2*m-3 by ring] at D
  have E : amplitude (m-3/2) p= -(p/(2*m-1))*source p m*(p/(2*m-3)) := by
    rw [D,mul_right_comm,div_mul_div_cancel₀ P.ne',div_self C2,one_mul]
  rw [E]
  field_simp [P.ne',C1,C2] <;> ring

theorem fixed_second_band {p m s : ℝ} (P : 0<p) (M : 3/2<m) (U : m<5/2)
    {Y : Pair} (H : DiracRadial.Solution p m Y)
    (F : Tendsto Y.f atTop (𝓝 0)) (G : Tendsto Y.g atTop (𝓝 0))
    (S : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 s)) :
    Tendsto (fun z:ℝ=>z^(-m)*(Y.f z+(p/(2*m-1))*s*z^(1-m)-
      (p^3/(2*(2*m-1)*(2*m-3)))*s*z^(3-m))) (𝓝[>] (0:ℝ)) (𝓝 (s*standardCoefficient p m)) := by
  obtain ⟨a,A⟩:=unique_regular P H F G
  have M0 : -1/2<m := by linarith only [M]
  have T:=(physical_source P M0).const_mul a
  have J : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 (a*source p m)) := by
    apply T.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
    rw [(A z Z).2]; ring
  have E : a*source p m=s:=tendsto_nhds_unique J S
  have S0 : source p m≠0:=neg_ne_zero.mpr (amplitude_positive P (show 0<m+1/2 by linarith only [M])).ne'
  have aE : a=s/source p m:=(eq_div_iff S0).mpr E
  have D:=(physical_second_band P M U).const_mul a
  rw [show a*response p m=s*standardCoefficient p m by rw [aE]; unfold standardCoefficient; ring] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  rw [secondLocal_source P M,local_source_coefficient P (by linarith only [M]),(A z Z).1,←E]; ring

#print axioms fixed_second_band
end AdS4CFT3.DistantDiskFLM.DiracBessel
