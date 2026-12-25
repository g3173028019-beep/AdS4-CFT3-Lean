import AdS4CFT3.DistantDiskFLMDiracBesselFirstSubleading

/-!
# Fixed-source renormalized response above the alternate window

For 1/2<m<3/2 the single local source-induced term is subtracted.
The actual regular-mode coefficient then equals the same analytic
Gamma ratio, now with its sign and nonlocal power in the next
physical mass band. This is a direct regular-solution limit rather
than merely the continuation of the formula from light masses.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel
open DiracRadial (Pair)

theorem second_is_response {p m : ℝ} (P : 0<p) (M : 1/2<m) (U : m<3/2) :
    p^(m-1/2)*secondCoeff (m-1/2)=response p m := by
  rw [second_gamma_coefficient (by linarith only [M]) (by linarith only [U])]
  unfold response amplitude
  rw [show -(m-1/2)-1=1/2-m-1 by ring,show -(m-1/2)=1/2-m by ring,←neg_neg (m-1/2)]
  have E : p^(1/2-m)=(p^(m-1/2))⁻¹ := by
    rw [←rpow_neg P.le]; congr 1; ring
  rw [E,div_inv_eq_mul]; ring

theorem renormalized_fixed_source {p m s : ℝ} (P : 0<p) (M : 1/2<m) (U : m<3/2)
    {Y : Pair} (H : DiracRadial.Solution p m Y)
    (F : Tendsto Y.f atTop (𝓝 0)) (G : Tendsto Y.g atTop (𝓝 0))
    (S : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 s)) :
    Tendsto (fun z:ℝ=>z^(-m)*(Y.f z+(p/(2*m-1))*s*z^(1-m)))
      (𝓝[>] (0:ℝ)) (𝓝 (s*standardCoefficient p m)) := by
  obtain ⟨a,A⟩:=unique_regular P H F G
  have M0 : -1/2<m := by linarith only [M]
  have T:=(physical_source P M0).const_mul a
  have J : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 (a*source p m)) := by
    apply T.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
    rw [(A z Z).2]; ring
  have E : a*source p m=s:=tendsto_nhds_unique J S
  have S0 : source p m≠0:=neg_ne_zero.mpr (amplitude_positive P (show 0<m+1/2 by linarith only [M])).ne'
  have aE : a=s/source p m:=(eq_div_iff S0).mpr E
  have D:=(renormalized_first_band P M U).const_mul a
  rw [second_is_response P M U,show a*response p m=s*standardCoefficient p m by rw [aE]; unfold standardCoefficient; ring] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  rw [local_source_coefficient P M,(A z Z).1,←E]; ring

theorem first_band_gamma_ratio {p m : ℝ} (P : 0<p) (M : 1/2<m) (U : m<3/2) :
    standardCoefficient p m= -(2^(-2*m))*p^(2*m)*Gamma (1/2-m)/Gamma (1/2+m) := by
  unfold standardCoefficient response source amplitude
  have A : 0<Gamma (m+1/2):=Gamma_pos_of_pos (by linarith only [M])
  have E : (2:ℝ)^(1/2-m-1)=2^(-2*m)*2^(m+1/2-1) := by rw [←rpow_add zero_lt_two]; congr 1; ring
  rw [show 1/2+m=m+1/2 by ring,E]
  field_simp [(rpow_pos_of_pos P _).ne',(rpow_pos_of_pos zero_lt_two _).ne',A.ne']
  have F : p^((2*m+1)/2)=p^((1-2*m)/2)*p^(2*m) := by rw [←rpow_add P]; congr 1; ring
  rw [F]; ring

#print axioms renormalized_fixed_source
#print axioms first_band_gamma_ratio
end AdS4CFT3.DistantDiskFLM.DiracBessel
