import AdS4CFT3.MellinMixedKKPhysicalChargeDensity
/-!
# Restoring the vanishing KK phase space before reading the inward derivative

The optical ratio is nonzero at the endpoint, whereas the physical
Einstein–contact mixed charge density vanishes there. Removing N lower
radial moments from the *density* therefore leaves order h^(N+1/2),
not h^N. The prefactor √2 comes from the original eleven-dimensional
measure √(1−x²), not from any fit to a CFT measurement.
-/
namespace AdS4CFT3.MellinMixedKKThresholdPhaseJet
open Real Filter Finset
open scoped Topology
open MellinMixedKKAllEdgeOrders (ratio y q)
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKPhysicalChargeDensity (K predicted physical seriesPart)
noncomputable section

def residual (N:ℕ) (x:ℝ):ℝ:=(physical x-predicted jet N x)/(sqrt (h x)*(h x)^N)
theorem phase {x:ℝ} (xu:x<1):y x=sqrt (h x)*sqrt (1+x):=by
  unfold y q h
  rw [show 1-x^2=(1-x)*(1+x) by ring,sqrt_mul (sub_nonneg.mpr xu.le)]
theorem unweight {x:ℝ} (x0:0<x) (xu:x<1) (N:ℕ):
    residual N x=K*x^6*sqrt (1+x)*
      ((ratio x/(7/8)-∑j ∈ range N,jet j*(h x)^j)/(h x)^N):=by
  have hp:0<h x:=sub_pos.mpr xu
  unfold residual;rw [MellinMixedKKPhysicalChargeDensity.physical_ratio x0 xu]
  unfold predicted seriesPart
  rw [phase xu]
  simp_rw [mul_comm ((h x)^_) (jet _)]
  field_simp [hp.ne',(sqrt_pos.mpr hp).ne'] <;> ring

theorem physical_jet (N:ℕ):
    Tendsto (residual N) (𝓝[<] 1) (𝓝 (K*sqrt 2*jet N)):=by
  have idl:Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1):=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have good:∀ᶠ x:ℝ in 𝓝[<] 1,0<x ∧ x<1:=
    (idl.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin
  have A:Tendsto (fun x:ℝ=>K*x^6*sqrt (1+x)) (𝓝[<] 1) (𝓝 (K*sqrt 2)):=by
    have C:Continuous (fun x:ℝ=>K*x^6*sqrt (1+x)):=by fun_prop
    simpa [one_add_one_eq_two] using (C.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ)))
  apply (A.mul (MellinMixedKKInwardJets.inward N)).congr'
  filter_upwards [good] with x hx
  exact (unweight hx.1 hx.2 N).symm

theorem sixth_jet:Tendsto (residual 6) (𝓝[<] 1) (𝓝 (16736*sqrt 2/(2145*π))):=by
  have E:=MellinMixedKKPositiveEdgeData.recurrence 5
  have F:=MellinMixedKKInwardJets.first_six.2.2.2.2.2
  norm_num [F] at E
  have J:jet 6=523/3003:=by linarith only [E]
  have R:=physical_jet 6
  rw [J] at R
  convert! R using 2
  unfold K;field_simp [(Real.pi_pos.ne')] <;> ring
#print axioms sixth_jet
end
end AdS4CFT3.MellinMixedKKThresholdPhaseJet
