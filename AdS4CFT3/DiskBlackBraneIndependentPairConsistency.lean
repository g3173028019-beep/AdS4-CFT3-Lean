import AdS4CFT3.DiskBlackBraneTipCurvatureThermometry
import AdS4CFT3.DiskBlackBraneGrazingEntropyReconstruction

/-!
# A parameter-free consistency comparison of two intersection measurements

Fix a finite unequal pair and measure the height T and curvature K of
its last-contact maximum. At the *same* state, the small-radius limit of
the equal-pair grazing coefficient C(ρ) must equal
(2 T K−1)/(8 T³) after division by ρ³. More generally the finite-pair
measurement predicts C at every radius and supplies the area integral
for a separate probe disk, without fitting another state parameter.
-/
noncomputable section
open Real Filter Set
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem small_probe_coefficient {M : ℝ} (mp : 0<M) :
    Tendsto (fun r=>grazingResponse (M*r^3)/r^3) (𝓝[>] (0:ℝ)) (𝓝 (-M/8)) := by
  have H := (grazingResponse_cold.comp (mass_at_small_radius mp)).const_mul M
  rw [show M* -(1/8:ℝ)= -M/8 by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r (rp : 0<r)
  change M*(grazingResponse (M*r^3)/(M*r^3))=grazingResponse (M*r^3)/r^3
  field_simp [mp.ne',rp.ne']

/-- Distinct experiments: finite unequal pair versus infinitesimal equal
pairs. The right hand side uses only the first experiment's geometry. -/
theorem two_pair_consistency {M r R K : ℝ} (mp : 0<M) (hr : 0<r) (rR : r<R)
    (data : Tendsto (fun d=>(capDepth M r-actualContactDepth M r R d)/(d-tipRadiusThreshold M r R)^2)
      (𝓝[≠] (tipRadiusThreshold M r R)) (𝓝 K)) :
    Tendsto (fun ρ=>grazingResponse (M*ρ^3)/ρ^3) (𝓝[>] (0:ℝ))
      (𝓝 ((2*capDepth M r*K-1)/(8*(capDepth M r)^3))) := by
  have E := (curvature_thermometry mp.le hr rR data).1
  have H := small_probe_coefficient mp
  convert H using 2
  calc
    _= -curvatureMass (capDepth M r) K/8 := by unfold curvatureMass; ring
    _= -M/8 := congrArg (fun x:ℝ=> -x/8) E.symm

theorem peak_data_predict_grazing {M r R K a : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (ha : 0<a)
    (data : Tendsto (fun d=>(capDepth M r-actualContactDepth M r R d)/(d-tipRadiusThreshold M r R)^2)
      (𝓝[≠] (tipRadiusThreshold M r R)) (𝓝 K)) :
    Tendsto (fun ε=>(grazingDepth M a ε-sqrt (a*ε))/ε) (𝓝[>] (0:ℝ))
      (𝓝 (grazingResponse (curvatureMass (capDepth M r) K*a^3))) := by
  have H := grazingResponse_from_geometry hM ha
  rw [←(curvature_thermometry hM hr rR data).1]; exact H

theorem peak_data_predict_entropy {M r R K a L G : ℝ} (mp : 0<M) (hr : 0<r) (rR : r<R) (ha : 0<a)
    (data : Tendsto (fun d=>(capDepth M r-actualContactDepth M r R d)/(d-tipRadiusThreshold M r R)^2)
      (𝓝[≠] (tipRadiusThreshold M r R)) (𝓝 K)) :
    onShellEntropy L G (M*a^3)=(2*π*L^2/(4*G))*((∫ρ in 0..a,grazingAreaDensity (curvatureMass (capDepth M r) K) ρ)-1) := by
  rw [←(curvature_thermometry mp.le hr rR data).1,integral_grazing_data_area mp ha]; rfl

#print axioms two_pair_consistency
#print axioms peak_data_predict_entropy
end AdS4CFT3.DiskThermal.BlackBrane
