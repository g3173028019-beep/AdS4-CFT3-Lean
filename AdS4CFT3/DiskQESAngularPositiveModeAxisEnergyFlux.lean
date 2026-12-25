import AdS4CFT3.DiskQESAngularSourcedModalEnergyFlux
import AdS4CFT3.DiskQESAngularIntegrableDegenerateFlux
import AdS4CFT3.DiskQESAngularFinitePositiveModeAxisTrace

/-!
# The actual positive-mode on-shell energy flux vanishes at the axis
The integrable actual energy residual gives a finite
axis limit of u(pu′−A). The source A and actual positive
mode height both vanish at the physical axis. Thus the
same limit is carried by p u u′. Finite physical energy
makes u u′ integrable, while the actual reflected
p(1−s)≤8s near the axis. A nonzero finite limit is ruled
out by the verified linearly degenerate L¹ flux lemma.
This supplies an actual vanishing axis energy flux
without assuming pointwise regularity of the axis slope.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_radial_weight_reflected_axis_upper {s : ℝ} (S : s∈Ioo (0:ℝ) (1/2)):
    0<radialWeight (1-s) ∧ radialWeight (1-s)≤8*s := by
  have T:1-s∈Ioo (0:ℝ) 1:=⟨by linarith only [S.2],by linarith only [S.1]⟩
  have P:0<radialWeight (1-s):=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  refine ⟨P,?_⟩
  unfold radialWeight ang
  apply (div_le_iff₀ (sq_pos_of_pos T.1)).mpr
  have W:(1/2:ℝ)^2≤(1-s)^2:=(sq_le_sq₀ (by norm_num) T.1.le).mpr (by linarith only [S.2])
  have B:=mul_le_mul_of_nonneg_left W (show 0≤8*s from mul_nonneg (by norm_num) S.1.le)
  nlinarith only [B,sq_nonneg s]

theorem actual_positive_mode_axis_energy_flux_zero {q : ℕ} (Q : 0<q) {v A B : ℝ→ℝ}
    (V : radialC2 v)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-A x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*B t) t)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (W : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume)
    (S : IntegrableOn (fun t=>A t*deriv v t) (Ioo (0:ℝ) 1) volume)
    (T : IntegrableOn (fun t=>(q:ℝ)*B t*v t) (Ioo (0:ℝ) 1) volume)
    (A0 : Tendsto A (𝓝[<] (1:ℝ)) (𝓝 0)):
    Tendsto (physicalModalEnergyFlux v A) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have I:=actual_modal_energy_residual_integrable R W S T
  obtain ⟨ℓ,L⟩:=actual_modal_energy_flux_exists_axis_limit q V D I
  have Z:=finite_positive_mode_actual_axis_zero Q V R W
  have E:Tendsto (fun t=>radialWeight t*(v t*deriv v t)) (𝓝[<] (1:ℝ)) (𝓝 ℓ):=by
    have H:=L.add (Z.mul A0)
    rw [zero_mul,add_zero] at H
    apply H.congr
    intro t
    change physicalModalEnergyFlux v A t+v t*A t=radialWeight t*(v t*deriv v t)
    unfold physicalModalEnergyFlux;ring
  have M:Tendsto (fun t:ℝ=>1-t) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have F:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
      simpa only [sub_zero] using F.const_sub (1:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with t T
      change 1-t<1
      linarith only [show 0<t from T]
  have F:Tendsto (fun t=>radialWeight (1-t)*(v (1-t)*deriv v (1-t))) (𝓝[>] (0:ℝ)) (𝓝 ℓ):=
    E.comp M
  have I0:IntegrableOn (fun t=>v t*deriv v t) (Ioo (0:ℝ) 1) volume:=by
    apply ((positive_mode_squared_height_derivative_integrable Q V R W).const_mul (1/2:ℝ)).congr
    exact ae_of_all _ fun t=>by ring
  have J0:IntervalIntegrable (fun t=>v t*deriv v t) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr I0
  have J1:IntervalIntegrable (fun t=>v (1-t)*deriv v (1-t)) volume 0 1:=by
    simpa only [sub_self,sub_zero] using (J0.comp_sub_left 1).symm
  have J:IntegrableOn (fun t=>v (1-t)*deriv v (1-t)) (Ioo (0:ℝ) (1/2)) volume:=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J1).mono_set
      (Ioo_subset_Ioo_right (by norm_num))
  have N:ℓ=0:=integrable_linearly_degenerate_flux_zero (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<8) J (fun t T=>physical_radial_weight_reflected_axis_upper T) F
  rwa [N] at L

#print axioms actual_positive_mode_axis_energy_flux_zero
end AdS4CFT3.DiskQES.Angular
