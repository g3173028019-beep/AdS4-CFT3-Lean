import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScaleCore
import AdS4CFT3.HydroElectricRNFiniteKResponseMatrix
import AdS4CFT3.HydroElectricRNHomogeneousStaticPolynomial
/-! Exact RN eigenbasis hydrodynamic limit arithmetic, isolated from the large actual radial definitions. The physical module supplies both actual master limits. -/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HomogeneousStatic

lemma physical_AA_scaled_decomposition {a K:ℝ} (ha:0≤a) (K0:0<K) (P M:ℂ):
    AA a K P M=(rootP a K:ℂ)/(delta a K:ℂ)*M+
      4*(a:ℂ)/((rootP a K:ℂ)*(delta a K:ℂ))*((K:ℂ)*P):=by
  have rp:(rootP a K:ℂ)≠0:=ofReal_ne_zero.mpr
    (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha K0.le).2.1).ne'
  have d:(delta a K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha K0.le).ne'
  have eq:(rootP a K:ℂ)*(rootM a K:ℂ)= -4*(a:ℂ)*(K:ℂ):=by
    exact_mod_cast root_product ha K0.le
  unfold AA
  field_simp [rp,d]
  linear_combination (norm:=ring) -P*eq

lemma gamma_eq_root (a:ℝ):(gamma a:ℂ)=4*(a:ℂ)/(c0 a:ℂ):=by
  unfold gamma c0
  push_cast <;>rfl

lemma optical_hydrodynamic_interpolation {a:ℝ} (ha:0≤a) {ell:ℂ} (d0:ell+(shearD a:ℂ)≠0):
    (c0 a:ℂ)/(c0 a:ℂ)*(-(gamma a:ℂ))+
      4*(a:ℂ)/((c0 a:ℂ)*(c0 a:ℂ))*(1/(ell+(shearD a:ℂ)))=
      -(gamma a:ℂ)*ell/(ell+(shearD a:ℂ)):=by
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have E:4*(a:ℂ)/((c0 a:ℂ)*(c0 a:ℂ))=(gamma a:ℂ)*(shearD a:ℂ):=by
    rw [gamma_eq_root]
    unfold shearD
    push_cast
    field_simp [c0nz]
  rw [div_self c0nz,one_mul,E,mul_one_div]
  calc
    _ = (-(gamma a:ℂ)*(ell+(shearD a:ℂ))+(gamma a:ℂ)*(shearD a:ℂ))/(ell+(shearD a:ℂ)):=by
      rw [add_div,mul_div_cancel_right₀ _ d0]
    _ = _:=by ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
