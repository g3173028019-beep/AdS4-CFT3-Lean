import AdS4CFT3.M2SphereTorusSupport
import AdS4CFT3.M2AllRankConnectedTwoMassCovariance
/-! # Strict positivity of the raw mixed response at every nonzero ABJM rank
For a nonzero rank all Cartan configurations have W>0. Any strictly ordered,
positive Cartan point has nonzero total charge as well as positive Cauchy
minor. By continuity its neighborhood has genuine positive measure,
so the raw mixed fourth derivative cannot vanish. This argument is NOT
a positivity claim for the connected covariance, nor for the finite FI
partition. The latter does not define a positive expectation in general. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open Oscillatory QuantumGas MassGas Real MeasureTheory Finset M2FIRankTwo
variable {N:ℕ}

theorem undeformed_measure_strict_positive (N:ℕ):0<rankMass N:=
  absolute_chamber_mass_positive (by decide:0<1) N

theorem every_configuration_has_flavor_norm (hn:0<N)(x:Vec N):0<quadraticWick x:=by
  letI:Nonempty (Fin N):=⟨⟨0,hn⟩⟩
  rw [quadratic_integrand]
  exact div_pos (sum_pos (fun p _=>sq_pos_of_pos (sech_pos _)) univ_nonempty) (by norm_num)

theorem measured_positive_double_contact (hn:0<N):
    0<∫x:Vec N,minor 1 x*(total x)^2*quadraticWick x:=by
  let x (i:Fin N):ℝ:=(i.val:ℝ)+1
  letI:Nonempty (Fin N):=⟨⟨0,hn⟩⟩
  have T:0<total x:=sum_pos (fun i _=>show 0<(i.val:ℝ)+1 by positivity) univ_nonempty
  have S:StrictMono x:=by intro i j hij;dsimp [x];gcongr;exact_mod_cast hij
  have W:Continuous (@quadraticWick N):=Complex.continuous_re.comp quadratic_is_tame.cont
  obtain ⟨C,c0,hc⟩:=(quadratic_is_tame (N:=N)).bound
  have I:Integrable (fun x:Vec N=>minor 1 x*(total x)^2*quadraticWick x):=by
    apply ((bare_Fourier_charge_moments (by decide:0<1) N 2).mul_const C).mono'
      (((continuous_minor (k:=1) (by decide)).mul ((@total_cont N).pow 2)).mul W).aestronglyMeasurable
    apply Filter.Eventually.of_forall;intro p
    have m:0≤minor 1 p:=(minor_bounds (k:=1) (by decide) p).1
    have H:=hc p
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (every_configuration_has_flavor_norm hn p)] at H
    change ‖minor 1 p*(total p)^2*quadraticWick p‖≤|total p| ^2*minor 1 p*C
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg m (sq_nonneg _)) (every_configuration_has_flavor_norm hn p).le),sq_abs]
    rw [mul_comm ((total p)^2) (minor 1 p)]
    exact mul_le_mul_of_nonneg_left H (mul_nonneg m (sq_nonneg _))
  exact integral_pos_of_integrable_nonneg_ne_zero (((continuous_minor (k:=1) (by decide)).mul ((@total_cont N).pow 2)).mul W) I
    (fun p=>mul_nonneg (mul_nonneg (minor_bounds (k:=1) (by decide) p).1 (sq_nonneg _))
      (every_configuration_has_flavor_norm hn p).le)
    (mul_pos (mul_pos (strict_ordered_Cartan_density (by decide:0<1) x S) (sq_pos_of_pos T))
      (every_configuration_has_flavor_norm hn x)).ne'

theorem actual_positive_biflavored_susceptibility (hn:0<N):
    0<(iteratedDeriv 2 (fun b=>iteratedDeriv 2 (fun a=>canonicalTwoMass N a b) 0) 0).re:=by
  rw [(full_microscopic_bimass_Ward N 2 2 0 0).1,positive_mass_mixed_fourth_raw,Complex.ofReal_re]
  exact mul_pos (by positivity) (measured_positive_double_contact hn)

theorem actual_connected_biflavored_susceptibility (N:ℕ):
    deriv (deriv (fun b=>deriv (deriv (fun a=>Real.log ((canonicalTwoMass N a b).re))) 0)) 0=
      π^2/8*(sphereMoment N (fun x=>(total x)^2*quadraticWick x)-
        sphereMoment N (fun x=>(total x)^2)*sphereMoment N quadraticWick):=
  full_original_connected_mass N (undeformed_measure_strict_positive N).ne'

#print axioms actual_positive_biflavored_susceptibility
#print axioms actual_connected_biflavored_susceptibility
end AdS4CFT3.M2AllRankOrdered

