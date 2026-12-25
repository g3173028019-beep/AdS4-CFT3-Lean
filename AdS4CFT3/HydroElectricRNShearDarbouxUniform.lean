import AdS4CFT3.HydroElectricRNShearDarbouxMaster
import AdS4CFT3.HydroElectricRNShearUVSpectralMeasure
/-!
# The genuine tensor response has the same UV coefficients uniformly up to the real axis

The prior Euclidean squeeze is independent evidence. Here the exact
Darboux transfer gives a controlled expansion in *every* direction in
the closed retarded half-plane, including the oscillatory boundary.
-/
noncomputable section
set_option maxHeartbeats 365000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
open AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet

theorem explicit_partner_jet (a:ℝ) (t:ℂ):
    Radial.quotient (Radial.black a) (Radial.drive a 0 (3*(1+a))) t 0=
      (uvCoefficient a:ℂ)*t^2-(a:ℂ)*t^3:=by
  rw [Radial.boundary_jet,boundary_current_fourth]
  unfold currentFourth uvCoefficient;push_cast;ring

theorem uniform_shear_asymptotic {a:ℝ} (an:0≤a) (hot:a<3):
    ∃C≥0,∃B≥1,∀s:ℂ,0≤s.re→B<‖s‖→
    ‖vacuumSubtracted hot s-((uvCoefficient a:ℂ)-(a:ℂ)/s)‖≤C/‖s‖^3:=by
  obtain ⟨C,cn,B,_,E⟩:=Intrinsic.fourth_trace_error hot 0 (3*(1+a))
  refine ⟨C,cn,max 1 B,le_max_left ..,?_⟩;intro s sp lg
  have hp:0<‖s‖:=zero_lt_one.trans_le ((le_max_left 1 B).trans lg.le)
  have nz:=norm_pos_iff.mp hp
  have H:=E s (master hot s) (current hot s) sp ((le_max_right 1 B).trans_lt lg) (physical_master an hot sp nz)
  rw [physical_trace an hot sp nz,explicit_partner_jet,norm_inv] at H
  let p:ℂ:=(uvCoefficient a:ℂ)*(s⁻¹)^2-(a:ℂ)*(s⁻¹)^3
  calc ‖vacuumSubtracted hot s-((uvCoefficient a:ℂ)-(a:ℂ)/s)‖=‖s^2*(vacuumSubtracted hot s/s^2-p)‖:=by
        congr 1;unfold p;field_simp [nz] <;>ring
       _≤‖s‖^2*(C*(‖s‖⁻¹)^5):=by rw [norm_mul,norm_pow];exact mul_le_mul_of_nonneg_left H (sq_nonneg _)
       _=C/‖s‖^3:=by field_simp [hp.ne']

theorem uniform_contact_decay {a:ℝ} (an:0≤a) (hot:a<3):
    ∃C≥0,∃B≥1,∀s:ℂ,0≤s.re→B≤‖s‖→
    ‖(uvCoefficient a:ℂ)-vacuumSubtracted hot s‖≤C/‖s‖:=by
  obtain ⟨C,cn,B,bp,H⟩:=uniform_shear_asymptotic an hot
  refine ⟨C+a,add_nonneg cn an,B+1,by linarith,?_⟩;intro s sp large
  have b:B<‖s‖:=by linarith
  have u:1≤‖s‖:=bp.trans b.le
  have nn:0<‖s‖:=zero_lt_one.trans_le u
  have pow:‖s‖≤‖s‖^3:=by nlinarith only [mul_le_mul_of_nonneg_left u nn.le,mul_le_mul_of_nonneg_left u (sq_nonneg ‖s‖)]
  have t:=H s sp b
  calc ‖(uvCoefficient a:ℂ)-vacuumSubtracted hot s‖=‖vacuumSubtracted hot s-((uvCoefficient a:ℂ)-(a:ℂ)/s)-(a:ℂ)/s‖:=by
        rw [norm_sub_rev];congr 1;ring
       _≤‖vacuumSubtracted hot s-((uvCoefficient a:ℂ)-(a:ℂ)/s)‖+‖(a:ℂ)/s‖:=norm_sub_le .. 
       _≤C/‖s‖^3+a/‖s‖:=by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg an];gcongr
       _≤(C+a)/‖s‖:=by rw [add_div];exact add_le_add (div_le_div_of_nonneg_left cn nn pow) le_rfl

theorem real_frequency_tail {a:ℝ} (an:0≤a) (hot:a<3):
    ∃C≥0,∃B≥1,∀ω:ℝ,B<ω→
    |spectralWeight hot ω-a/ω^2|≤C/ω^4:=by
  obtain ⟨C,cn,B,bp,H⟩:=uniform_shear_asymptotic an hot
  refine ⟨C,cn,B,bp,?_⟩;intro ω large
  have wp:0<ω:=zero_lt_one.trans_le (bp.trans large.le)
  have n:‖edge ω‖=ω:=by simp [edge,abs_of_pos wp]
  have h:=H (edge ω) (by simp [edge]) (by rwa [n])
  rw [n] at h
  have ii:((uvCoefficient a:ℂ)-(a:ℂ)/edge ω).im=a/ω:=by
    simp [edge,Complex.div_im,Complex.normSq_apply];field_simp [wp.ne'] <;>ring
  have R:=((Complex.abs_im_le_norm _).trans h)
  rw [Complex.sub_im,ii] at R
  rw [physical_spectral_weight hot wp]
  calc |(vacuumSubtracted hot (edge ω)).im/ω-a/ω^2|=
        |(vacuumSubtracted hot (edge ω)).im-a/ω|/ω:=by
          rw [←abs_of_pos wp,←abs_div];congr 1;rw [abs_of_pos wp];field_simp [wp.ne'] <;>ring
       _≤(C/ω^3)/ω:=div_le_div_of_nonneg_right R wp.le
       _=C/ω^4:=by ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
