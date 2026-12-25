import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentThermoConstants
/-!
# Independent RN thermodynamic check of the incoherent diffusion susceptibility

In common four-dimensional Einstein--Maxwell units at arbitrary
positive horizon radius h, the planar pressure, electric density,
4πT and chemical potential are h³(1+μ²), 2μh²,
h(3−μ²), and 2μh. Their line derivatives at h=1 are proved
explicitly. Holding pressure fixed selects the sound-free
thermodynamic direction. The charge susceptibility to the
electrochemical force δμ_phys−μ_phys δT/T is
χ_inc=(1−γ)²/D_inc, with D_inc=(3+a)/[3(1+a)].
This is an independent thermodynamic calculation of the
Einstein relation with the actual optical incoherent coefficient.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic

def planarPressure (h μ:ℝ):ℝ:=h^3*(1+μ^2)
def planarDensity (h μ:ℝ):ℝ:=2*μ*h^2
def planarTemperature4π (h μ:ℝ):ℝ:=h*(3-μ^2)
def planarChem (h μ:ℝ):ℝ:=2*μ*h

def hLine (dh:ℝ) (e:ℝ):ℝ:=1+dh*e
def chargeLine (μ dμ:ℝ) (e:ℝ):ℝ:=μ+dμ*e

lemma hLineD (dh:ℝ):HasDerivAt (hLine dh) dh 0:=by
  unfold hLine
  simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_mul dh).const_add 1)
lemma chargeLineD (μ dμ:ℝ):HasDerivAt (chargeLine μ dμ) dμ 0:=by
  unfold chargeLine
  simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_mul dμ).const_add μ)

theorem pressure_tangent (μ dh dμ:ℝ):
    HasDerivAt (fun e=>planarPressure (hLine dh e) (chargeLine μ dμ e))
      (c0 (μ^2)*dh+2*μ*dμ) 0:=by
  unfold planarPressure
  apply (((hLineD dh).fun_pow 3).fun_mul ((chargeLineD μ dμ).fun_pow 2 |>.const_add 1)).congr_deriv
  simp [hLine,chargeLine,c0]
  ring

theorem density_tangent (μ dh dμ:ℝ):
    HasDerivAt (fun e=>planarDensity (hLine dh e) (chargeLine μ dμ e))
      (4*μ*dh+2*dμ) 0:=by
  unfold planarDensity
  apply (((chargeLineD μ dμ).const_mul 2).fun_mul ((hLineD dh).fun_pow 2)).congr_deriv
  simp [hLine,chargeLine]
  ring

theorem temperature_tangent (μ dh dμ:ℝ):
    HasDerivAt (fun e=>planarTemperature4π (hLine dh e) (chargeLine μ dμ e))
      ((3-μ^2)*dh-2*μ*dμ) 0:=by
  unfold planarTemperature4π
  apply ((hLineD dh).fun_mul (((chargeLineD μ dμ).fun_pow 2).const_sub 3)).congr_deriv
  simp [hLine,chargeLine]
  ring

theorem chemical_tangent (μ dh dμ:ℝ):
    HasDerivAt (fun e=>planarChem (hLine dh e) (chargeLine μ dμ e))
      (2*μ*dh+2*dμ) 0:=by
  unfold planarChem
  apply (((chargeLineD μ dμ).const_mul 2).fun_mul (hLineD dh)).congr_deriv
  simp [hLine,chargeLine]
  ring

def isobaricHRate (μ v:ℝ):ℝ:= -2*μ*v/c0 (μ^2)

lemma isobaric_pressure_zero (μ v:ℝ):
    HasDerivAt (fun e=>planarPressure (hLine (isobaricHRate μ v) e) (chargeLine μ v e)) 0 0:=by
  apply (pressure_tangent μ _ v).congr_deriv
  unfold isobaricHRate
  have C:c0 (μ^2)≠0:=by unfold c0;positivity
  field_simp [C] <;>ring

lemma pressure_tangent_unique {μ dh v:ℝ}
    (H:HasDerivAt (fun e=>planarPressure (hLine dh e) (chargeLine μ v e)) 0 0):
    dh=isobaricHRate μ v:=by
  have C:c0 (μ^2)≠0:=by unfold c0;positivity
  have E: c0 (μ^2)*dh+2*μ*v=0:=(pressure_tangent μ dh v).unique H
  unfold isobaricHRate
  apply (eq_div_iff C).mpr
  linarith

def densityTangent (μ dh v:ℝ):ℝ:=4*μ*dh+2*v
def electrochemicalTangent (μ dh v:ℝ):ℝ:=
  2*μ*dh+2*v-(planarChem 1 μ/planarTemperature4π 1 μ)*((3-μ^2)*dh-2*μ*v)

lemma electrochemicalTangent_exact {μ:ℝ} (hot:μ^2<3) (dh v:ℝ):
    electrochemicalTangent μ dh v=2*(3+μ^2)*v/(3-μ^2):=by
  have T:3-μ^2≠0:=(sub_pos.mpr hot).ne'
  unfold electrochemicalTangent planarChem planarTemperature4π
  norm_num
  field_simp [T] <;>ring

lemma isobaric_density_tangent_exact (μ v:ℝ):
    densityTangent μ (isobaricHRate μ v) v=2*(1-gamma (μ^2))*v:=by
  have C:c0 (μ^2)≠0:=by unfold c0;positivity
  unfold densityTangent isobaricHRate gamma
  change 4*μ*(-2*μ*v/c0 (μ^2))+2*v=2*(1-4*μ^2/c0 (μ^2))*v
  field_simp [C] <;>ring

def incSusceptibility (a:ℝ):ℝ:=(1-gamma a)^2/incoherentD a

lemma incSusceptibility_explicit {a:ℝ} (ha:0<a) (hot:a<3):
    incSusceptibility a=(3-a)^2/(c0 a*(3+a)):=by
  have C:c0 a≠0:=by unfold c0;positivity
  have A:3+a≠0:=by positivity
  unfold incSusceptibility
  rw [incoherentD_value ha.le]
  unfold gamma
  change (1-4*a/c0 a)^2/((3+a)/c0 a)=(3-a)^2/(c0 a*(3+a))
  field_simp [C,A]
  unfold c0
  ring

theorem isobaric_incoherent_susceptibility {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) (v:ℝ):
    densityTangent μ (isobaricHRate μ v) v=
      incSusceptibility (μ^2)*electrochemicalTangent μ (isobaricHRate μ v) v:=by
  have a0:0<μ^2:=sq_pos_of_pos μ0
  have C:c0 (μ^2)≠0:=by unfold c0;positivity
  have T:3-μ^2≠0:=(sub_pos.mpr hot).ne'
  have A:3+μ^2≠0:=by positivity
  rw [isobaric_density_tangent_exact,electrochemicalTangent_exact hot,incSusceptibility_explicit a0 hot]
  unfold gamma
  change 2*(1-4*μ^2/c0 (μ^2))*v=(3-μ^2)^2/(c0 (μ^2)*(3+μ^2))*(2*(3+μ^2)*v/(3-μ^2))
  field_simp [C,T,A]
  unfold c0
  ring

lemma incSusceptibility_positive {a:ℝ} (ha:0<a) (hot:a<3):0 < incSusceptibility a:=by
  unfold incSusceptibility
  exact div_pos (sq_pos_of_pos (sub_pos.mpr (hot_gamma_range ha hot).2)) (incoherentD_pos ha hot)

theorem incoherent_Einstein_relation {a:ℝ} (ha:0<a) (hot:a<3):
    incSusceptibility a*incoherentD a=(1-gamma a)^2∧
    (1-gamma a)^2/incSusceptibility a=incoherentD a:=by
  have D:incoherentD a≠0:=(incoherentD_pos ha hot).ne'
  have X:incSusceptibility a≠0:=(incSusceptibility_positive ha hot).ne'
  have E:incSusceptibility a*incoherentD a=(1-gamma a)^2:=by
    unfold incSusceptibility
    exact div_mul_cancel₀ _ D
  exact ⟨E,(div_eq_iff X).mpr (by rw [mul_comm,E])⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
