import AdS4CFT3.MellinKKPhaseAbsolute
import AdS4CFT3.FreundRubin
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Absolute eleven-dimensional two-particle phase space from the KK sum

Use the standard ordered two-body measure d^dp/((2π)^d 2|p|). At total
spatial momentum zero, spatial momentum conservation removes one integral
and sets p₂=−p₁. We derive the remaining energy-shell density as an actual
pushforward against a radial test function: E=2|p| and the Jacobian is 1/2.
A common identical-particle 1/2! would cancel between the two dimensions.
The finite AdS inversion gives exactly the compactification volume times
the ratio of the 11D and 4D phase spaces, including all powers of 2 and π. -/
namespace AdS4CFT3.MellinKKPhaseLIPS
open Real MeasureTheory Set Filter Metric MellinKKPhaseSphere
open MellinEvenKKR4Physical MellinKKPhaseAbsolute
open scoped Topology
noncomputable section
def jac (j:ℕ)(e:ℝ):ℝ:=(e/2)^j/(2*e^2)
theorem radial (j:ℕ)(φ:ℝ→ℝ):
    (∫r:Ioi (0:ℝ),φ (2*r.val)/(4*r.val^2) ∂Measure.volumeIoiPow j)=∫e in Ioi (0:ℝ),jac j e*φ e:=by
  rw [Measure.volumeIoiPow];simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
    (fun r:ℝ=>Real.toNNReal (r^j) • (φ (2*r)/(4*r^2)))]
  rotate_left
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  have sub:=integral_comp_mul_left_Ioi (fun e=>jac j e*φ e) 0 (by norm_num:0<(2:ℝ))
  simp only [mul_zero,smul_eq_mul] at sub
  have e:(∫r in Ioi (0:ℝ),Real.toNNReal (r^j) • (φ (2*r)/(4*r^2)))=
      2*(∫r in Ioi (0:ℝ),jac j (2*r)*φ (2*r)):=by
    rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
    dsimp only;rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul]
    unfold jac;rw [show 2*r/2=r by ring];ring
  rw [e,sub];ring
section General
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
    [MeasurableSpace V][BorelSpace V][Nontrivial V]
abbrev Unit (V:Type*)[SeminormedAddCommGroup V]:=Metric.sphere (0:V) 1
def rest (μ:Measure V)(g:Unit V→ℝ)(φ:ℝ→ℝ):ℝ:=(2*π)^(-((Module.finrank ℝ V-1:ℕ):ℤ))*
  ∫v:({0}ᶜ:Set V),g ((homeomorphUnitSphereProd V v).1)*(φ (2*‖v.val‖)/(4*‖v.val‖^2)) ∂μ.comap Subtype.val
def shell (μ:Measure V)(g:Unit V→ℝ)(e:ℝ):ℝ:=
    (2*π)^(-((Module.finrank ℝ V-1:ℕ):ℤ))*(∫s:Unit V,g s ∂μ.toSphere)*jac (Module.finrank ℝ V-1) e
theorem pushforward (μ:Measure V)[μ.IsAddHaarMeasure](g:Unit V→ℝ)(φ:ℝ→ℝ):
    rest μ g φ=∫e in Ioi (0:ℝ),shell μ g e*φ e:=by
  let h:=homeomorphUnitSphereProd V
  let j:=Module.finrank ℝ V-1
  have v:=μ.measurePreserving_homeomorphUnitSphereProd.integral_comp h.measurableEmbedding
    (fun p:Unit V×Ioi (0:ℝ)=>g p.1*(φ (2*p.2.val)/(4*p.2.val^2)))
  simp only [h,homeomorphUnitSphereProd_apply_snd_coe] at v
  unfold rest shell
  rw [v,integral_prod_mul (fun s:Unit V=>g s) (fun r:Ioi (0:ℝ)=>φ (2*r.val)/(4*r.val^2)),radial]
  simp only [mul_assoc,integral_const_mul]
end General
def PS4 (e:ℝ):ℝ:=shell (volume:Measure (E 3)) (fun _=>1) e
def PS11 (e:ℝ)(f:C(ℝ,ℝ)):ℝ:=shell (volume:Measure E10) (fun s=>f (x s)) e
theorem area3:(volume:Measure (E 3)).toSphere.real univ=4*π:=by
  rw [Measure.toSphere_real_apply_univ,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  simp only [show Module.finrank ℝ (E 3)=3 by simp [E]]
  norm_num [ENNReal.toReal_ofReal (by positivity:0≤π*4/3)];ring
theorem area10:Ω.real univ=π^5/12:=by
  rw [Measure.toSphere_real_apply_univ,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=5)
    (show Module.finrank ℝ E10=2*5 by exact rank),rank]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^5/120)];ring
theorem phase4 {e:ℝ}(h:0<e):PS4 e=1/(8*π):=by
  unfold PS4 shell
  rw [integral_const,smul_eq_mul,mul_one,area3,show Module.finrank ℝ (E 3)=3 by simp [E]]
  norm_num [jac];field_simp [h.ne',pi_pos.ne'] <;>ring
theorem phase11 {e:ℝ}(h:0<e)(f:C(ℝ,ℝ)):
    PS11 e f=e^7/(3*2^21*π^4)*MellinKKPhaseDictionary.sphere f:=by
  have a:mass 0=π^5/12:=by simpa [mass] using area10
  have z:(∫s:S9,f (x s) ∂Ω)=MellinKKPhaseDictionary.sphere f*(π^5/12):=by
    unfold MellinKKPhaseDictionary.sphere;rw [a];field_simp [pi_pos.ne']
  unfold PS11 shell;rw [rank,z];norm_num [jac];field_simp [h.ne',pi_pos.ne'] <;>ring
def vol7 (R:ℝ):ℝ:=R^7*Gravity.unitLensVolume 2
theorem flat {e L:ℝ}(he:0<e)(hL:0<L)(f:C(ℝ,ℝ)):
    vol7 (2*L)*PS11 e f/(PS4 e*(L*e)^7)=π/36864*MellinKKPhaseDictionary.sphere f:=by
  unfold vol7;rw [Gravity.unitLensVolume_eq 2 (by decide),phase4 he,phase11 he];push_cast
  field_simp [he.ne',hL.ne',pi_pos.ne'] <;>ring
/-- Radius 2L follows from the Freund--Rubin field equations. The
absolute differential cut equals flat bulk phase space times the squared
independently normalized elastic high-energy tree coefficient. -/
theorem optical (L R z flux e:ℝ)(hL:0<L)(hR:0<R)(hz:z≠0)(he:0<e)
    (fr:FreundRubin.EinsteinBlocks L R z flux)(f:C(ℝ,ℝ)):
    Tendsto (fun m=>differential m 2 f) atTop
      (𝓝 ((-16*C₄ 2)^2*(vol7 R*PS11 e f/(PS4 e*(L*e)^7)))):=by
  rw [FreundRubin.sphere_radius_eq_twice_ads L R z flux hL hR hz fr,flat he hL]
  convert angular f using 2;ring
#print axioms pushforward
#print axioms optical
end
end AdS4CFT3.MellinKKPhaseLIPS
