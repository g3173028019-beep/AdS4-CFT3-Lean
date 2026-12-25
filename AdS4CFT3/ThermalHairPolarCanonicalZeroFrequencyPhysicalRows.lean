import AdS4CFT3.ThermalHairPolarCanonicalZeroFrequencyRegularRows
import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticBridge

/-! # Direct canonical zero-frequency source seed is the true static original field

The physical undivided static original mixed row
forces the raw stationary shift to vanish. The
actual regular four-field static equations then
coincide with the zero-frequency polynomial five-cell
evolution after embedding that four-field state.
Thus the continuously varying joint source construction
at z=0 has exactly the genuine static normalization,
rather than an arbitrary continuation of nonstatic
data or an evaluation of the divided ADM constraint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Frequency FiniteTransfer UVScale
open scoped Topology

def zeroStaticEmbed (u:StaticCore.State):Cell:=pack u.lapse 0 u.area u.matter u.normal

theorem zero_raw_stationary_is_static_embed {s d l:ℂ} (sn:s≠0) (dn:d≠0) (ln:l≠0)
    (r:ℂ) (a:Advanced) (m:StaticCore.mixedRow d s l (zeroSeedAdvanced a)=0):
    stationary r s 0 1 a=zeroStaticEmbed (StaticCore.reconstructed r s (zeroSeedAdvanced a)):=by
  have E:=StaticCore.mixed_elimination dn ln m
  have A:a.lapse= -s^2*a.shift:=E
  funext i
  fin_cases i <;> dsimp [stationary,zeroStaticEmbed,StaticCore.reconstructed,zeroSeedAdvanced,pack]
  · rw [A];field_simp [sn] <;> ring
  · rw [A];field_simp [sn] <;> ring
  · ring
  · ring
  · ring

set_option maxHeartbeats 500000 in
theorem zero_raw_polynomial_project (r d s Z p b M g l:ℂ) (u:Cell):
    staticProject (polynomialVelocity r d s Z p b M g l 0 u)=
      StaticCore.evolution r d s Z p b M g l (staticProject u):=by
  dsimp [staticProject,polynomialVelocity,StaticCore.evolution,StaticCore.areaVelocity,hamiltonLoad,pack]
  simp only [zero_mul,mul_zero,zero_div,zero_add,sub_zero,zero_pow (by decide : (2:ℕ)≠0),div_mul_eq_mul_div]

theorem zero_raw_polynomial_embed (r d s Z p b M g l:ℂ) (u:StaticCore.State):
    polynomialVelocity r d s Z p b M g l 0 (zeroStaticEmbed u)=
      zeroStaticEmbed (StaticCore.evolution r d s Z p b M g l u):=by
  funext i;fin_cases i <;> dsimp [zeroStaticEmbed,polynomialVelocity,StaticCore.evolution,StaticCore.areaVelocity,hamiltonLoad,pack] <;> ring

theorem zero_static_embed_jet {r:ℝ} {u:ℝ→StaticCore.State} {v:StaticCore.State}
    (J:StaticCore.Jets r u v):HasDerivAt (fun t=>zeroStaticEmbed (u t)) (zeroStaticEmbed v) r:=by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · exact J.lapse
  · exact hasDerivAt_const r (0:ℂ)
  · exact J.area
  · exact J.matter
  · exact J.normal

theorem actual_canonical_zero_seed_physical_rows
    {R t k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    (H:HorizonMetric R t k d s) (lp:0<l) {C V:ℂ} {P:Seed R t}
    (S:SeedODE H.interval (canonicalSlab T H) d s k g l 0 C V P):
    let w:=fun r:ℝ=>stationary r (s r) 0 1 (advancedAt P (projIcc R t H.interval.le r))
    ∀r∈Ioo R t,
      HasDerivAt w (polynomialVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l 0 (w r)) r∧w r 1=0:=by
  let a:=fun r:ℝ=>advancedAt P (projIcc R t H.interval.le r)
  let q:=fun r:ℝ=>zeroSeedAdvanced (a r)
  let w:=fun r:ℝ=>stationary r (s r) 0 1 (a r)
  let W:=fun r:ℝ=>StaticCore.stationary (realLift s) q r
  have rows:=actual_canonical_zero_seed_regular_rows T G H S
  have eq(r:ℝ)(hr:r∈Ioo R t):w r=zeroStaticEmbed (W r):=
    zero_raw_stationary_is_static_embed (Complex.ofReal_ne_zero.mpr (T.speed r hr.1).ne')
      (Complex.ofReal_ne_zero.mpr (T.lapse r hr.1).ne') (Complex.ofReal_ne_zero.mpr lp.ne') r
      (a r) (rows r hr).mixed
  obtain ⟨_,Zpos,_⟩:=true_exterior_enthalpy_redshift_positive T G
  change ∀r∈Ioo R t,HasDerivAt w (polynomialVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l 0 (w r)) r∧w r 1=0
  intro r hr
  have d0:((d r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.lapse r hr.1).ne'
  have s0:((s r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.speed r hr.1).ne'
  have z0:((Z r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Zpos r hr.1).ne'
  have r0:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.radius.trans hr.1).ne'
  have sj:HasDerivAt s (Z r-g*r*(p r)^2*s r) r:=by
    simpa [realLift,speedJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sub] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r hr.1)
  have sj':HasDerivAt (realLift s) ((deriv s r:ℝ):ℂ) r:=sj.differentiableAt.hasDerivAt.ofReal_comp
  have red:(Z r:ℂ)=((deriv s r:ℝ):ℂ)+(s r:ℂ)*(((deriv d r:ℝ):ℂ)/(d r:ℂ)):=by
    exact_mod_cast real_redshift_from_constraint_geometry G hr.1 (T.lapse r hr.1).ne'
  have J:=StaticCore.actual_regular_rows_to_static r0 z0 d0 (Complex.ofReal_ne_zero.mpr lp.ne') s0 sj' red (rows r hr)
  have E:=zero_static_embed_jet J
  rw [←zero_raw_polynomial_embed,←eq r hr] at E
  refine ⟨E.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact eq x hx
  · rw [eq r hr];rfl

#print axioms actual_canonical_zero_seed_physical_rows
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
