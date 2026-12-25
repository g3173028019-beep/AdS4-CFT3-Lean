import AdS4CFT3.DiskQESAngularInfiniteEnergyTail

/-!
# Exact convergence of the true measured infinite Fourier energy

The infinite physical tail has vanishing energy by the
frequency-resolvent estimate. The mixed cross term between
a bounded-energy partial graph and this tail obeys the
weighted Young inequality, hence also tends to zero.
The physical energy of the complete infinite response
is precisely the convergent Parseval sum of actual modal
weighted energies. This is strong weighted energy
convergence, not only Fatou lower semicontinuity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem cross_density_weighted_young {t : ℝ} (T : t∈Ioo (0:ℝ) 1) {δ : ℝ} (D : 0<δ)
    (p q r s : ℝ):
    |crossDensity t p q r s|≤δ*quadratic t p q+quadratic t r s/δ := by
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
  have A:=mul_nonneg P (sq_nonneg (δ*p+r))
  have B:=mul_nonneg W (sq_nonneg (δ*q+s))
  have C:=mul_nonneg P (sq_nonneg (δ*p-r))
  have E:=mul_nonneg W (sq_nonneg (δ*q-s))
  rw [abs_le]
  unfold crossDensity quadratic
  constructor
  · have F:0≤(radialWeight t*(δ*p+r)^2+angularWeight t*(δ*q+s)^2)/(2*δ):=
      div_nonneg (add_nonneg A B) (by positivity)
    have G:(radialWeight t*(δ*p+r)^2+angularWeight t*(δ*q+s)^2)/(2*δ)=
        (radialWeight t*p*r+angularWeight t*q*s)+
        δ*((radialWeight t*p^2+angularWeight t*q^2)/2)+((radialWeight t*r^2+angularWeight t*s^2)/2)/δ:=by
      field_simp [D.ne'];ring
    rw [G] at F
    linarith only [F]
  · have F:0≤(radialWeight t*(δ*p-r)^2+angularWeight t*(δ*q-s)^2)/(2*δ):=
      div_nonneg (add_nonneg C E) (by positivity)
    have G:(radialWeight t*(δ*p-r)^2+angularWeight t*(δ*q-s)^2)/(2*δ)=
        -(radialWeight t*p*r+angularWeight t*q*s)+
        δ*((radialWeight t*p^2+angularWeight t*q^2)/2)+((radialWeight t*r^2+angularWeight t*s^2)/2)/δ:=by
      field_simp [D.ne'];ring
    rw [G] at F
    linarith only [F]

theorem physical_cross_weighted_young {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    {δ : ℝ} (D : 0<δ):
    |graphCrossValue h g|≤δ*graphQuadValue h+graphQuadValue g/δ := by
  let F:=fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g)
  have I:=full_cross_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
  have A:Integrable (fun x=>‖F x‖) diskMeasure:=I.norm
  have B:Integrable (fun x=>δ*fullQuad (measuredGraphR h) (measuredGraphA h) x+
      fullQuad (measuredGraphR g) (measuredGraphA g) x/δ) diskMeasure:=
    (H.finiteQuad.const_mul δ).add (G.finiteQuad.div_const δ)
  have E:(∫x,‖F x‖ ∂diskMeasure)≤(∫x,δ*fullQuad (measuredGraphR h) (measuredGraphA h) x+
      fullQuad (measuredGraphR g) (measuredGraphA g) x/δ ∂diskMeasure):=by
    apply integral_mono_ae A B
    filter_upwards [ae_actual_depth] with x X
    unfold F fullQuad fullCross
    rw [Real.norm_eq_abs]
    exact cross_density_weighted_young X D _ _ _ _
  have C:‖∫x,F x ∂diskMeasure‖≤∫x,‖F x‖ ∂diskMeasure:=norm_integral_le_integral_norm _
  unfold graphCrossValue graphQuadValue
  rw [←Real.norm_eq_abs,←integral_const_mul,←integral_div,←integral_add (H.finiteQuad.const_mul δ) (G.finiteQuad.div_const δ)]
  exact C.trans E

theorem graph_quad_add_exact {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    graphQuadValue (sumPhysicalGraph h g)=graphQuadValue h+graphQuadValue g+graphCrossValue h g := by
  have I:=full_cross_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
  unfold graphQuadValue graphCrossValue
  have E:(∫x,fullQuad (measuredGraphR (sumPhysicalGraph h g)) (measuredGraphA (sumPhysicalGraph h g)) x ∂diskMeasure)=
      ∫x,(fullQuad (measuredGraphR h) (measuredGraphA h)+fullQuad (measuredGraphR g) (measuredGraphA g)+
        fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g)) x ∂diskMeasure:=by
    apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x X
    unfold fullQuad fullCross measuredGraphR measuredGraphA
    rw [Pi.add_apply,Pi.add_apply,graph_radial_add H.jets G.jets X x.2,graph_angular_add H.jets G.jets X x.2]
    unfold quadratic crossDensity;ring
  have IH:Integrable (fun x=>fullQuad (measuredGraphR h) (measuredGraphA h) x+
      fullQuad (measuredGraphR g) (measuredGraphA g) x) diskMeasure:=H.finiteQuad.add G.finiteQuad
  have A:=integral_add IH I
  have B:=integral_add H.finiteQuad G.finiteQuad
  exact E.trans (A.trans (congrArg (fun r=>r+∫x,fullCross (measuredGraphR h) (measuredGraphA h)
    (measuredGraphR g) (measuredGraphA g) x ∂diskMeasure) B))

theorem infinite_fourier_energy_decomposition {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (N : ℕ):
    graphQuadValue (infiniteClosedGraph n α j)=graphQuadValue (physicalFourierPartial n α j N)+
      graphQuadValue (infiniteFourierTail n α j N)+
      graphCrossValue (physicalFourierPartial n α j N) (infiniteFourierTail n α j N) := by
  rw [←graph_quad_add_exact (physical_fourier_partial_contract H.uniform α N) (infinite_fourier_tail_physical H α O N)]
  unfold graphQuadValue
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  unfold fullQuad measuredGraphR measuredGraphA
  rw [infinite_fourier_tail_radial_decomposition H.uniform α N X x.2,
      infinite_fourier_tail_angular_decomposition H.uniform α N X x.2]

theorem infinite_fourier_partial_tail_cross_tendsto_zero {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    Tendsto (fun N=>graphCrossValue (physicalFourierPartial n α j N) (infiniteFourierTail n α j N)) atTop (𝓝 0) := by
  let B:=infiniteEnergyEnvelope n C
  have B0:0≤B:=by
    unfold B infiniteEnergyEnvelope
    exact mul_nonneg (by positivity) (tsum_nonneg fun i=>one_div_nonneg.mpr (sq_nonneg _))
  rw [Metric.tendsto_atTop]
  intro ε ε0
  let δ:=ε/(2*(B+1))
  have δ0:0<δ:=div_pos ε0 (by positivity)
  have A:δ*B<ε/2:=by
    have R:δ*(B+1)=ε/2:=by unfold δ;field_simp [show B+1≠0 by positivity]
    linarith only [R,δ0]
  have T:=infinite_fourier_tail_energy_tendsto_zero H α O
  rw [Metric.tendsto_atTop] at T
  obtain ⟨N0,HN⟩:=T (δ*(ε/2)) (by positivity)
  refine ⟨N0,?_⟩
  intro N N1
  rw [Real.dist_eq,sub_zero]
  have E:=physical_cross_weighted_young (physical_fourier_partial_contract H.uniform α N)
    (infinite_fourier_tail_physical H α O N) δ0
  have F:=mul_le_mul_of_nonneg_left (physical_fourier_partial_energy_bound H.uniform α O N) δ0.le
  have Z:=HN N N1
  rw [Real.dist_eq,sub_zero] at Z
  have Z0:graphQuadValue (infiniteFourierTail n α j N)/δ<ε/2:=by
    apply (div_lt_iff₀ δ0).mpr
    exact (le_abs_self _).trans_lt (Z.trans_eq (mul_comm _ _))
  linarith only [E,F,Z0,A]

theorem infinite_fourier_energy_converges {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    Tendsto (fun N=>graphQuadValue (physicalFourierPartial n α j N)) atTop
      (𝓝 (graphQuadValue (infiniteClosedGraph n α j))) := by
  have A:=infinite_fourier_tail_energy_tendsto_zero H α O
  have B:=infinite_fourier_partial_tail_cross_tendsto_zero H α O
  have E0:Tendsto (fun _ : ℕ=>graphQuadValue (infiniteClosedGraph n α j)) atTop
      (𝓝 (graphQuadValue (infiniteClosedGraph n α j))):=tendsto_const_nhds
  have E:=E0.sub (A.add B)
  rw [add_zero,sub_zero] at E
  apply E.congr
  intro N
  linarith only [infinite_fourier_energy_decomposition H α O N]

theorem actual_infinite_parseval_energy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    graphQuadValue (infiniteClosedGraph n α j)=π/2*(∑'i,actualModeEnergy (n i) (positiveLeadingResponse (n i) (j i))) := by
  let E:=fun i=>actualModeEnergy (n i) (positiveLeadingResponse (n i) (j i))
  have A (i:ℕ):0≤E i:=
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (n i:ℝ))) (radial_l2_sq_nonneg _)).trans
      (actual_mode_energy_coercivity (actual_positive_leading_mode (H.uniform.positive i) (H.uniform.source i)).physical)
  have B (i:ℕ):E i≤C^2/4*(1/(n i:ℝ)^2):=by
    have P:=mode_resolvent_energy_bound (H.uniform.positive i) (H.uniform.source i)
    exact P.trans ((div_le_div_of_nonneg_right (source_radial_l2_uniform_bound (H.uniform.source i)
      H.uniform.amplitude_nonneg (H.uniform.bounded i)) (by positivity)).trans_eq (by ring))
  have S:Summable E:=Summable.of_nonneg_of_le A B (H.uniform.summable_weights.mul_left (C^2/4))
  have U:=S.hasSum.tendsto_sum_nat.const_mul (π/2)
  have V:=infinite_fourier_energy_converges H α O
  have W:Tendsto (fun N=>graphQuadValue (physicalFourierPartial n α j N)) atTop (𝓝 (π/2*(∑'i,E i))):=by
    apply U.congr
    intro N
    exact (phase_finite_orthogonal_energy (Finset.range N) n α j _
      (fun i _=>H.uniform.positive i) O (fun i _=>(actual_positive_leading_mode (H.uniform.positive i) (H.uniform.source i)).physical)).symm
  exact tendsto_nhds_unique V W

#print axioms infinite_fourier_energy_converges
#print axioms actual_infinite_parseval_energy
end AdS4CFT3.DiskQES.Angular
