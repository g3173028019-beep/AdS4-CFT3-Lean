import AdS4CFT3.M2TopologicalFIBareCS
/-! # Exact original unit-GNO FI path = the equally displaced mass line
At ε=0 the square-completion for each of the paired Gaussians adds
−e(t+s)/(2a) to its phase. Summing t and the permuted s gives
twice the total dual momentum of each node. The constant e² terms
cancel between the opposite CS levels. This proves the diagonal
mass dictionary in the original Abel prescription, including its
sign and scale at every positive level and without a contact phase. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

theorem shifted_pair_zero {a:ℝ}(ha:0<a)(e t s:ℝ):
    paired a 0 (t+e) (s-e)=paired a 0 t s*char (-e/(2*a)) (s+t):=by
  rw [paired_zero ha,paired_zero ha,mul_assoc]
  unfold char;rw [←Complex.exp_add];congr 2;push_cast;ring

theorem sum_actual_frequencies (σ τ:Perm n)(w:DVec n):
    (∑i:Fin n,(minusFreq σ τ w i+plusFreq w i))=2*(total w.1+total w.2):=by
  simp only [minusFreq,plusFreq,sum_add_distrib,total]
  rw [Equiv.sum_comp σ.symm w.1,Equiv.sum_comp τ.symm w.2];ring

theorem observed_common_phase {a:ℝ}(ha:0<a)(e:ℝ)(σ τ:Perm n)(w:DVec n):
    (∏i:Fin n,char (-e/(2*a)) (minusFreq σ τ w i+plusFreq w i))=
      twist (-e/a) w.1*twist (-e/a) w.2:=by
  have eq(q:ℝ)(s:Vec n):(∏i:Fin n,char q (s i))=char q (∑i,s i):=(twist_prod q s).symm
  rw [eq,sum_actual_frequencies]
  unfold twist char;rw [←Complex.exp_add];congr 1;push_cast;ring

theorem zero_shifted_FI_kernel {a:ℝ}(ha:0<a)(e:ℝ)(σ τ:Perm n)(w:DVec n):
    dualW w*shiftedGaussians a 0 e σ τ w=
      dualPair (-e/a) (-e/a) w*(∏i:Fin n,paired a 0 (plusFreq w i) (minusFreq σ τ w i)):=by
  simp only [shiftedGaussians,shifted_pair_zero ha,prod_mul_distrib,observed_common_phase ha,dualPair]
  ring

theorem remove_original_FI {a:ℝ}(ha:0<a)(e:ℝ)(σ τ:Perm n):
    Tendsto (fun ε:ℝ=>originalFITerm a ε e σ τ) (𝓝[>] 0)
      (𝓝 (((π/a:ℝ):ℂ)^n*∫q:Vec n,entry a (-e/a) (-e/a) (rel σ τ).symm q)):=by
  let H(ε:ℝ)(w:DVec n):ℂ:=dualW w*shiftedGaussians a ε e σ τ w
  have D:Tendsto (fun ε:ℝ=>∫w:DVec n,H ε w) (𝓝[>] 0) (𝓝 (∫w:DVec n,H 0 w)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun w:DVec n=>‖dualW w‖*(π/a)^n)
    · apply Filter.Eventually.of_forall;intro ε
      have c:Continuous (H ε):=by unfold H shiftedGaussians plusFreq minusFreq paired damp;fun_prop
      exact c.aestronglyMeasurable
    · filter_upwards [show ∀ᶠ ε:ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε he
      apply Filter.Eventually.of_forall;intro w
      simp only [H,shiftedGaussians,norm_mul,norm_prod]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc _≤∏_i:Fin n,π/a:=prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun _ _=>paired_bound ha he.le _ _)
           _=_:=by simp [div_pow]
    · exact (@dualW_integrable n).norm.mul_const _
    · apply Filter.Eventually.of_forall;intro w
      have c(i:Fin n):=continuous_paired ha (plusFreq w i+e) (minusFreq σ τ w i-e)
      have hc:Continuous (fun ε:ℝ=>H ε w):=by unfold H shiftedGaussians;fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have E:(fun ε:ℝ=>∫w:DVec n,H ε w)=ᶠ[𝓝[>] 0](fun ε:ℝ=>originalFITerm a ε e σ τ):=by
    filter_upwards [show ∀ᶠ ε:ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε he
    exact (original_FI_kernel he e σ τ).symm
  have L:=D.congr' E
  simpa only [H,zero_shifted_FI_kernel ha,phase_cancel ha,mul_left_comm (dualPair _ _ _) (((π/a:ℝ):ℂ)^n),
    integral_const_mul,zero_weighted_transform] using L

theorem original_unit_GNO_mass_path {k:ℕ}(hk:0<k)(n:ℕ)(ξ:ℝ):
    Tendsto (originalTopologicalAbel k n ξ) (𝓝[>] 0) (𝓝 (spectralTwoMass k n (2*ξ/k) (2*ξ/k))):=by
  let a:=csLevel k
  let e:=ξ/2
  let C:=((π/a:ℝ):ℂ)^n
  have ht(σ τ:Perm n):=(remove_original_FI (csLevel_pos hk) e σ τ).const_mul (sgn σ*sgn τ)
  have sum:=(tendsto_finsetSum univ (fun σ _=>tendsto_finsetSum univ (fun τ _=>ht σ τ))).const_mul (originalPref n)
  change Tendsto _ _ (𝓝 (originalPref n*∑σ:Perm n,∑τ:Perm n,(sgn σ*sgn τ)*
    (C*∫q:Vec n,entry a (-e/a) (-e/a) (rel σ τ).symm q))) at sum
  simp_rw [mul_left_comm (sgn _*sgn _) C,←Finset.mul_sum] at sum
  rw [relative_sum (fun ρ:Perm n=>∫q:Vec n,entry a (-e/a) (-e/a) ρ.symm q),inv_signed_alt] at sum
  have source:-e/a= -π*(2*ξ/k):=by dsimp [e,a,csLevel];field_simp [pi_pos.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;>ring
  rw [source] at sum
  apply Filter.Tendsto.congr' (f₁:=fun ε:ℝ=>originalPref n*∑σ:Perm n,∑τ:Perm n,
    (sgn σ*sgn τ)*originalFITerm a ε e σ τ)
  · filter_upwards [show ∀ᶠ ε:ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε he
    exact (true_GNO_Weyl_expansion k n ξ he).symm
  · have eq:originalPref n*(C*((n.factorial:ℂ)*alt n a (-π*(2*ξ/k)) (-π*(2*ξ/k))))=
      spectralTwoMass k n (2*ξ/k) (2*ξ/k):=by
      unfold spectralTwoMass;rw [←positive_level_absolute_prefactor hk n];dsimp only [C,a];ring
    rwa [eq] at sum

#print axioms remove_original_FI
#print axioms original_unit_GNO_mass_path
end AdS4CFT3.MassGas.TwoSource

