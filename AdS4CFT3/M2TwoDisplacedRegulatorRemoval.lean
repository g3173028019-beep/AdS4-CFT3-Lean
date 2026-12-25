import AdS4CFT3.M2TwoDisplacedAbelIntegrand
/-! # Genuine two-source Chern–Simons regulator removal at finite rank
A general integrable Fourier weight W can be tested against the paired
Fresnel kernels all the way to ε↘0. Applying it to the two independently
displaced chiral determinants identifies the unregulated answer with
the canonical finite-rank *signed* mirror sum. Positive regulator
estimates do not silently persist after it vanishes. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

def gaugedPair (a ε:ℝ)(σ τ:Perm n)(W:DVec n→ℂ)(w:DVec n):ℂ:=
  W w * ∏i:Fin n,paired a ε (plusFreq w i) (minusFreq σ τ w i)

theorem weak_Fresnel_test {a:ℝ}(ha:0<a)(σ τ:Perm n)(W:DVec n→ℂ)(cont:Continuous W)(int:Integrable W):
    Tendsto (fun ε:ℝ=>∫w:DVec n,gaugedPair a ε σ τ W w) (𝓝[>] 0) (𝓝 (∫w:DVec n,gaugedPair a 0 σ τ W w)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun w:DVec n=>‖W w‖*(π/a)^n)
  · apply Filter.Eventually.of_forall;intro ε
    have c:Continuous (gaugedPair a ε σ τ W):=by unfold gaugedPair plusFreq minusFreq paired damp;fun_prop
    exact c.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi 0) (a:=0)] with ε he
    apply Filter.Eventually.of_forall;intro w
    simp only [gaugedPair,norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc _≤∏_i:Fin n,π/a:=prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun _ _=>paired_bound ha (le_of_lt he) _ _)
         _=_:=by simp [div_pow]
  · exact int.norm.mul_const _
  · apply Filter.Eventually.of_forall;intro w
    have c(i:Fin n):=continuous_paired ha (plusFreq w i) (minusFreq σ τ w i)
    have hc:Continuous (fun ε:ℝ=>gaugedPair a ε σ τ W w):=by unfold gaugedPair;fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem zero_weighted_transform (a t d:ℝ)(ρ:Perm n):
    (∫w:DVec n,dualPair t d w*∏i:Fin n,char (relFreq a ρ w.2 i) (w.1 i))=
       ∫q:Vec n,entry a d t ρ.symm q:=by
  let H(w:DVec n):ℂ:=dualPair t d w*∏i:Fin n,char (relFreq a ρ w.2 i) (w.1 i)
  have hi:Integrable H:=by
    apply (true_pair_integrable (n:=n) t d).norm.mono'
    · have c:Continuous H:=by unfold H relFreq char;have h:=@true_pair_cont n t d;fun_prop
      exact c.aestronglyMeasurable
    · exact .of_forall (fun w=>by simp [H,norm_prod,char_norm])
  have eq(p q:Vec n):H (p,q)=joint a d t ρ.symm q p:=by
    simp only [H,dualPair,dualW,joint,chars,Equiv.symm_symm];ring
  change (∫w:DVec n,H w)=_
  rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_symm H hi]
  simp_rw [eq,first_slice]

theorem paired_native_limit {a:ℝ}(ha:0<a)(t d:ℝ)(σ τ:Perm n):
    Tendsto (fun ε:ℝ=>rawTermPair a ε t d σ τ) (𝓝[>] 0)
      (𝓝 (((π/a:ℝ):ℂ)^n*∫q:Vec n,entry a d t (rel σ τ).symm q)):=by
  have h:=weak_Fresnel_test ha σ τ (dualPair t d) (true_pair_cont t d) (true_pair_integrable t d)
  have native:Tendsto (fun ε:ℝ=>rawTermPair a ε t d σ τ) (𝓝[>] 0)
      (𝓝 (∫w:DVec n,gaugedPair a 0 σ τ (dualPair t d) w)):=by
    apply h.congr';filter_upwards [show ∀ᶠ ε:ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε he
    exact (regulator_Fourier_kernel a t d he σ τ).symm
  simpa only [gaugedPair,phase_cancel ha,mul_left_comm (dualPair t d _) (((π/a:ℝ):ℂ)^n),
    integral_const_mul,zero_weighted_transform] using native

theorem inv_signed_alt (a t d:ℝ)(n:ℕ):(∑ρ:Perm n,sgn ρ*∫q:Vec n,entry a d t ρ.symm q)=alt n a d t:=by
  have eq:=Equiv.sum_comp (Equiv.inv (Perm n)) (fun ρ=>sgn ρ*∫q:Vec n,entry a d t ρ q)
  change (∑ρ:Perm n,sgn ρ.symm*∫q:Vec n,entry a d t ρ.symm q)=_ at eq
  simpa only [sgn,Equiv.Perm.sign_symm,alt] using eq

theorem canonical_two_flavor_limit {k:ℕ}(hk:0<k)(n:ℕ)(t d:ℝ):
    Tendsto (doubleAbel k n t d) (𝓝[>] 0)
      (𝓝 (originalPref n*(n.factorial:ℂ)*((π/csLevel k:ℝ):ℂ)^n*alt n (csLevel k) d t)):=by
  let C:=((π/csLevel k:ℝ):ℂ)^n
  have ht(σ τ:Perm n):=(paired_native_limit (csLevel_pos hk) t d σ τ).const_mul (sgn σ*sgn τ)
  have sum:=(tendsto_finsetSum univ (fun σ _=>tendsto_finsetSum univ (fun τ _=>ht σ τ))).const_mul (originalPref n)
  change Tendsto _ _ (𝓝 (originalPref n*∑σ:Perm n,∑τ:Perm n,(sgn σ*sgn τ)*
    (C*∫q:Vec n,entry (csLevel k) d t (rel σ τ).symm q))) at sum
  simp_rw [mul_left_comm (sgn _*sgn _) C,←Finset.mul_sum] at sum
  rw [relative_sum (fun ρ:Perm n=>∫q:Vec n,entry (csLevel k) d t ρ.symm q),inv_signed_alt] at sum
  apply Filter.Tendsto.congr' (f₁:=fun ε:ℝ=>originalPref n*∑σ:Perm n,∑τ:Perm n,
      (sgn σ*sgn τ)*rawTermPair (csLevel k) ε t d σ τ)
  · filter_upwards [show ∀ᶠ ε:ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε he
    exact (exact_original_permutation_sum k n t d he).symm
  · convert sum using 2 <;>dsimp [C] <;>ring

#print axioms paired_native_limit
#print axioms canonical_two_flavor_limit
end AdS4CFT3.MassGas.TwoSource
