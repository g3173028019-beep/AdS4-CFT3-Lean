import AdS4CFT3.HarmonicNorm

/-! # One neutral scalar insertion between arbitrary holomorphic lens harmonics

On the true probability-normalized quotient S⁷/ℤₖ evaluate
⟨zᵇ, bar(zᵢ) zⱼ zᵃ⟩, keeping two independent arbitrary
holomorphic oscillator rows. Multiplication by the neutral factor is
well-defined even when zᵢ and zⱼ separately do not descend.
The mixed moment selects a+eⱼ=b+eᵢ. Its coefficient is a genuine
round-sphere angular three-function overlap, not a CFT OPE coefficient. -/
noncomputable section
namespace AdS4CFT3.D4FluxNeutralLensToeplitzKernel
open Gravity MeasureTheory
open scoped ComplexConjugate
open HarmonicNorm (Row weight atom weight_atom weight_add multiFact moment mon mon_add mon_atom
  lensMon lensMon_mk lensMon_measurable mixedMon mixedMon_mk mixedMon_measurable atom_allowed Allowed
  overlap lensProbability mixed_gram)
def neutral (k:ℕ) [NeZero k] (i j:Fin 4):Lens k→ℂ:=mixedMon (atom j) (atom i) (atom_allowed k j i)
theorem coordinates (k:ℕ) [NeZero k] (i j:Fin 4) (x:SevenSphere):
    neutral k i j (Quotient.mk'' x)=conj (x.val i)*x.val j := by
  simp only [neutral,mixedMon_mk,overlap,mon_atom];ring
theorem neutral_measurable (k:ℕ) [NeZero k] (i j:Fin 4):Measurable (neutral k i j):=
  mixedMon_measurable _ _ _
theorem rangeMon (a:Row) (s:SevenSphere):‖mon a s.val‖≤1 := by
  unfold mon;rw [norm_prod];apply Finset.prod_le_one₀ (fun _ _=>norm_nonneg _)
  intro i _;rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le s.val i).trans (mem_sphere_zero_iff_norm.mp s.property).le)
theorem bounded {k:ℕ} [NeZero k] (a:Row) (h:k∣weight a) (x:Lens k):‖lensMon a h x‖≤1 := by
  induction x using Quotient.inductionOn with | _ s=>rw [lensMon_mk];exact rangeMon a s
theorem bounded_neutral {k:ℕ} [NeZero k] (i j:Fin 4) (x:Lens k):‖neutral k i j x‖≤1 := by
  induction x using Quotient.inductionOn with | _ s=>
    rw [neutral,mixedMon_mk,overlap,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (rangeMon _ _) (norm_nonneg _) (rangeMon _ _)
theorem integrable {k:ℕ} [NeZero k] (a b:Row) (A:k∣weight a) (B:k∣weight b) (i j:Fin 4):
    Integrable (fun x=>neutral k i j x*lensMon a A x*conj (lensMon b B x)) (lensProbability k) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (((neutral_measurable k i j).mul (lensMon_measurable a A)).mul (Complex.continuous_conj.measurable.comp (lensMon_measurable b B))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro x;simp only [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (mul_le_one₀ (bounded_neutral _ _ x) (norm_nonneg _) (bounded a A x)) (norm_nonneg _) (bounded b B x)
theorem admitted {k:ℕ} (a:Row) (h:k∣weight a) (i j:Fin 4):Allowed k (a+atom j) (atom i) := by
  unfold Allowed;rw [weight_add,weight_atom,weight_atom];simpa using Int.natCast_dvd_natCast.mpr h
theorem hol {k:ℕ} (b:Row) (h:k∣weight b):Allowed k b 0 := by
  simpa [Allowed,weight] using Int.natCast_dvd_natCast.mpr h
def gram (a b:Row) (i j:Fin 4):ℂ:=if a+atom j=b+atom i then (moment (a+atom j):ℂ) else 0
theorem kernel {k:ℕ} [NeZero k] (a b:Row) (A:k∣weight a) (B:k∣weight b) (i j:Fin 4):
    (∫x,neutral k i j x*lensMon a A x*conj (lensMon b B x) ∂lensProbability k)=gram a b i j := by
  have values (x:Lens k):
      neutral k i j x*lensMon a A x*conj (lensMon b B x)=
      mixedMon (a+atom j) (atom i) (admitted a A i j) x*conj (mixedMon b 0 (hol b B) x):=by
    induction x using Quotient.inductionOn with | _ s=>
      have Z:mon 0 s.val=1:=by simp [mon]
      simp only [coordinates,lensMon_mk,mixedMon_mk,overlap,mon_add,mon_atom,Z,map_one,mul_one];ring
  simp_rw [values];rw [mixed_gram];simp only [add_zero,gram,add_comm (atom i) b]
theorem factorial_step (a:Row) (i:Fin 4):multiFact (a+atom i)=((a i:ℝ)+1)*multiFact a := by
  fin_cases i <;>simp [multiFact,Fin.prod_univ_four,atom,Nat.factorial_succ] <;>ring
theorem moment_step (a:Row) (i:Fin 4):
    ((weight a:ℝ)+4)*moment (a+atom i)=((a i:ℝ)+1)*moment a := by
  unfold moment;rw [weight_add,weight_atom,factorial_step]
  have N:weight a+1+3=(weight a+3)+1:=by omega
  rw [N,Nat.factorial_succ];push_cast
  have p:((weight a:ℝ)+3+1)≠0:=by positivity
  have f:(((weight a+3).factorial:ℕ):ℝ)≠0:=by positivity
  field_simp;ring
theorem kernel_weight {k:ℕ} [NeZero k] (a b:Row) (A:k∣weight a) (B:k∣weight b) (i j:Fin 4):
    ((weight b:ℂ)+4)*(∫x,neutral k i j x*lensMon a A x*conj (lensMon b B x) ∂lensProbability k)=
    if a+atom j=b+atom i then ((b i:ℂ)+1)*(moment b:ℂ) else 0 := by
  rw [kernel,gram];split_ifs with E
  · rw [E];exact_mod_cast moment_step b i
  · simp
end AdS4CFT3.D4FluxNeutralLensToeplitzKernel
#print axioms AdS4CFT3.D4FluxNeutralLensToeplitzKernel.kernel_weight
