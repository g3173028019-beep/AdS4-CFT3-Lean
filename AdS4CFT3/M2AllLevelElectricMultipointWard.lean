import AdS4CFT3.M2TwoNodePhysicalChargeTensor
/-! # Every ordered pair of integrated current derivatives at every level
The normalized original two-node partition is a finite alternating sum.
Derivatives are evaluated after removing the Abel regulator using its exact
Fourier integral; a globally integrable majorant survives every mass
derivative. The two repeated derivative orders agree, and transposition
of the physical masses interchanges the associated integrated operators.
No large-rank, orbifold-sector or saddle approximation is involved. -/
noncomputable section
open scoped Classical ContDiff Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

theorem integrated_cartan_insertion_A (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ):
    HasDerivAt (fun t=>∫w:DVec n,doubleInsertion l ρ r s t b w)
      (∫w:DVec n,doubleInsertion l ρ (r+1) s a b w) a:=by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t w=>doubleInsertion l ρ r s t b w) (F':=fun t w=>doubleInsertion l ρ (r+1) s t b w)
    (s:=Set.univ) (μ:=volume) (bound:=tensorMajorant n (r+1) s)
    (univ_mem (f:=𝓝 a)) (.of_forall (fun t=>(continuous_double_insertion l ρ r s t b).aestronglyMeasurable))
    (double_insertion_integrable l ρ r s a b) (continuous_double_insertion l ρ (r+1) s a b).aestronglyMeasurable
    (.of_forall (fun w t _=>current_tensor_estimate l ρ (r+1) s t b w)) (tensorMajorant_integrable n (r+1) s)
    (.of_forall (fun w t _=>actual_A_inserts_lower l ρ r s t b w))).2

theorem integrated_cartan_insertion_B (l:ℝ)(ρ:Perm n)(r s:ℕ)(a b:ℝ):
    HasDerivAt (fun t=>∫w:DVec n,doubleInsertion l ρ r s a t w)
      (∫w:DVec n,doubleInsertion l ρ r (s+1) a b w) b:=by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t w=>doubleInsertion l ρ r s a t w) (F':=fun t w=>doubleInsertion l ρ r (s+1) a t w)
    (s:=Set.univ) (μ:=volume) (bound:=tensorMajorant n r (s+1))
    (univ_mem (f:=𝓝 b)) (.of_forall (fun t=>(continuous_double_insertion l ρ r s a t).aestronglyMeasurable))
    (double_insertion_integrable l ρ r s a b) (continuous_double_insertion l ρ r (s+1) a b).aestronglyMeasurable
    (.of_forall (fun w t _=>current_tensor_estimate l ρ r (s+1) a t w)) (tensorMajorant_integrable n r (s+1))
    (.of_forall (fun w t _=>actual_B_inserts_upper l ρ r s a t w))).2

theorem level_k_step_A (k n r s:ℕ)(a b:ℝ):
    HasDerivAt (fun t=>fullMassMoment k n r s t b) (fullMassMoment k n (r+1) s a b) a:=by
  unfold fullMassMoment;apply HasDerivAt.const_mul;apply HasDerivAt.fun_sum;intro ρ _
  exact (integrated_cartan_insertion_A (csLevel k) ρ r s a b).const_mul _

theorem level_k_step_B (k n r s:ℕ)(a b:ℝ):
    HasDerivAt (fullMassMoment k n r s a) (fullMassMoment k n r (s+1) a b) b:=by
  unfold fullMassMoment;apply HasDerivAt.const_mul;apply HasDerivAt.fun_sum;intro ρ _
  exact (integrated_cartan_insertion_B (csLevel k) ρ r s a b).const_mul _

theorem repeated_physical_A (k n r s:ℕ)(b:ℝ)(j:ℕ):
    iteratedDeriv j (fun a=>fullMassMoment k n r s a b)=fun a=>fullMassMoment k n (r+j) s a b:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [iteratedDeriv_succ,ih];exact funext (fun a=>(level_k_step_A k n (r+j) s a b).deriv)

theorem repeated_physical_B (k n r s:ℕ)(a:ℝ)(j:ℕ):
    iteratedDeriv j (fullMassMoment k n r s a)=fullMassMoment k n r (s+j) a:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [iteratedDeriv_succ,ih];exact funext (fun b=>(level_k_step_B k n r (s+j) a b).deriv)

theorem complete_microscopic_mass_tensor (k n r s:ℕ)(a b:ℝ):
    iteratedDeriv s (fun v=>iteratedDeriv r (fun u=>spectralTwoMass k n u v) a) b=fullMassMoment k n r s a b ∧
    iteratedDeriv r (fun u=>iteratedDeriv s (spectralTwoMass k n u) b) a=fullMassMoment k n r s a b:=by
  have eq:spectralTwoMass k n=fullMassMoment k n 0 0:=
    funext (fun a=>funext (fun b=>(empty_double_insertion_original k n a b).symm))
  rw [eq];simp only [repeated_physical_A,repeated_physical_B,Nat.zero_add,and_self]

theorem integrated_current_transposition (k n r s:ℕ)(a b:ℝ):
    fullMassMoment k n r s a b=fullMassMoment k n s r b a:=by
  let F(Z:ℝ→ℝ→ℂ):ℂ:=iteratedDeriv s (fun v=>iteratedDeriv r (fun u=>Z u v) a) b
  have swap:spectralTwoMass k n=(fun u v=>spectralTwoMass k n v u):=
    funext (fun u=>funext (fun v=>exact_level_mass_transposition k n u v))
  have eq:=congrArg F swap
  exact (complete_microscopic_mass_tensor k n r s a b).1.symm.trans
    (eq.trans (complete_microscopic_mass_tensor k n s r b a).2)

/-- The position of the original Abel limit is explicit. We do not
commute mass differentiation through a nonuniform Fresnel integral. -/
theorem original_Abel_and_multipoint {k:ℕ}(hk:0<k)(n r s:ℕ)(a b:ℝ):
    Tendsto (doubleAbel k n (-π*a) (-π*b)) (𝓝[>] 0) (𝓝 (spectralTwoMass k n a b)) ∧
    iteratedDeriv s (fun v=>iteratedDeriv r (fun u=>spectralTwoMass k n u v) a) b=
      fullMassMoment k n r s a b:=
  ⟨original_two_node_limit hk n a b,(complete_microscopic_mass_tensor k n r s a b).1⟩

#print axioms complete_microscopic_mass_tensor
#print axioms integrated_current_transposition
end AdS4CFT3.MassGas.TwoSource
