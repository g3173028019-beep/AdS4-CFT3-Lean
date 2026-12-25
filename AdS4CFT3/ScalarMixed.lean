import AdS4CFT3.ScalarCritical

/-! Mixed (Robin) source/response for the conformally coupled scalar in
the Euclidean Poincaré patch. Source units are explicit: A*trace + B*inward
normal derivative. Only nonzero boundary three-momentum is covered. -/
namespace AdS4CFT3.Scalar
open Filter
open scoped Topology
noncomputable section

/-- Regular rescaled solution u for φ=zu, mass²L²=−2 and fixed p.
Global differentiability is an extension convention for one-sided traces;
physical KG and uniqueness are required only for positive depth. -/
structure RegularRescaled (p : Fin 3 → ℝ) (u : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ u
  diffDeriv : Differentiable ℝ (deriv u)
  kg : ∀ z : ℝ, 0 < z → radialKG (-2) (momentumNorm p) (fun t => t*u t) z = 0
  decay : Tendsto u atTop (𝓝 0)

private theorem scaledProfile_regular {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p) (C : ℝ) :
    RegularRescaled p (fun s => C*profile (momentumNorm p) s) := by
  let q := momentumNorm p
  let u := fun s => C*profile q s
  have hu : Differentiable ℝ u := fun t =>
    ((profile_hasDerivAt q t).const_mul C).differentiableAt
  have hd : deriv u = fun t => C*deriv (profile q) t := deriv_const_mul_field' C
  have hdu : Differentiable ℝ (deriv u) := by
    rw [hd, profile_deriv]
    exact fun t => (((profile_hasDerivAt q t).const_mul (-q)).const_mul C).differentiableAt
  refine ⟨hu, hdu, ?_, ?_⟩
  · intro z _
    change radialKG (-2) q (fun t => t*u t) z = 0
    rw [conformal_conjugacy _ _ hu (hdu z), hd, deriv_const_mul_field, profile_second]
    dsimp [u]
    ring
  · simpa using (profile_decay hp).const_mul C

/-- Robin trace operator with the radial derivative pointing *into* the bulk. -/
def mixedTrace (A B : ℝ) (u : ℝ → ℝ) : ℝ := A*u 0+B*deriv u 0

private theorem mixedTrace_regular {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p)
    {u : ℝ → ℝ} (hu : RegularRescaled p u) (A B : ℝ) :
    mixedTrace A B u = (A-B*momentumNorm p)*u 0 := by
  obtain ⟨hd, _⟩ := boundary_response_forced hp hu.diff hu.diffDeriv hu.kg hu.decay
  rw [mixedTrace, hd]
  ring

/-- Away from a zero of A−B|p|, every mixed source determines one and only
one regular bulk solution *on the physical half-line*. Auxiliary extensions
to negative z are not asserted to be equal. -/
theorem mixed_boundary_value_unique {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p)
    (A B J : ℝ) (hdet : A-B*momentumNorm p ≠ 0) :
    ∃ u : ℝ → ℝ, RegularRescaled p u ∧ mixedTrace A B u = J ∧
      (∀ z : ℝ, 0 ≤ z → u z = (J/(A-B*momentumNorm p))*profile (momentumNorm p) z) ∧
      ∀ v : ℝ → ℝ, RegularRescaled p v → mixedTrace A B v = J →
        ∀ z : ℝ, 0 ≤ z → v z = u z := by
  let C := J/(A-B*momentumNorm p)
  let u := fun z => C*profile (momentumNorm p) z
  have hreg := scaledProfile_regular hp C
  have hu0 : u 0 = C := by simp [u, profile]
  refine ⟨u, hreg, ?_, fun _ _ => rfl, ?_⟩
  · rw [mixedTrace_regular hp hreg]
    simp [profile, C]; field_simp
  · intro v hv hsrc z hz
    rw [mixedTrace_regular hp hv] at hsrc
    obtain ⟨_, hext⟩ := boundary_response_forced hp hv.diff hv.diffDeriv hv.kg hv.decay
    have hv0 : v 0 = C := (eq_div_iff hdet).2 (by linarith only [hsrc])
    rw [hext z hz, hv0]

/-- Complete solvability criterion, including the resonant obstruction. -/
theorem mixed_source_solvable_iff {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p) (A B J : ℝ) :
    (∃ u : ℝ → ℝ, RegularRescaled p u ∧ mixedTrace A B u = J) ↔
      A-B*momentumNorm p ≠ 0 ∨ J = 0 := by
  constructor
  · rintro ⟨u, hu, hsrc⟩
    by_cases he : A-B*momentumNorm p = 0
    · right
      simpa [mixedTrace_regular hp hu, he] using hsrc.symm
    · exact Or.inl he
  · rintro (he|rfl)
    · obtain ⟨u, hu, hsrc, _, _⟩ := mixed_boundary_value_unique hp A B J he
      exact ⟨u, hu, hsrc⟩
    · have hu := scaledProfile_regular hp 0
      exact ⟨_, hu, by rw [mixedTrace_regular hp hu]; simp⟩

/-- At resonance all amplitudes are genuine homogeneous solutions.
Different labels give different boundary traces (not merely different
unphysical extensions). -/
theorem resonant_zero_source_all_traces {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p)
    (A B : ℝ) (he : A-B*momentumNorm p = 0) (C : ℝ) :
    ∃ u : ℝ → ℝ, RegularRescaled p u ∧ mixedTrace A B u = 0 ∧ u 0 = C := by
  have hu := scaledProfile_regular hp C
  exact ⟨_, hu, by rw [mixedTrace_regular hp hu, he, zero_mul], by simp [profile]⟩

/-- Pure alternate (Neumann) source maps to the inverse power |p|⁻¹ with
the sign fixed by our inward-derivative convention; q=0 is not inverted. -/
theorem alternate_response {p : Fin 3 → ℝ} (hp : 0 < momentumNorm p) {u : ℝ → ℝ}
    (hu : RegularRescaled p u) :
    u 0 = -deriv u 0 / momentumNorm p := by
  have h := (boundary_response_forced hp hu.diff hu.diffDeriv hu.kg hu.decay).1
  apply (eq_div_iff hp.ne').2
  linarith only [h]

/-- For conformally coupled f=zu and g=zv the KG radial boundary form has
continuous trace det [[u(0),v(0)],[u'(0),v'(0)]]. No equations of motion
are necessary for this kinematic boundary limit. -/
theorem conformal_flux_trace {u v : ℝ → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hdu : Continuous (deriv u)) (hdv : Continuous (deriv v)) :
    Tendsto (fun z : ℝ => wronskianFlux (fun t => t*u t) (fun t => t*v t) z)
      (𝓝[>] 0) (𝓝 (u 0 * deriv v 0 - deriv u 0 * v 0)) := by
  have hc := (hu.continuous.mul hdv).sub (hdu.mul hv.continuous)
  have he : (fun z : ℝ => wronskianFlux (fun t => t*u t) (fun t => t*v t) z)
      =ᶠ[𝓝[>] 0] fun z => u z * deriv v z - deriv u z * v z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn := (show 0 < z from hz).ne'
    change ((z*u z)*deriv (fun t : ℝ => t*v t) z-deriv (fun t : ℝ => t*u t) z*(z*v z))/z^2 = _
    have hmul (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
        deriv (fun t : ℝ => t*f t) z = f z+z*deriv f z := by
      simpa only [Pi.mul_def, id_eq, one_mul] using ((hasDerivAt_id z).mul (hf z).hasDerivAt).deriv
    rw [hmul u hu, hmul v hv]
    field_simp
    ring
  exact (tendsto_congr' he).2 (hc.continuousAt.continuousWithinAt.tendsto)

#print axioms mixed_boundary_value_unique
#print axioms mixed_source_solvable_iff
#print axioms resonant_zero_source_all_traces
#print axioms alternate_response
#print axioms conformal_flux_trace

end
end AdS4CFT3.Scalar
