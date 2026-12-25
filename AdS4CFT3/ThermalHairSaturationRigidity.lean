import AdS4CFT3.ThermalHairRobinQuadratic

/-!
# Rigidity of equality at the Robin threshold

A pointwise Picone identity alone does not identify the nullspace of
a *limiting form*: an improper integral might vanish even when one
has not justified exhaustion by positive pieces. We first localize a
nonnegative continuous density inside an arbitrary pair of moving
radial regulators, then derive rigidity from a zero limit. Values at
the horizon and outside the physical exterior are not identified.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

/-- A finite interior slab is eventually dominated by the exhausted
integral of a nonnegative continuous exterior density. Neither cutoff
has to be monotone and the density need not be globally integrable. -/
theorem bf_slab_dominated_by_exhaustion {ι : Type*} {l : Filter ι}
    {R a b : ℝ} {s : ℝ → ℝ} (A : R<a) (B : a≤b)
    (C : ContinuousOn s (Ioi R)) (P : ∀ t, R<t → 0≤s t)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop) :
    ∀ᶠ i in l, (∫ r in a..b, s r) ≤ ∫ r in lo i..hi i, s r := by
  have X := L.eventually self_mem_nhdsWithin
  have Y := (tendsto_nhdsWithin_iff.mp L).1.eventually (Iio_mem_nhds A)
  filter_upwards [X,Y,H.eventually (eventually_ge_atTop b)] with i x y z
  have E : lo i≤hi i := y.le.trans (B.trans z)
  have Z : [[lo i,hi i]] ⊆ Ioi R := by
    rw [uIcc_of_le E]; exact fun _ h => (show R<lo i from x).trans_le h.1
  apply intervalIntegral.integral_mono_interval y.le B z _ ((C.mono Z).intervalIntegrable)
  exact (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall
    (fun t h => P t ((show R<lo i from x).trans h.1))

/-- Zero limiting square norm forces pointwise vanishing throughout
the exterior, not just an almost-everywhere statement on one interval. -/
theorem bf_zero_exhaustion_pointwise {ι : Type*} {l : Filter ι} [NeBot l]
    {R : ℝ} {s : ℝ → ℝ} (C : ContinuousOn s (Ioi R)) (P : ∀ t, R<t → 0≤s t)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop)
    (Z : Tendsto (fun i => ∫ r in lo i..hi i, s r) l (𝓝 0)) :
    ∀ t, R<t → s t=0 := by
  intro t p
  by_contra e
  have q : 0<s t := lt_of_le_of_ne (P t p) (Ne.symm e)
  let a := (R+t)/2
  let b := t+1
  have A : R<a := by dsimp [a]; linarith
  have AT : a<t := by dsimp [a]; linarith
  have TB : t<b := by dsimp [b]; linarith
  have S := intervalIntegral.integral_pos (AT.trans TB)
    (C.mono (show Icc a b ⊆ Ioi R from fun _ h => A.trans_le h.1))
    (fun r h => P r (A.trans h.1)) ⟨t,⟨AT.le,TB.le⟩,q⟩
  have D := le_of_tendsto_of_tendsto tendsto_const_nhds Z
    (bf_slab_dominated_by_exhaustion A (AT.trans TB).le C P L H)
  exact (not_lt_of_ge D) S

/-- Saturation of the lower bound is equivalent to proportionality
to the nodeless zero mode on the entire open physical exterior.
The test functions are not assumed to satisfy the Jacobi equation. -/
theorem bf_sharp_bound_equality {ι : Type*} {l : Filter ι} [NeBot l]
    {R μ κ a b E : ℝ} {D F U f u : ℝ → ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u a b)
    (N : ∀ r, R<r → qBFJacobiPrincipal D F r≠0)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a D F U u (lo i) (hi i)) l (𝓝 E)) :
    E=(κ-z.response/z.source)*a^2 ↔ ∃ c : ℝ, ∀ r, R<r → u r=c*f r := by
  have K := (bf_regulated_form_excess A T L H).mp Q
  constructor
  · intro Eq
    rw [Eq,sub_self] at K
    apply bf_ground_null_rigidity N A.nodeless A.mode.scalar T.scalar
    exact bf_zero_exhaustion_pointwise (A.square_cont T)
      (fun r p => bf_ground_square_nonnegative (A.principal r p)) L H K
  · rintro ⟨c,E⟩
    have S : ∀ r, R<r → qBFGroundSquare D F f u r=0 := by
      intro r p
      have J : u =ᶠ[𝓝 r] (fun t => c*f t) := by
        filter_upwards [Ioi_mem_nhds p] with t h using E t h
      have M := (((A.mode.scalar r p).hasDerivAt.const_mul c).congr_of_eventuallyEq J).deriv
      unfold qBFGroundSquare
      rw [M,E r p]
      field_simp [A.nodeless r p]; ring
    have B : ∀ᶠ i in l, R<lo i ∧ lo i≤hi i := by
      have I := L.eventually self_mem_nhdsWithin
      have J := (tendsto_nhdsWithin_iff.mp L).1.eventually (Iio_mem_nhds (by linarith : R<R+1))
      filter_upwards [I,J,H.eventually (eventually_ge_atTop (R+1))] with i v j h
      exact ⟨v,j.le.trans h⟩
    have V : Tendsto (fun i => ∫ r in lo i..hi i, qBFGroundSquare D F f u r) l (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [B] with i h
      rw [show (∫ r in lo i..hi i, qBFGroundSquare D F f u r)=
        ∫ _r in lo i..hi i, (0:ℝ) by
          apply intervalIntegral.integral_congr; rw [uIcc_of_le h.2]
          exact fun r j => S r (h.1.trans_le j.1)]
      simp
    exact sub_eq_zero.mp (tendsto_nhds_unique K V)

/-- At the critical mixed boundary condition the zero-energy directions
are precisely the multiples of one regular Jacobi field. -/
theorem bf_threshold_nullspace {ι : Type*} {l : Filter ι} [NeBot l]
    {R μ κ a b E : ℝ} {D F U f u : ℝ → ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u a b)
    (N : ∀ r, R<r → qBFJacobiPrincipal D F r≠0) (K : κ=z.response/z.source)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a D F U u (lo i) (hi i)) l (𝓝 E)) :
    E=0 ↔ ∃ c : ℝ, ∀ r, R<r → u r=c*f r := by
  simpa only [K,sub_self,zero_mul] using bf_sharp_bound_equality A T N L H Q

#print axioms bf_zero_exhaustion_pointwise
#print axioms bf_sharp_bound_equality
#print axioms bf_threshold_nullspace
end
end AdS4CFT3.Scalar.Thermal
