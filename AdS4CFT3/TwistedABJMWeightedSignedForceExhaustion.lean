import AdS4CFT3.TwistedABJMMarkedSplitForceKernels
/-! # Integrating the selector-weighted signed two-particle force
Each of the two magnetic diagonal corrections uses a different smooth
selector. Its absolute value stays below one even at the two saturated
endpoints. A common integrable majorant therefore transports the
weighted signed-force annuli to the independently integrated full mass. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal

def weightedSignedDisk (b:Bool)(α β q s:ℝ):ℝ:=
  signedSelector b α β q*signedRadialDisk α β q s
def weightedSignedMass (b:Bool)(α β η q:ℝ):ℝ:=
  signedSelector b α β q*((sortedChemicalCharges α β η).e-(sortedChemicalCharges α β η).sum*(η-q))/2

theorem closed_selector_bound {α β q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)(b:Bool)
    (Q:q∈closedChamber α β):|signedSelector b α β q|≤1:=by
  rcases Q.1.eq_or_lt with L|L
  · have Z:clearanceSelector α β q=1:=L ▸ (selector_at_walls A B S).1
    cases b <;>norm_num [signedSelector,Z]
  rcases Q.2.eq_or_lt with R|R
  · have Z:clearanceSelector α β q= -1:=R.symm ▸ (selector_at_walls A B S).2
    cases b <;>norm_num [signedSelector,Z]
  exact signed_selector_bounds A B S ⟨L,R⟩ b

theorem signedRadialDisk_majorant (α β q:ℝ){s:ℝ}(S:0<s):
    |signedRadialDisk α β q s|≤4*diskMajorant s:=by
  let a:=diskLog (lowLeft α q) s;let b:=diskLog (lowRight α q) s
  let c:=diskLog (highLeft β q) s;let d:=diskLog (highRight β q) s
  have A:|a|≤diskMajorant s:=disk_log_uniform_majorant _ S
  have B:|b|≤diskMajorant s:=disk_log_uniform_majorant _ S
  have C:|c|≤diskMajorant s:=disk_log_uniform_majorant _ S
  have D:|d|≤diskMajorant s:=disk_log_uniform_majorant _ S
  change |a+b-c-d|≤_
  linarith only [(abs_sub (a+b-c) d).trans (add_le_add
    ((abs_sub (a+b) c).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl),A,B,C,D]

theorem weightedSignedDisk_majorant {α β q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)(b:Bool)
    (Q:q∈closedChamber α β){s:ℝ}(R:0<s):
    |weightedSignedDisk b α β q s|≤4*diskMajorant s:=by
  unfold weightedSignedDisk
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (closed_selector_bound A B S b Q) (abs_nonneg _)).trans
  rw [one_mul]
  exact signedRadialDisk_majorant α β q R

theorem weightedSignedDisk_integrable (b:Bool)(α β q:ℝ):
    IntegrableOn (weightedSignedDisk b α β q) (Ioi (0:ℝ)):=
  (signedRadialDisk_integrable α β q).const_mul _

theorem weightedSignedDisk_mass (b:Bool){α β η q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (Q:q∈closedChamber α β):
    (∫s in Ioi (0:ℝ),weightedSignedDisk b α β q s)=weightedSignedMass b α β η q:=by
  unfold weightedSignedDisk weightedSignedMass
  rw [integral_const_mul]
  have E:=actual_four_channel_force_mass (η:=η) A.le B.le S.le Q
  linarith only [congrArg (fun x:ℝ=>signedSelector b α β q*x) E]

theorem weighted_signed_cutoff_mass (b:Bool){α β η q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)(Q:q∈closedChamber α β):
    Tendsto (fun m:ℕ=>∫s in cutoffSet m,weightedSignedDisk b α β q s) atTop
      (𝓝 (weightedSignedMass b α β η q)):=by
  have I:IntegrableOn (weightedSignedDisk b α β q) (⋃m,cutoffSet m):=by
    rw [cutoff_set_union];exact weightedSignedDisk_integrable b α β q
  have T:=tendsto_setIntegral_of_monotone
    (fun m=>show MeasurableSet (cutoffSet m) from measurableSet_Ioc) cutoff_set_mono I
  rw [cutoff_set_union,weightedSignedDisk_mass b A B S Q] at T
  exact T

theorem weighted_signed_cutoff_bound (b:Bool){α β q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)(Q:q∈closedChamber α β)(m:ℕ):
    |∫s in cutoffSet m,weightedSignedDisk b α β q s|≤4*(π^2/6):=by
  have sub:cutoffSet m⊆Ioi (0:ℝ):=fun _ hs=>(cutoff_low_pos m).trans hs.1
  have ii:IntegrableOn (fun s=>4*diskMajorant s) (cutoffSet m):=
    IntegrableOn.mono_set (diskMajorant_integrable.const_mul 4) sub
  have p0:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun s=>4*diskMajorant s):=by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    exact (abs_nonneg _).trans (weightedSignedDisk_majorant A B S b Q hs)
  rw [←Real.norm_eq_abs]
  apply (MeasureTheory.norm_integral_le_of_norm_le ii ?_).trans
  · have H:=setIntegral_mono_set (diskMajorant_integrable.const_mul 4) p0 (Filter.Eventually.of_forall sub)
    simpa only [integral_const_mul,diskMajorant_integral] using H
  · filter_upwards [ae_restrict_mem (show MeasurableSet (cutoffSet m) from measurableSet_Ioc)] with s hs
    simpa only [Real.norm_eq_abs] using weightedSignedDisk_majorant A B S b Q (sub hs)

theorem weighted_signed_profile_exhaustion (b:Bool){α β η:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (ρ q:ℝ→ℝ)(Q:∀t,q t∈closedChamber α β)(I:Integrable (fun t=>ρ t^2))
    (me:∀m,AEStronglyMeasurable (fun t:ℝ=>(∫s in cutoffSet m,weightedSignedDisk b α β (q t) s)) volume):
    Tendsto (fun m:ℕ=>2*(∫t:ℝ,(∫s in cutoffSet m,weightedSignedDisk b α β (q t) s)*ρ t^2)) atTop
      (𝓝 (2*(∫t:ℝ,weightedSignedMass b α β η (q t)*ρ t^2))):=by
  have D:=tendsto_integral_of_dominated_convergence
    (fun t:ℝ=>(4*(π^2/6))*ρ t^2)
    (fun m=>(me m).mul I.aestronglyMeasurable) (I.const_mul _)
    (fun m=>Filter.Eventually.of_forall (fun t=>by
      rw [Real.norm_eq_abs]
      change |(∫s in cutoffSet m,weightedSignedDisk b α β (q t) s)*ρ t^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (ρ t))]
      exact mul_le_mul_of_nonneg_right (weighted_signed_cutoff_bound b A B S (Q t) m) (sq_nonneg _)))
    (ae_of_all _ (fun t=>(weighted_signed_cutoff_mass b (η:=η) A B S (Q t)).mul_const (ρ t^2)))
  exact D.const_mul 2

#print axioms weighted_signed_profile_exhaustion
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

