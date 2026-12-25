import AdS4CFT3.TwistedABJMIndependentSplitFourierMass
import AdS4CFT3.TwistedABJMSplitAnnulusCutoff
/-! # Both split tangent integrals admit a common cutoff exhaustion
Their principal closed-chamber Fourier masses are independent functions
of the continuum voltage. The one integrable log majorant controls every
finite annulus uniformly in both angular marks. The external continuum
integral uses the actual rho-squared pair intensity. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set MeasureTheory Filter
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal

def cutoffLow (m:ℕ):ℝ:=1/((m:ℝ)+1)
def cutoffHigh (m:ℕ):ℝ:=(m:ℝ)+1
def cutoffSet (m:ℕ):Set ℝ:=Ioc (cutoffLow m) (cutoffHigh m)

theorem cutoff_low_pos (m:ℕ):0<cutoffLow m:=by unfold cutoffLow;positivity
theorem cutoff_order (m:ℕ):cutoffLow m≤cutoffHigh m:=by
  unfold cutoffLow cutoffHigh
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (m:ℝ)]
theorem cutoff_low_antitone:Antitone cutoffLow:=by
  intro i j ij
  unfold cutoffLow
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith only [show (i:ℝ)≤j by exact_mod_cast ij]
theorem cutoff_high_mono:Monotone cutoffHigh:=by
  intro i j ij
  unfold cutoffHigh
  gcongr
theorem cutoff_low_zero:Tendsto cutoffLow atTop (𝓝 0):=by
  unfold cutoffLow
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
theorem cutoff_high_infinity:Tendsto cutoffHigh atTop atTop:=by
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
theorem cutoff_set_mono:Monotone cutoffSet:=by
  intro i j ij s hs
  exact ⟨(cutoff_low_antitone ij).trans_lt hs.1,hs.2.trans (cutoff_high_mono ij)⟩
theorem cutoff_set_union:(⋃m,cutoffSet m)=Ioi (0:ℝ):=by
  ext s;constructor
  · intro H
    obtain ⟨m,hm⟩:=mem_iUnion.mp H
    exact (cutoff_low_pos m).trans hm.1
  · intro H
    have h:0<s:=H
    obtain ⟨m,A,B⟩:=((cutoff_low_zero.eventually_lt_const h).and
      (cutoff_high_infinity.eventually_ge_atTop s)).exists
    exact mem_iUnion.mpr ⟨m,A,B⟩

def fullSplitMass (b:Bool)(α β q:ℝ):ℝ:=if b then α*(π/2-q) else β*(π/2+q)
theorem splitKernel_integrable (b:Bool)(α β q:ℝ):IntegrableOn (splitKernel b α β q) (Ioi (0:ℝ)):=by
  cases b
  · exact (split_disk_integrable α β q).2
  · exact (split_disk_integrable α β q).1

theorem splitKernel_majorant (b:Bool)(α β q:ℝ){s:ℝ}(S:0<s):
    |splitKernel b α β q s|≤2*diskMajorant s:=by
  have first:|firstKernel α q s|≤2*diskMajorant s:=by
    unfold firstKernel
    linarith only [(abs_sub (diskLog (lowLeft α q) s) (diskLog (lowRight α q) s)).trans (add_le_add (disk_log_uniform_majorant (lowLeft α q) S) (disk_log_uniform_majorant (lowRight α q) S))]
  have second:|secondKernel β q s|≤2*diskMajorant s:=by
    unfold secondKernel
    linarith only [(abs_sub (diskLog (highRight β q) s) (diskLog (highLeft β q) s)).trans (add_le_add (disk_log_uniform_majorant (highRight β q) S) (disk_log_uniform_majorant (highLeft β q) S))]
  cases b
  · exact second
  · exact first

theorem full_split_mass_exact (b:Bool){α β q:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (Q:q∈closedChamber α β):
    (∫s in Ioi (0:ℝ),splitKernel b α β q s)=fullSplitMass b α β q:=by
  cases b
  · exact (two_principal_split_disk_masses A B S Q).2
  · exact (two_principal_split_disk_masses A B S Q).1

theorem split_mass_cutoffs (b:Bool){α β q:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (Q:q∈closedChamber α β):
    Tendsto (fun m:ℕ=>∫s in cutoffSet m,splitKernel b α β q s) atTop
      (𝓝 (fullSplitMass b α β q)):=by
  have U:IntegrableOn (splitKernel b α β q) (⋃m,cutoffSet m):=by
    rw [cutoff_set_union]
    exact splitKernel_integrable b α β q
  have T:=tendsto_setIntegral_of_monotone
    (fun m=>show MeasurableSet (cutoffSet m) from measurableSet_Ioc) cutoff_set_mono U
  rw [cutoff_set_union,full_split_mass_exact b A B S Q] at T
  exact T

theorem split_cut_integral_bound (b:Bool)(α β q:ℝ)(m:ℕ):
    |∫s in cutoffSet m,splitKernel b α β q s|≤2*(π^2/6):=by
  have sub:cutoffSet m⊆Ioi (0:ℝ):=fun _ hs=>(cutoff_low_pos m).trans hs.1
  have ii:IntegrableOn (fun s=>2*diskMajorant s) (cutoffSet m):=
    IntegrableOn.mono_set (diskMajorant_integrable.const_mul 2) sub
  have p0:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun s=>2*diskMajorant s):=by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    have P:0≤2*diskMajorant s:=(abs_nonneg _).trans (splitKernel_majorant b α β q hs)
    exact P
  rw [←Real.norm_eq_abs]
  apply (MeasureTheory.norm_integral_le_of_norm_le ii ?_).trans
  · have H:=setIntegral_mono_set (diskMajorant_integrable.const_mul 2) p0 (Filter.Eventually.of_forall sub)
    simpa only [integral_const_mul,diskMajorant_integral] using H
  · filter_upwards [ae_restrict_mem (show MeasurableSet (cutoffSet m) from measurableSet_Ioc)] with s hs
    simpa only [Real.norm_eq_abs] using splitKernel_majorant b α β q (sub hs)

theorem actual_squared_density_split_exhaustion (b:Bool){α β:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (ρ q:ℝ→ℝ)(Q:∀t,q t∈closedChamber α β)
    (I:Integrable (fun t=>ρ t^2))
    (me:∀m,AEStronglyMeasurable (fun t:ℝ=>(∫s in cutoffSet m,splitKernel b α β (q t) s)) volume):
    Tendsto (fun m:ℕ=>2*(∫t:ℝ,(∫s in cutoffSet m,splitKernel b α β (q t) s)*ρ t^2)) atTop
      (𝓝 (2*(∫t:ℝ,fullSplitMass b α β (q t)*ρ t^2))) :=by
  have D:=tendsto_integral_of_dominated_convergence
    (fun t:ℝ=>(2*(π^2/6))*ρ t^2)
    (fun m=>(me m).mul I.aestronglyMeasurable) (I.const_mul _)
    (fun m=>Filter.Eventually.of_forall (fun t=>by
      rw [Real.norm_eq_abs]
      change |(∫s in cutoffSet m,splitKernel b α β (q t) s)*ρ t^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (ρ t))]
      exact mul_le_mul_of_nonneg_right (split_cut_integral_bound b α β (q t) m) (sq_nonneg _)))
    (ae_of_all _ (fun t=>(split_mass_cutoffs b A B S (Q t)).mul_const (ρ t^2)))
  exact D.const_mul 2

#print axioms split_mass_cutoffs
#print axioms actual_squared_density_split_exhaustion
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

