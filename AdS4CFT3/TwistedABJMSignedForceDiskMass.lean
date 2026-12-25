import AdS4CFT3.TwistedABJMSplitSignedRowTransfer
import AdS4CFT3.TwistedABJMSplitContinuumExhaustion
/-! # Exact signed four-channel force and its independent weighted moments
The true diagonal source selector multiplies the original signed radial
force, not the unsigned solver potential. This signed force obeys the
same pressure bound and has the original Bernoulli mass
ΔaΔb−ΔcΔd−2πv. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Finset Set MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.ContinuumSplits
open AdS4CFT3.Twisted.RadialBethe

def sortedChemicalCharges (α β η:ℝ):Charges:=
    ⟨π/2+η-α,π/2+η+α,π/2-η-β,π/2-η+β⟩
theorem sorted_charges_sum (α β η:ℝ):(sortedChemicalCharges α β η).sum=2*π:=by
  unfold sortedChemicalCharges sum
  dsimp;ring
theorem signedRadialDisk_integrable (α β q:ℝ):
    IntegrableOn (signedRadialDisk α β q) (Ioi (0:ℝ)):=
    (((disk_log_integrable _).add (disk_log_integrable _)).sub (disk_log_integrable _)).sub (disk_log_integrable _)

theorem actual_four_channel_force_mass {α β η q:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)(Q:q∈closedChamber α β):
    2*(∫s:ℝ in Ioi 0,signedRadialDisk α β q s)=
      (sortedChemicalCharges α β η).e-(sortedChemicalCharges α β η).sum*(η-q):=by
  have ⟨a,b,c,d⟩:=physical_closed_chiral_angles A B S Q
  unfold signedRadialDisk
  rw [integral_sub (f:=fun s=>diskLog (lowLeft α q) s+diskLog (lowRight α q) s-diskLog (highLeft β q) s) (g:=diskLog (highRight β q))
    (((disk_log_integrable _).add (disk_log_integrable _)).sub (disk_log_integrable _)) (disk_log_integrable _),
    integral_sub (f:=fun s=>diskLog (lowLeft α q) s+diskLog (lowRight α q) s) (g:=diskLog (highLeft β q)) ((disk_log_integrable _).add (disk_log_integrable _)) (disk_log_integrable _),
    integral_add (f:=diskLog (lowLeft α q)) (g:=diskLog (lowRight α q)) (disk_log_integrable _) (disk_log_integrable _),
    single_disk_integral a,single_disk_integral b,single_disk_integral c,single_disk_integral d]
  unfold chordDiskMass lowLeft lowRight highLeft highRight sortedChemicalCharges e sum
  dsimp;ring

theorem signed_log_from_relative_chord_pressure {v a b c d:ℝ}
    (A:v≤a)(B:v≤b)(C:v≤c)(D:v≤d):|a+b-c-d|≤a+b+c+d-4*v:=
  abs_le.mpr ⟨by linarith,by linarith⟩

theorem signed_force_disk_pressure_control {α β x y s:ℝ}
    (A:0≤α)(B:0≤β)(S:α+β≤π)
    (X:x∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (Y:y∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (NZ:node (y-x) (-s)≠0):
    |signedRadialDisk α β (x+y) s|≤fourPressure α β (x+y) (y-x) s:=by
  have ⟨a,b,c,d⟩:=two_mark_interlacing A B S X Y
  have L(θ:ℝ)(H:θ∈Icc |y-x| (2*π-|y-x|)):diskLog (y-x) s≤diskLog θ s:=
    Real.log_le_log (norm_pos_iff.mpr NZ) (interlaced_disk_norm H s)
  exact signed_log_from_relative_chord_pressure (L _ a) (L _ b) (L _ c) (L _ d)

theorem signed_selector_bounds {α β q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (Q:q∈openChamber α β)(b:Bool):|signedSelector b α β q|≤1:=by
  have ⟨a,c⟩:=positive_two_clearances A B S Q
  have H:0<lowClear α q+highClear β q:=add_pos a c
  have X:|clearanceSelector α β q|≤1:=by
    unfold clearanceSelector
    rw [abs_div,abs_of_pos H,div_le_one H]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have E:=abs_le.mp X
  cases b
  · change |(clearanceSelector α β q-1)/2|≤1
    apply abs_le.mpr;constructor <;>linarith
  · change |(clearanceSelector α β q+1)/2|≤1
    apply abs_le.mpr;constructor <;>linarith

theorem weighted_force_disk_pressure_control {α β x y s:ℝ}
    (A:0<α)(B:0<β)(S:α+β<π)(b:Bool)
    (X:2*x∈openChamber α β)(Y:2*y∈openChamber α β)
    (NZ:node (y-x) (-s)≠0):
    |signedSelector b α β (2*x)*signedRadialDisk α β (x+y) s|≤
      fourPressure α β (x+y) (y-x) s:=by
  have X':x∈Icc ((α-π/2)/2) ((π/2-β)/2):=
    ⟨by linarith [X.1],by linarith [X.2]⟩
  have Y':y∈Icc ((α-π/2)/2) ((π/2-β)/2):=
    ⟨by linarith [Y.1],by linarith [Y.2]⟩
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (signed_selector_bounds A B S X b) (abs_nonneg _)).trans
  rw [one_mul]
  exact signed_force_disk_pressure_control A.le B.le S.le X' Y' NZ

#print axioms actual_four_channel_force_mass
#print axioms weighted_force_disk_pressure_control
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

