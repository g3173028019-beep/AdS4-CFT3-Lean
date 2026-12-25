import AdS4CFT3.TwistedFlavorPositiveHandleRate
/-!
# A physical one-body moment and the diagonal force budget

Radial weak convergence alone does not control an unbounded first
absolute moment. An admissible sign-valued phase probe in the original
finite Bethe minimax does. Moreover the *signed* four-channel force of
an off-diagonal pair is bounded by its positive handle pressure: the
vector log cancels between the two positive and negative charges. Thus
the diagonal tail is controlled without treating it as regular.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def testAmplitude (p:Region) (η:ℝ) : ℝ := min (η-lower p) (upper p-η)
def signProbe (v x:ℝ) : ℝ := if 0≤x then v else -v
def absoluteRadius {n:ℕ} (w:Point n) : ℝ := ∑ i,|rpart w i|

theorem test_amplitude_pos {p:Region} {η:ℝ} (h:Independent.allowed p η) : 0<testAmplitude p η :=
  lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2)

theorem sign_physical {p:Region} {η:ℝ} (h:Independent.allowed p η) (x:ℝ) :
    volt (sortedD p η) (signProbe (testAmplitude p η) x) := by
  rw [sorted_volt];unfold signProbe
  have u := min_le_right (η-lower p) (upper p-η)
  have l := min_le_left (η-lower p) (upper p-η)
  have pos := test_amplitude_pos h
  change testAmplitude p η≤_ at u l
  split <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem signed_position {n:ℕ} (w:Point n) (a:ℝ) (i:Fin n) :
    position w i*signProbe a (position w i)=a*|rpart w i|/Real.sqrt n := by
  have ringSign (x:ℝ) : x*signProbe a x=a*|x| := by
    unfold signProbe;split_ifs with e
    · rw [abs_of_nonneg e];ring
    · rw [abs_of_nonpos (le_of_not_ge e)];ring
  rw [ringSign,position,abs_div,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)];ring

theorem genuine_absolute_radius_budget {n k:ℕ} {p:Region} {η:ℝ} {w:Point n}
    (hk:0<k) (hn:0<n) (hη:Independent.allowed p η) (S:State p (levelTime k hk) η w) :
    (k:ℝ)*testAmplitude p η*absoluteRadius w/sizeScale n≤vacuumValue k p η w := by
  let a:=testAmplitude p η
  let v:=fun i=>signProbe a (position w i)
  have vc (i:Fin n) : volt (sortedD p η) (v i) := sign_physical hη _
  have b:=true_test hk hn S v vc
  have pnon (i j:Fin n) :
      0≤V p |rpart w i-rpart w j| (η-(v i+v j)/2) := by
    have I:η-v i∈Icc (lower p) (upper p):=(sorted_volt p η _).1 (vc i)
    have J:η-v j∈Icc (lower p) (upper p):=(sorted_volt p η _).1 (vc j)
    exact V_closed_nonneg ⟨by linarith [I.1,J.1],by linarith [I.2,J.2]⟩ (abs_nonneg _)
  have nn : 0≤(∑ i,∑ j,V p |rpart w i-rpart w j| (η-(v i+v j)/2))/((n:ℝ)*Real.sqrt n) :=
    div_nonneg (sum_nonneg (fun i _=>sum_nonneg (fun j _=>pnon i j))) (scale_pos hn).le
  have low := (le_add_of_nonneg_right nn).trans b
  change (k:ℝ)*(∑ i,position w i*signProbe a (position w i))/n≤_ at low
  simp only [signed_position,←sum_div,←mul_sum] at low
  apply le_trans (le_of_eq _) low
  dsimp only [a,absoluteRadius,sizeScale];ring

theorem force_by_pair_pressure {N k:ℕ} {p:Region} {η:ℝ} {w:Point N}
    (hk:0<k) (S:State p (levelTime k hk) η w) {i j:Fin N} (ij:i≠j) :
    |radK p (rpart w i-rpart w j) (apart w i+apart w j)|≤genuineDiskPair p w i j := by
  let x:=apart w i;let y:=apart w j;let s:=|rpart w j-rpart w i|
  have hx:=Baryonic.angles S i;have hy:=Baryonic.angles S j
  have n:=short_vector_nz hk S ij
  obtain ⟨a,b,c,d⟩:=physical_phase_interlacing (p:=p) ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩
  have L {θ:ℝ} (T:θ∈Icc |y-x| (2*Real.pi-|y-x|)) :=
    Real.log_le_log (norm_pos_iff.mpr n) (disk_node_order T s)
  have eq:radK p (rpart w i-rpart w j) (x+y)=radK p s (x+y) := by
    rw [show s=|rpart w i-rpart w j| from abs_sub_comm ..]
    rcases le_total 0 (rpart w i-rpart w j) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,rad_even (halfOk S i j)]
  rw [eq,←modulus_force (halfOk S i j)]
  change |channels p (x+y) (fun θ=>realLog θ (-s))|≤pairDiskKernel p (x+y) (y-x) s
  unfold channels pairDiskKernel chiralLog realLog
  apply abs_le.mpr
  constructor <;> linarith only [L a,L b,L c,L d]

theorem self_force_bounded_by_pressure {N k:ℕ} {p:Region} {η:ℝ} {w:Point N}
    (hk:0<k) (S:State p (levelTime k hk) η w) :
    absoluteSelfForce p w≤(k:ℝ)*absoluteRadius w+diskPairSum p w := by
  let g:=fun i j=>radK p (rpart w i-rpart w j) (apart w i+apart w j)
  have row (i:Fin N) : |diagForce p (2*apart w i)|≤(k:ℝ)*|rpart w i|+
      ∑ j∈univ.erase i,genuineDiskPair p w i j := by
    have rr:=Baryonic.radialEq S i
    change rpart w i=(k:ℝ)⁻¹*∑ j,g i j at rr
    have n0:(k:ℝ)≠0 := by exact_mod_cast hk.ne'
    field_simp at rr
    have all:=sum_erase_add univ (g i) (mem_univ i)
    have E:diagForce p (2*apart w i)=(k:ℝ)*rpart w i-∑ j∈univ.erase i,g i j := by
      change _+g i i=_ at all
      have eq:g i i=diagForce p (2*apart w i) := by simp [g,diagForce,two_mul]
      rw [eq] at all;linarith only [rr,all]
    rw [E]
    have off:|∑ j∈univ.erase i,g i j|≤∑ j∈univ.erase i,genuineDiskPair p w i j :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj=>force_by_pair_pressure hk S (ne_of_mem_erase hj).symm))
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k (α:=ℝ))]
    exact add_le_add le_rfl off
  have H:=sum_le_sum (s:=univ) (fun i _=>row i)
  simpa only [absoluteSelfForce,absoluteRadius,diskPairSum,sum_add_distrib,←mul_sum] using H

#print axioms genuine_absolute_radius_budget
#print axioms self_force_bounded_by_pressure
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
