import AdS4CFT3.DiskBlackBraneProperVolumeMismatch

/-!
# Quantitative entanglement-wedge rigidity in physical units

The static RT dictionary multiplies the dimensionless area by L²/(4G₄).
For the neutral thermal disk, any Borel competitor of finite relative
current mass with the fixed compact trace obeys
S[competitor]−S[disk] ≥ C·Vol_proper(competitor △ wedge)².
Consequently an arbitrary sequence approaching the RT entropy converges
in *proper* symmetric-difference volume. The local constant depends on
the chosen exterior cylinder, AdS scale, Newton constant, and reference disk.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def localRTEntropy {M R : ℝ} (B : ExteriorBox M R) (L G : ℝ) (θ : ℝ→ℝ→ℝ→ℝ) :=
  L^2/(4*G)*relativeCurrentMass B θ

theorem reference_entropy_area {M R : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (L G : ℝ) :
    localRTEntropy B L G (referenceOccupancy M R)=L^2/(4*G)*(2*π*leafAnnulusRayArea M R B.a B.b) := by
  rw [localRTEntropy,reference_current_exact B hM hr]

theorem proper_entropy_stability {M R L G : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hL : 0<L) (hG : 0<G) :
    ∃k>0,∀θ : ℝ→ℝ→ℝ→ℝ,BorelOccupation B θ → BddAbove (currentScores B θ) →
      k*(properMismatchVolume B L θ)^2≤localRTEntropy B L G θ-localRTEntropy B L G (referenceOccupancy M R) := by
  obtain ⟨c,cp,C⟩ := relative_current_quadratic B hM hr
  let T := L^2/(4*G)
  let J := L^3*maxBoxJacobian B
  have tp : 0<T := div_pos (sq_pos_of_pos hL) (mul_pos (by norm_num) hG)
  have jp : 0<J := mul_pos (pow_pos hL 3) (maxBoxJacobian_pos B)
  let k := T*c/J^2
  have kp : 0<k := div_pos (mul_pos tp cp) (sq_pos_of_pos jp)
  refine ⟨k,kp,?_⟩
  intro θ S fin
  have W := proper_volume_comparison B hM hr hL S
  have V := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ W.1 W.2 2) kp.le
  have Q := mul_le_mul_of_nonneg_left (C θ S fin) tp.le
  have I : k*(J*bulkMismatchMass B θ)^2=T*(c*(bulkMismatchMass B θ)^2) := by
    dsimp only [k]; field_simp [jp.ne'] <;> ring
  change k*(properMismatchVolume B L θ)^2≤k*(J*bulkMismatchMass B θ)^2 at V
  change _≤T*relativeCurrentMass B θ-T*relativeCurrentMass B (referenceOccupancy M R)
  rw [←mul_sub]; exact (V.trans_eq I).trans Q

theorem near_minimizer_volume_bound {M R L G : ℝ} (B : ExteriorBox M R) (hM : 0≤M) (hr : 0<R) (hL : 0<L) (hG : 0<G) :
    ∃k>0,∀θ : ℝ→ℝ→ℝ→ℝ,BorelOccupation B θ → BddAbove (currentScores B θ) →
      properMismatchVolume B L θ≤sqrt ((localRTEntropy B L G θ-localRTEntropy B L G (referenceOccupancy M R))/k) := by
  obtain ⟨k,kp,C⟩ := proper_entropy_stability B hM hr hL hG
  refine ⟨k,kp,?_⟩
  intro θ S fin
  have Q := C θ S fin
  have W := (proper_volume_comparison B hM hr hL S).1
  have E := (mul_nonneg kp.le (sq_nonneg _)).trans Q
  apply (le_sqrt W (div_nonneg E kp.le)).mpr ((le_div_iff₀ kp).mpr ?_)
  rwa [mul_comm]

theorem entropy_minimizing_volume_convergence {ι : Type*} {l : Filter ι} {M R L G : ℝ} (B : ExteriorBox M R)
    (hM : 0≤M) (hr : 0<R) (hL : 0<L) (hG : 0<G) (u : ι→ℝ→ℝ→ℝ→ℝ) (borel : ∀i,BorelOccupation B (u i))
    (finiteArea : ∀i,BddAbove (currentScores B (u i))) (limit : Tendsto (fun i=>localRTEntropy B L G (u i)) l
      (𝓝 (localRTEntropy B L G (referenceOccupancy M R)))) : Tendsto (fun i=>properMismatchVolume B L (u i)) l (𝓝 0) := by
  obtain ⟨k,kp,Q⟩ := near_minimizer_volume_bound B hM hr hL hG
  have U := ((limit.sub_const (localRTEntropy B L G (referenceOccupancy M R))).div_const k).sqrt
  rw [sub_self,zero_div,sqrt_zero] at U
  exact squeeze_zero' (Eventually.of_forall (fun i=>(proper_volume_comparison B hM hr hL (borel i)).1))
    (Eventually.of_forall (fun i=>Q (u i) (borel i) (finiteArea i))) U

#print axioms proper_entropy_stability
#print axioms entropy_minimizing_volume_convergence
end AdS4CFT3.DiskThermal.BlackBrane
