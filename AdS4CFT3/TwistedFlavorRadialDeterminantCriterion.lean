import AdS4CFT3.TwistedFlavorCollectiveRadial
import AdS4CFT3.TwistedBetheKernelClearance
import AdS4CFT3.TwistedBetheSharpWallLaw
import AdS4CFT3.TwistedRadialMixedEnvelope
import AdS4CFT3.TwistedRadialLogCosts
/-!
# Microscopic radial determinant bounds in the original four-flavor vacuum

The lower bound is in the original discrete vacuum, with no spacing
or asymptotic hypotheses. It uses one diagonal angular stiffness and
the product of consecutive actual scattering dissipations. The upper
bound needs a lower bound on radial separation but not a lower bound
on the wall clearance of any self-pole. Together with the diameter
estimate these replace the radial determinant by testable, physically
distinct conditions.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Matrix Finset Complex
open Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open scoped Matrix Polynomial Topology

theorem discrete_column_charge {N : ℕ} (k : ℝ) (G : Fin N→Fin N→ℂ)
    (H : ∀ i j,star (G i j) = -G j i) (b : Fin N) : (∑ j,mixedBlock k G j b)=k := by
  have e := congrFun (mixed_translation_left k G H) b
  simpa [Matrix.mulVec,dotProduct,collectiveRadial] using e

/-- Every object is an original block; no comparison matrix in this
conclusion stands in for the actual radial Hessian. -/
theorem physical_spanning_det {n : ℕ} {k : ℝ} (hk : k≠0)
    (G : Fin (n+1)→Fin (n+1)→ℂ) (H : ∀ i j,star (G i j) = -G j i)
    (Y : ∀ i j,0<pairDiss G i j) (b : Fin (n+1)) :
    k^2/(angularBlock G b b)*(∏ i : Fin n,pairDiss G i.castSucc i.succ/2) ≤ (radialSchur k G).det := by
  exact radial_spanning_path _ _ _ (angular_posDef G H Y) (radialSchur_posDef k G hk H Y).isHermitian
    (pairDiss G) (fun i j => (Y i j).le) (radial_energy G H) b hk
    (discrete_column_charge k G H b) (fun i => Y _ _)

theorem physical_diameter_det {n : ℕ} {k : ℝ} (hk : k≠0)
    (G : Fin (n+1)→Fin (n+1)→ℂ) (H : ∀ i j,star (G i j) = -G j i)
    (Y : ∀ i j,0<pairDiss G i j) (b : Fin (n+1)) (r : Fin (n+1)→ℝ) {c : ℝ} (hc : 0<c)
    (floor : ∀ i : Fin n,c*Real.exp (-(r i.succ-r i.castSucc)) ≤ pairDiss G i.castSucc i.succ) :
    k^2/(angularBlock G b b)*(c/2)^n*Real.exp (-(r (Fin.last n)-r 0)) ≤ (radialSchur k G).det := by
  exact radial_diameter_lower _ _ _ (angular_posDef G H Y) (radialSchur_posDef k G hk H Y).isHermitian
    (pairDiss G) (fun i j => (Y i j).le) (radial_energy G H) b hk
    (discrete_column_charge k G H b) r hc floor

theorem original_score {N : ℕ} {p : Region} {t η : ℝ} {w : Point N} (S : State p t η w)
    (i j : Fin N) :
    coeff p (dif w i j) = AdS4CFT3.Twisted.KernelClearance.score (a p) (b p)
      (rpart w j-rpart w i) (apart w i+apart w j) := by
  rw [pairedDif S]
  rfl

theorem genuine_offdiagonal_cap {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) {δ : ℝ} (hδ : 0<δ)
    (i j : Fin N) (sep : δ≤|rpart w j-rpart w i|) :
    ‖coeff p (dif w i j)‖ ≤ 2*(1+δ⁻¹)/cosFloor p := by
  rw [original_score S]
  have q := halfOk S i j
  exact AdS4CFT3.Twisted.KernelClearance.score_separated hδ sep (floor_positive p ha hb)
    (floor_bound p ha hb ⟨q.1.le,q.2.le⟩) _ _

theorem genuine_self_diss_lower {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (i : Fin N) :
    cosFloor p ≤ -(coeff p (dif w i i)).im := by
  have q := halfOk S i i
  have gap := sin_range q
  let δ := min (a p+Real.sin (apart w i+apart w i)) (b p-Real.sin (apart w i+apart w i))
  have d : 0<δ := lt_min (by linarith [gap.1]) (by linarith [gap.2])
  rw [original_score S,sub_self]
  exact (AdS4CFT3.Twisted.KernelClearance.diagonal_window d (floor_positive p ha hb)
    (floor_bound p ha hb ⟨q.1.le,q.2.le⟩) (min_le_left ..) (min_le_right ..)
    (a_le p) (b_le p)).1

theorem genuine_angular_floor {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) (x : Fin N→ℝ) :
    let G := fun i j => coeff p (dif w i j)
    (2*cosFloor p)*sqMass x ≤ AdS4CFT3.Twisted.RadialPinning.energy (angularBlock G) x := by
  dsimp only
  have lower := angular_diagonal_energy_lower _ (genuine_pair_symmetry S)
    (fun i j => dissipative (S.1 i j)) x
  apply le_trans _ lower
  rw [sqMass,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (genuine_self_diss_lower ha hb S i) (by norm_num : (0:ℝ)≤2))
    (sq_nonneg _)

/-- Only radial avoidance of distinct-site collisions appears. All
diagonal wall clearances may be exponentially small in the rank. -/
theorem genuine_separated_radial_det_upper {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) {k δ : ℝ} (hk : k≠0) (hδ : 0<δ)
    (sep : ∀ i j,i≠j → δ≤|rpart w j-rpart w i|) :
    let G := fun i j => coeff p (dif w i j)
    let M := 2*(1+δ⁻¹)/cosFloor p
    (radialSchur k G).det ≤ (spectralCap N k M (2*cosFloor p))^N := by
  dsimp only
  let G := fun i j => coeff p (dif w i j)
  have H := genuine_pair_symmetry S
  have Y (i j : Fin N) : 0<pairDiss G i j := dissipative (S.1 i j)
  have hC := floor_positive p ha hb
  apply radial_det_upper (radialBlock G) (pairRe G) _ k (angular_posDef G H Y)
    (radialSchur_posDef k G hk H Y) (anti_conj_parts G H).1 (pairDiss G) (radial_energy G H)
    (by positivity) (by positivity)
  · intro i j ij
    exact ((neg_le_abs _).trans (Complex.abs_im_le_norm _)).trans (genuine_offdiagonal_cap ha hb S hδ i j (sep i j ij))
  · intro i j ij
    exact (Complex.abs_re_le_norm _).trans (genuine_offdiagonal_cap ha hb S hδ i j (sep i j ij))
  · exact genuine_angular_floor ha hb S

theorem genuine_spanning_det {n : ℕ} {p : Region} {t η : ℝ} {w : Point (n+1)}
    (S : State p t η w) {k : ℝ} (hk : k≠0) (b : Fin (n+1)) :
    let G := fun i j => coeff p (dif w i j)
    k^2/(angularBlock G b b)*(∏ i : Fin n,pairDiss G i.castSucc i.succ/2) ≤ (radialSchur k G).det := by
  exact physical_spanning_det hk _ (genuine_pair_symmetry S) (fun i j => dissipative (S.1 i j)) b

/-- At t=1 the simultaneous-wall family is the original physical
kernel. The algebraic wall scaling does not assume other members solve
the Bethe equations. -/
theorem genuine_self_scaling_order {n : ℕ} {p : Region} {τ η : ℝ} {w : Point (n+1)}
    (S : State p τ η w) {k : ℝ} (hk : k≠0) :
    let G := fun i j => coeff p (dif w i j)
    let J := jMatrix (k:ℂ) (removeSelf G)
    let P := polePolynomial (wallTransfer J) (fun i => G i i)
    P.natDegree=n ∧ P.leadingCoeff≠0 := by
  dsimp only
  have e := sharp_wall_order hk (fun i j => coeff p (dif w i j))
    (fun i j _ => dissipative (S.1 i j)) (fun i => coeff p (dif w i i))
    (fun i => by have pos := dissipative (S.1 i i);linarith)
  exact ⟨e.1,e.2.2⟩

#print axioms genuine_spanning_det
#print axioms genuine_separated_radial_det_upper
#print axioms genuine_self_scaling_order
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
