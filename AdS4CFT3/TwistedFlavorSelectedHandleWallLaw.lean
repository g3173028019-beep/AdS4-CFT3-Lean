import AdS4CFT3.TwistedFlavorUnnormalizedJacobianLaw
/-!
# Diagonal-pole cancellation in the true selected genus-three handle

The genus-three localization weight contains *two* powers of the
on-shell determinant, but only one product of diagonal chiral factors.
It is therefore incorrect to drop both determinant powers. After the
exact finite-rank split, only the absolute self-force sum survives from
this entire diagonal sector at order N sqrt N. The expression on the
other side has no Jacobian left; unrestricted off-diagonal matter and
the gauge-vector/Cartan denominator remain visible.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic Physical
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def physicalMatter {N : ℕ} (k : ℕ) (p : Region) (η : ℝ) (w : Point N) (i j : Fin N) : ℂ :=
  fourMatter (fug (fullMass p η)) (hol (physicalPoint k η w)) i j

def physicalHandle {N : ℕ} (k : ℕ) (p : Region) (η : ℝ) (w : Point N) : ℂ :=
  fourHandle k 1 (fug (fullMass p η)) (hol (physicalPoint k η w))

def handleRemainder {N : ℕ} (k : ℕ) (p : Region) (η : ℝ) (w : Point N) : ℝ :=
  (∑ i,∑ j∈univ.erase i,Real.log ‖physicalMatter k p η w i j‖)+4*(∑ i,rpart w i)-
    2*Real.log ‖denominator (hol (physicalPoint k η w))‖

theorem selected_factors_nonzero {N k : ℕ} {p : Region} {η : ℝ} {w : Point N}
    (hk : 0<k) (S : State p (levelTime k hk) η w) :
    denominator (hol (physicalPoint k η w))≠0 ∧ ∀ i j,physicalMatter k p η w i j≠0 := by
  obtain ⟨H,hp,eq⟩ := Baryonic.positiveHandle hk S
  have nz : fourHandle k 1 (fug (fullMass p η)) (hol (physicalPoint k η w))≠0 :=
    eq ▸ (Complex.ofReal_ne_zero.mpr hp.ne')
  have md : (∏ i,∏ j,physicalMatter k p η w i j)≠0 := by
    intro z
    unfold fourHandle at nz
    change _* (∏ i,∏ j,physicalMatter k p η w i j)/_≠0 at nz
    simp [z] at nz
  constructor
  · intro z;simp [fourHandle,z] at nz
  · intro i j
    exact prod_ne_zero_iff.mp (prod_ne_zero_iff.mp md i (mem_univ _)) j (mem_univ _)

theorem log_four_matter_self {N k : ℕ} {p : Region} {η : ℝ} {w : Point N}
    (hk : 0<k) (S : State p (levelTime k hk) η w) (i : Fin N) :
    Real.log ‖physicalMatter k p η w i i‖ =
      Real.log (diagonalChiralNorm k p η w i)+4*rpart w i := by
  have nz := (selected_factors_nonzero hk S).2 i i
  change Real.log ‖physicalMatter k p η w i i‖=Real.log (‖physicalMatter k p η w i i‖ / _) + _
  rw [Real.log_div (norm_ne_zero_iff.mpr nz) (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem handle_log_split {N k : ℕ} {p : Region} {η : ℝ} {w : Point N}
    (hk : 0<k) (S : State p (levelTime k hk) η w) :
    Real.log ‖physicalHandle k p η w‖=2*Real.log (originalDetNorm k p η w)+
      (∑ i,Real.log (diagonalChiralNorm k p η w i))+handleRemainder k p η w := by
  let Y := fug (fullMass p η)
  let z := hol (physicalPoint k η w)
  let M := physicalMatter k p η w
  let J := originalDetNorm k p η w
  obtain ⟨den,hm⟩ := selected_factors_nonzero hk S
  have pos (i j) : 0<‖M i j‖ := norm_pos_iff.mpr (hm i j)
  have prodI (i) : 0<∏ j,‖M i j‖ := prod_pos (fun j _=>pos i j)
  have prodAll := prod_pos (s:=univ) (fun i _=>prodI i)
  have value : ‖physicalHandle k p η w‖=J^2*(∏ i,∏ j,‖M i j‖)/‖denominator z‖^2 := by
    simp [physicalHandle,fourHandle,J,originalDetNorm,M,physicalMatter,z,Y, norm_div,norm_mul,norm_pow,norm_prod]
  rw [value,Real.log_div (mul_pos (pow_pos (true_det_positive hk S) _) prodAll).ne'
      (pow_ne_zero _ (norm_ne_zero_iff.mpr den)),
    Real.log_mul (pow_pos (true_det_positive hk S) _).ne' prodAll.ne',Real.log_pow,Real.log_pow,
    Real.log_prod (fun i _=>(prodI i).ne')]
  have rows (i : Fin N) : Real.log (∏ j,‖M i j‖) =
      (∑ j∈univ.erase i,Real.log ‖M i j‖)+(Real.log (diagonalChiralNorm k p η w i)+4*rpart w i) := by
    rw [Real.log_prod (fun j _=>(pos i j).ne'),←sum_erase_add _ _ (mem_univ i),
      show Real.log ‖M i i‖=_ from log_four_matter_self hk S i]
  simp only [rows,sum_add_distrib,←mul_sum]
  dsimp only [J,M,z,Y,handleRemainder]
  push_cast
  ring

theorem self_matter_error_bounded {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (k : ℕ) (S : State p t η w) (i : Fin N) :
    let F := fun i j=>coeff p (dif w i j)
    |Real.log (selfWeight F i)+Real.log (diagonalChiralNorm k p η w i)| ≤
      max |Real.log (8*(a p+b p)*cosFloor p)| |Real.log (8*(a p+b p))| := by
  dsimp only
  have wp : 0<selfWeight (fun i j=>coeff p (dif w i j)) i :=
    mul_pos (by norm_num) (dissipative (S.1 i i))
  have xp := chiral_norm_pos k S i
  rw [←Real.log_mul wp.ne' xp.ne']
  have q := normalized_self_chiral_budget ha hb k S i
  have l := Real.log_le_log (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) (sumpos p)) (floor_positive p ha hb)) q.1
  have u := Real.log_le_log (mul_pos wp xp) q.2
  have nm : -(max (abs (Real.log (8*(a p+b p)*cosFloor p))) (abs (Real.log (8*(a p+b p))))) ≤
      Real.log (8*(a p+b p)*cosFloor p) :=
    (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
  exact abs_le.mpr ⟨nm.trans l,u.trans ((le_abs_self _).trans (le_max_right ..))⟩

theorem genuine_self_chiral_cancellation {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>(Real.log (originalDetNorm k p η (w n))+
      ∑ i,Real.log (diagonalChiralNorm k p η (w n) i))/sizeScale n) atTop (𝓝 0) := by
  let G := fun n (i j:Fin n)=>coeff p (dif (w n) i j)
  let e := fun n (i:Fin n)=>Real.log (selfWeight (G n) i)+Real.log (diagonalChiralNorm k p η (w n) i)
  have err := subleading_site_error e (fun n i=>self_matter_error_bounded ha hb k (S n) i)
  have R := (genuine_unconditional_determinant_rates hk ha hb hη w S).2
  apply (by simpa using R.add err : Tendsto (fun n=>Real.log (poleRemovedJacobian (k:ℝ) (G n))/sizeScale n+
      (∑ i,e n i)/sizeScale n) atTop (𝓝 0)).congr
  intro n
  rw [physical_log_split hk (S n)]
  simp only [G,e,sum_add_distrib]
  ring

theorem genuine_selected_handle_reduction {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>(Real.log ‖physicalHandle k p η (w n)‖-
      (absoluteSelfForce p (w n)+handleRemainder k p η (w n)))/sizeScale n) atTop (𝓝 0) := by
  have cancel := genuine_self_chiral_cancellation hk ha hb hη w S
  have bare := genuine_bare_jacobian_force hk ha hb hη w S
  apply (by simpa using cancel.add bare : Tendsto (fun n=>(Real.log (originalDetNorm k p η (w n))+
      ∑ i,Real.log (diagonalChiralNorm k p η (w n) i))/sizeScale n+
      (Real.log (originalDetNorm k p η (w n))-absoluteSelfForce p (w n))/sizeScale n) atTop (𝓝 0)).congr
  intro n
  rw [handle_log_split hk (S n)]
  ring

#print axioms genuine_self_chiral_cancellation
#print axioms genuine_selected_handle_reduction
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
