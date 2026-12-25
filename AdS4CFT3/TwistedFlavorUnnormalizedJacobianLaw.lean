import AdS4CFT3.TwistedFlavorPhysicalDiagonalMeasure
/-!
# The wall term of the unnormalized four-flavor Jacobian

The selected ordinary four-chiral Jacobian in its actual gauge chart has
the same leading logarithm as the sum of absolute *self* radial forces.
One power of the true diagonal matter product cancels this entire wall
cost, after removing its explicit holonomy modulus. These are differences
that tend to zero: the individual wall force is not assumed subleading
and is not identified with a guessed continuous tail distribution.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic Physical
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology Matrix

def absoluteSelfForce {N : ℕ} (p : Region) (w : Point N) : ℝ :=
  ∑ i,|diagForce p (2*apart w i)|

def originalDetNorm {N : ℕ} (k : ℕ) (p : Region) (η : ℝ) (w : Point N) : ℝ :=
  ‖(ordinaryFour k 1 (fug (fullMass p η)) (hol (physicalPoint k η w))).det‖

def diagonalChiralNorm {N : ℕ} (k : ℕ) (p : Region) (η : ℝ) (w : Point N) (i : Fin N) : ℝ :=
  ‖fourMatter (fug (fullMass p η)) (hol (physicalPoint k η w)) i i‖/Real.exp (4*rpart w i)

theorem true_det_positive {N k : ℕ} {p : Region} {η : ℝ} {w : Point N}
    (hk : 0<k) (S : State p (levelTime k hk) η w) : 0<originalDetNorm k p η w := by
  rw [originalDetNorm,actual_on_shell_jacobian hk S]
  exact norm_pos_iff.mpr (det_ne_zero_dissipative (k:=(k:ℝ)) (by exact_mod_cast hk.ne')
    (fun i j=>dissipative (S.1 i j)))

theorem chiral_norm_value {N : ℕ} {p : Region} {η t : ℝ} {w : Point N} (k : ℕ)
    (S : State p t η w) (i : Fin N) :
    diagonalChiralNorm k p η w i=4*diagClearProduct p (2*apart w i) := by
  rw [diagonalChiralNorm,physical_diagonal_matter k S i]
  field_simp

theorem chiral_norm_pos {N : ℕ} {p : Region} {η t : ℝ} {w : Point N} (k : ℕ)
    (S : State p t η w) (i : Fin N) : 0<diagonalChiralNorm k p η w i := by
  rw [chiral_norm_value k S i]
  exact mul_pos (by norm_num) (diagClear_pos (by simpa [two_mul] using halfOk S i i))

theorem physical_log_split {N k : ℕ} {p : Region} {η : ℝ} {w : Point N}
    (hk : 0<k) (S : State p (levelTime k hk) η w) :
    let G := fun i j=>coeff p (dif w i j)
    Real.log (originalDetNorm k p η w)=Real.log (poleRemovedJacobian (k:ℝ) G)+∑ i,Real.log (selfWeight G i) := by
  let G := fun i j=>coeff p (dif w i j)
  have nz := (true_det_positive hk S).ne'
  rw [originalDetNorm,actual_on_shell_jacobian hk S] at nz ⊢
  have pos (i : Fin N) : 0<selfWeight G i := mul_pos (by norm_num) (dissipative (S.1 i i))
  dsimp only
  rw [poleRemovedJacobian]
  push_cast
  have pz : (∏ i,selfWeight G i)≠0 := (prod_pos (fun i _=>pos i)).ne'
  rw [Real.log_div nz pz,Real.log_prod (fun i _=>(pos i).ne')]
  ring

theorem subleading_site_error (e : (n:ℕ)→Fin n→ℝ) {C : ℝ} (bound : ∀ n i,|e n i|≤C) :
    Tendsto (fun n : ℕ=>(∑ i,e n i)/sizeScale n) atTop (𝓝 0) := by
  have van : Tendsto (fun n : ℕ=>(n:ℝ)*C/sizeScale n) atTop (𝓝 0) := by
    simpa [mul_comm C] using nlog_cost C 0
  have lo : Tendsto (fun n : ℕ=> -((n:ℝ)*C/sizeScale n)) atTop (𝓝 0) := by simpa using van.neg
  have absSum (n : ℕ) : |∑ i,e n i|≤(n:ℝ)*C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa [nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>bound n i))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo van
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [←neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp (absSum n)).1 (scale_pos hn).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (abs_le.mp (absSum n)).2 (scale_pos hn).le

theorem genuine_bare_jacobian_force {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>(Real.log (originalDetNorm k p η (w n))-absoluteSelfForce p (w n))/sizeScale n)
      atTop (𝓝 0) := by
  let e := fun n (i:Fin n)=>Real.log (selfWeight (fun i j=>coeff p (dif (w n) i j)) i)-|diagForce p (2*apart (w n) i)|
  have err := subleading_site_error e (fun n i=>local_force_error ha hb (S n) i)
  have lead := (genuine_unconditional_determinant_rates hk ha hb hη w S).2
  apply (by simpa using lead.add err : Tendsto (fun n=>Real.log (poleRemovedJacobian (k:ℝ)
    (fun i j=>coeff p (dif (w n) i j)))/sizeScale n+(∑ i,e n i)/sizeScale n) atTop (𝓝 0)).congr
  intro n
  rw [physical_log_split hk (S n)]
  simp only [e,absoluteSelfForce,Finset.sum_sub_distrib]
  ring

theorem normalized_self_chiral_budget {N : ℕ} {p : Region} {η t : ℝ} {w : Point N}
    (ha : 0<p.α) (hb : 0<p.β) (k : ℕ) (S : State p t η w) (i : Fin N) :
    let W := selfWeight (fun i j=>coeff p (dif w i j)) i
    let x := diagonalChiralNorm k p η w i
    8*(a p+b p)*cosFloor p≤W*x ∧ W*x≤8*(a p+b p) := by
  let q := 2*apart w i
  have h : Independent.allowed p q := by simpa [q,two_mul] using halfOk S i i
  have g := floor_bound p ha hb ⟨h.1.le,h.2.le⟩
  have z := self_residue_exact S i
  rw [chiral_norm_value k S i]
  dsimp only
  rw [show selfWeight (fun i j=>coeff p (dif w i j)) i*(4*diagClearProduct p (2*apart w i))=
    4*(selfWeight (fun i j=>coeff p (dif w i j)) i*diagClearProduct p (2*apart w i)) by ring,z,wallResidue]
  change 8*(a p+b p)*cosFloor p≤4*(2*(a p+b p)*Real.cos q) ∧ _≤8*(a p+b p)
  have p0 := (sumpos p).le
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left g p0,mul_le_mul_of_nonneg_left (Real.cos_le_one q) p0]

#print axioms genuine_bare_jacobian_force
#print axioms normalized_self_chiral_budget
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
