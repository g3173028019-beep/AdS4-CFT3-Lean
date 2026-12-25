import AdS4CFT3.TwistedFlavorDiagonalWallResidue
/-!
# Reading the diagonal residues in the original physical handle factors

No change of gauge or real cut-off is hidden in the observables here.
The on-shell matrix ordinaryFour on the dressed physical point coincides
with the computed logarithmic Jacobian. The four-matter self factor
equals 4 exp(4r_i) times the two simple chiral sine distances; multiplying
that factor by the true stiffness cancels its singularity exactly.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic Physical
open scoped Matrix ComplexConjugate

theorem central_phase_unit (θ : ℝ) : ‖Strip.phaseM θ‖=1 := by
  simp [Strip.phaseM,Strip.imShift,Complex.norm_exp,Complex.mul_re]

theorem center_matter_norm {N : ℕ} (Y : Abelian.Four) (z : Point N) (u : ℂ) (unit : ‖u‖=1) (i j : Fin N) :
    ‖fourMatter Y (centerRotate u z) i j‖=‖fourMatter Y z i j‖ := by
  have e : fourMatter Y (centerRotate u z) i j=u^4*fourMatter Y z i j := by
    unfold fourMatter centerRotate;ring
  simp [e,unit]

theorem dressed_matter_norm {N : ℕ} (k : ℕ) (p : Region) (η : ℝ) (w : Point N) (i j : Fin N) :
    ‖fourMatter (fug (fullMass p η)) (hol (physicalPoint k η w)) i j‖ =
      ‖fourMatter (fug (lift p)) (hol w) i j‖ := by
  rw [holDress,←mass_dress,shifted_matter (Strip.phase_nz _),norm_mul,norm_pow,
    central_phase_unit,one_pow,one_mul,center_matter_norm _ _ _ (central_phase_unit _) i j,
    shifted_hol,center_matter_norm _ _ _ (by simp [Complex.norm_exp,levelShift_re]) i j]

theorem dressed_pair_score {N : ℕ} {p : Region} {η t : ℝ} {w : Point N} (k : ℕ)
    (S : State p t η w) :
    pairScore (fug (fullMass p η)) (hol (physicalPoint k η w))=fun i j=>coeff p (dif w i j) := by
  let q := Strip.phaseM η
  let r := Strip.phaseM (-(η/2))
  let z := centerRotate r (centerRotate (Complex.exp (levelShift k)) (hol w))
  funext i j
  rw [holDress,←mass_dress,shifted_hol]
  change score (dress q (fug (lift p))) ((q*z (high j))/z (low i))=_
  rw [mul_div_assoc,shifted_score (Strip.phase_nz _) _ _]
  dsimp only [z]
  rw [rotate_ratio _ (Strip.phase_nz _),rotate_ratio _ (Complex.exp_ne_zero _),holRat,score_slope (S.1 i j)]

theorem actual_on_shell_jacobian {N k : ℕ} {p : Region} {η : ℝ} {w : Point N}
    (hk : 0<k) (S : State p (levelTime k hk) η w) :
    ordinaryFour k 1 (fug (fullMass p η)) (hol (physicalPoint k η w))=
      jMatrix (k:ℂ) (fun i j=>coeff p (dif w i j)) := by
  have eq := physical_equations hk S
  rw [ordinaryFour,dressed_pair_score k S]
  have mat : diagonal (fourRows k 1 (fug (fullMass p η)) (hol (physicalPoint k η w)))=
      (1:Matrix (Cartan N) (Cartan N) ℂ) := by
    ext i j;by_cases h : i=j <;> simp [Matrix.diagonal,Matrix.one_apply,h,eq]
  rw [mat,one_mul]

theorem diagonal_word_norm {N : ℕ} (ε c : ℝ) (w : Point N) (i : Fin N)
    (pos : 0≤c-ε*Real.sin (2*apart w i)) :
    ‖word ε c (fun j=>hol w (low j)) i i‖=2*Real.exp (2*rpart w i)*(c-ε*Real.sin (2*apart w i)) := by
  let W := word ε c (fun j=>hol w (low j)) i i
  have re : (W.re:ℂ)=W := Complex.conj_eq_iff_re.mp (wordHerm ε c _ i i)
  have e : W.re=_ := diagWord ε c w i
  change ‖W‖=_
  calc
    _ = ‖(W.re:ℂ)‖ := congrArg norm re.symm
    _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,e,abs_of_nonneg (by positivity)]

theorem physical_diagonal_matter {N : ℕ} (k : ℕ) {p : Region} {η t : ℝ} {w : Point N}
    (S : State p t η w) (i : Fin N) :
    ‖fourMatter (fug (fullMass p η)) (hol (physicalPoint k η w)) i i‖ =
      4*Real.exp (4*rpart w i)*diagClearProduct p (2*apart w i) := by
  let q := 2*apart w i
  have h : Independent.allowed p q := by simpa [q,two_mul] using halfOk S i i
  have sr := sin_range h
  have lo : 0≤a p-(-1)*Real.sin (2*apart w i) := by dsimp [q] at sr;linarith only [sr.1]
  have up : 0≤b p-1*Real.sin (2*apart w i) := by dsimp [q] at sr;linarith only [sr.2]
  rw [dressed_matter_norm,holPaired (Baryonic.reflection S),matterWords,norm_mul,norm_neg,
    diagonal_word_norm _ _ w i lo,diagonal_word_norm _ _ w i up]
  rw [show 4*rpart w i=2*rpart w i+2*rpart w i by ring,Real.exp_add,diagClearProduct]
  ring

theorem diagonal_matter_times_weight {N : ℕ} (k : ℕ) {p : Region} {η t : ℝ} {w : Point N}
    (S : State p t η w) (i : Fin N) :
    ‖fourMatter (fug (fullMass p η)) (hol (physicalPoint k η w)) i i‖*
        selfWeight (fun i j=>coeff p (dif w i j)) i =
      4*Real.exp (4*rpart w i)*wallResidue p (2*apart w i) := by
  rw [physical_diagonal_matter k S i,←self_residue_exact S i]
  ring

#print axioms actual_on_shell_jacobian
#print axioms diagonal_matter_times_weight
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
