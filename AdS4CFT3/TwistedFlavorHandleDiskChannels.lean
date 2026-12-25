import AdS4CFT3.TwistedFlavorSelectedHandleWallLaw
/-!
# Four actual matter factors as disk-channel logarithms

A polynomial identity in the *original* gauge holonomies replaces each
of the four independent chirals by its own unit-disk factor. No branch
of log of a product is chosen. Passing to the modulus and reflecting the
radius, all four use the same short radial argument. This keeps α and β
independent and does not impose equality of the four physical charges.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Real Finset Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe

def chiralDisk {T : Type*} [Mul T] (p : Region) (q : ℝ) (f : ℝ→T) : T :=
  f (aMinus p q)*f (aPlus p q)*f (cPlus p q)*f (cMinus p q)

def chiralLog (p : Region) (q s : ℝ) : ℝ :=
  Real.log ‖node (aMinus p q) s‖+Real.log ‖node (aPlus p q) s‖+
    Real.log ‖node (cPlus p q) s‖+Real.log ‖node (cMinus p q) s‖

theorem phaseM_inverse (x:ℝ) : Strip.phaseM (-x)=(Strip.phaseM x)⁻¹ := by
  rw [Strip.phaseM,Strip.phaseM,←Complex.exp_neg]
  congr 1;unfold Strip.imShift;push_cast;ring

theorem bare_fugacity_entries (p : Region) :
    let Y := fug (Independent.lift p)
    Y 0=I*Strip.phaseM p.α ∧ Y 1=I*(Strip.phaseM p.α)⁻¹ ∧
    Y 2=I*Strip.phaseM p.β ∧ Y 3=I*(Strip.phaseM p.β)⁻¹ := by
  simp [Independent.lift,Flavor.raw,fug,fourth,Strip.phaseM,Complex.exp_neg]

theorem normalized_four_matter (p : Region) (t q : ℝ) (x y : ℂ) (hx : x≠0)
    (ratio : y/x=Complex.exp (sa t q)) :
    let Y := fug (Independent.lift p)
    (y-Y 0*x)*(y-Y 1*x)*(x-Y 2*y)*(x-Y 3*y) =
      -x^4*chiralDisk p q (fun θ=>node θ t) := by
  obtain ⟨A,B,C,D⟩ := bare_fugacity_entries p
  dsimp only
  have u := Strip.phase_nz p.α
  have v := Strip.phase_nz p.β
  have cm : cMinus p q=Real.pi/2-q+(-p.β) := by unfold cMinus;ring
  have am : aMinus p q=3*Real.pi/2-q+(-p.α) := by unfold aMinus;ring
  have ey := (div_eq_iff hx).mp ratio
  rw [A,B,C,D,ey,chiralDisk,cPlus,cm,am,aPlus,node_split,node_split,node_split,node_split,
    phase_half,phase_three,phaseM_inverse,phaseM_inverse]
  field_simp
  ring_nf
  have h3 : I^3= -I := by rw [pow_succ,Complex.I_sq];ring
  have h4 : I^4=1 := by rw [pow_succ,h3,neg_mul,←sq,Complex.I_sq,neg_neg]
  simp only [Complex.I_sq,h3,h4] <;> ring

theorem physical_matter_disk_norm {N : ℕ} (k : ℕ) {p : Region} {w : Point N} {η t : ℝ}
    (S : State p t η w) (i j : Fin N) :
    let r := rpart w j-rpart w i
    let q := apart w i+apart w j
    ‖physicalMatter k p η w i j‖ =
      Real.exp (4*rpart w i)*chiralDisk p q (fun θ=>‖node θ r‖) := by
  dsimp only
  change ‖fourMatter _ _ i j‖=_
  rw [dressed_matter_norm]
  have ratio := (holRat w i j).trans (congrArg Complex.exp (pairedDif S i j))
  have P := normalized_four_matter p _ _ (hol w (low i)) (hol w (high j)) (Complex.exp_ne_zero _) ratio
  change fourMatter _ (hol w) i j=_ at P
  rw [P,norm_mul,norm_neg,norm_pow]
  have e : ‖hol w (low i)‖^4=Real.exp (4*rpart w i) := by
    rw [show ‖hol w (low i)‖=Real.exp (rpart w i) from Complex.norm_exp _]
    simpa using (Real.exp_natCast_mul 4 (rpart w i)).symm
  rw [e]
  simp [chiralDisk]

theorem channel_log_sum {p : Region} {q : ℝ} (h : Independent.allowed p q) (t : ℝ) :
    Real.log (chiralDisk p q (fun θ=>‖node θ t‖))=chiralLog p q t := by
  obtain ⟨a,b,c,d⟩ := phase_window h
  have nz {θ : ℝ} (g : θ∈Set.Ioo 0 (2*Real.pi)) : ‖node θ t‖≠0 :=
    norm_ne_zero_iff.mpr (Complex.mem_slitPlane_iff_arg.mp (nSlit_public g _)).2
  simp [chiralDisk,chiralLog,Real.log_mul,nz a,nz b,nz c,nz d]

theorem physical_matter_log {N : ℕ} (k : ℕ) {p : Region} {w : Point N} {η t : ℝ}
    (S : State p t η w) (i j : Fin N) :
    Real.log ‖physicalMatter k p η w i j‖ =
      4*rpart w i+chiralLog p (apart w i+apart w j) (rpart w j-rpart w i) := by
  let q := apart w i+apart w j
  let s := rpart w j-rpart w i
  obtain ⟨a,b,c,d⟩ := phase_window (halfOk S i j)
  have pos {θ : ℝ} (g : θ∈Set.Ioo 0 (2*Real.pi)) : 0<‖node θ s‖ :=
    norm_pos_iff.mpr (Complex.mem_slitPlane_iff_arg.mp (nSlit_public g _)).2
  have P : 0<chiralDisk p q (fun θ=>‖node θ s‖) := mul_pos (mul_pos (mul_pos (pos c) (pos d)) (pos a)) (pos b)
  rw [physical_matter_disk_norm k S,Real.log_mul (Real.exp_ne_zero _) P.ne',Real.log_exp,channel_log_sum (halfOk S i j)]

theorem node_log_short {θ t : ℝ} (h : node θ (-|t|)≠0) :
    Real.log ‖node θ t‖ = max t 0+Real.log ‖node θ (-|t|)‖ := by
  rcases le_total t 0 with neg|pos
  · rw [max_eq_right neg,abs_of_nonpos neg,neg_neg,zero_add]
  · rw [max_eq_left pos,abs_of_nonneg pos] at *
    rw [modulus_flip θ t,Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr h),Real.log_exp]

theorem physical_matter_short {N : ℕ} (k : ℕ) {p : Region} {w : Point N} {η t : ℝ}
    (S : State p t η w) (i j : Fin N) :
    Real.log ‖physicalMatter k p η w i j‖ =
      4*rpart w i+4*max (rpart w j-rpart w i) 0+
        chiralLog p (apart w i+apart w j) (-|rpart w j-rpart w i|) := by
  have h := halfOk S i j
  obtain ⟨a,b,c,d⟩ := phase_window h
  have eq {θ : ℝ} (e : θ∈Set.Ioo 0 (2*Real.pi)) :=
    node_log_short (t:=rpart w j-rpart w i) (Complex.mem_slitPlane_iff_arg.mp (nSlit_public e _)).2
  rw [physical_matter_log k S,chiralLog,eq a,eq b,eq c,eq d]
  unfold chiralLog;ring

#print axioms physical_matter_disk_norm
#print axioms physical_matter_short
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
