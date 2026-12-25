import AdS4CFT3.TwistedFlavorHandleDiskChannels
import AdS4CFT3.TwistedFlavorGaugeClearance
/-!
# The original Weyl denominator at four independent fugacities

Center and baryonic dressing leave the two same-node holonomy ratios
unchanged. Pairedness on the Bethe sheet makes the two Weyl factors
conjugates, not just comparable. In particular the complete vector
logarithm has a long-range radial term with coefficient two and a single
short channel with multiplicity two.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Finset Filter Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe
open scoped ComplexConjugate

theorem same_node_dressing {N : ℕ} (k : ℕ) (η : ℝ) (w : Point N) (g : Fin N→Cartan N) (c : ℂ)
    (hc : ∀ i,twist η (g i)=c) (i j : Fin N) :
    hol (physicalPoint k η w) (g j)/hol (physicalPoint k η w) (g i)=hol w (g j)/hol w (g i) := by
  unfold hol;rw [←Complex.exp_sub,←Complex.exp_sub]
  congr 1;unfold physicalPoint;rw [hc,hc];ring

theorem probe_low_ratio {N : ℕ} (w : Point N) (i j : Fin N) :
    hol w (low j)/hol w (low i) =
      (Real.exp (rpart w j-rpart w i):ℂ)*phase (apart w j-apart w i) := by
  unfold hol;rw [←Complex.exp_sub,unit_cis,Complex.ofReal_exp,←Complex.exp_add]
  congr 1;apply Complex.ext <;> simp [rpart,apart,Complex.mul_re,Complex.mul_im] <;> ring

theorem genuine_vector_norm {N : ℕ} {p : Region} {w : Point N} {η t : ℝ} (k : ℕ)
    (S : State p t η w) {i j : Fin N} (h : i≠j) :
    ‖vectorAt (hol (physicalPoint k η w)) i j‖ =
      ‖node (apart w j-apart w i) (rpart w j-rpart w i)‖^2 := by
  have L := same_node_dressing k η w low _ (fun _=>rfl) i j
  have H := same_node_dressing k η w high _ (fun _=>rfl) i j
  have pairedH (x:Fin N) : hol w (high x)=conj (hol w (low x)) :=
    congrFun (Independent.holPaired (Baryonic.reflection S)) (high x)
  rw [vectorAt,if_neg h,L,H,pairedH,pairedH,←map_div₀]
  have eq : (1:ℂ)-conj (hol w (low j)/hol w (low i))=conj (1-hol w (low j)/hol w (low i)) := by simp
  rw [eq,norm_mul,Complex.norm_conj,probe_low_ratio,pow_two];rfl

theorem short_vector_nz {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (hk : 0<k) (S : State p (levelTime k hk) η w) {i j:Fin N} (ij:i≠j) :
    node (apart w j-apart w i) (-|rpart w j-rpart w i|)≠0 := by
  apply node_nonzero_radial
  exact neg_ne_zero.mpr (abs_ne_zero.mpr (sub_ne_zero.mpr ((strict_order hk S).injective.ne ij.symm)))

theorem genuine_vector_short {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (hk : 0<k) (S : State p (levelTime k hk) η w) {i j:Fin N} (ij:i≠j) :
    Real.log ‖vectorAt (hol (physicalPoint k η w)) i j‖ =
      2*max (rpart w j-rpart w i) 0+
      2*Real.log ‖node (apart w j-apart w i) (-|rpart w j-rpart w i|)‖ := by
  rw [genuine_vector_norm k S ij,Real.log_pow,node_log_short (short_vector_nz hk S ij)]
  push_cast;ring

theorem dressed_hol_radii {N : ℕ} {p : Region} {w : Point N} {η t : ℝ} (k : ℕ)
    (S : State p t η w) (i : Fin N) :
    ‖hol (physicalPoint k η w) (low i)‖=Real.exp (rpart w i) ∧
    ‖hol (physicalPoint k η w) (high i)‖=Real.exp (rpart w i) := by
  unfold hol physicalPoint
  rw [Complex.norm_exp,Complex.norm_exp,highEq S i]
  simp [levelShift_re,rpart,twist,low,high,Strip.imShift,period,bar,Complex.mul_re]

theorem genuine_cartan_log {N : ℕ} {p : Region} {w : Point N} {η t : ℝ} (k : ℕ)
    (S : State p t η w) :
    Real.log ‖cartanAt (hol (physicalPoint k η w))‖=2*(N:ℝ)*(∑ i,rpart w i) := by
  let z:=hol (physicalPoint k η w)
  have lower (i:Fin N) := (dressed_hol_radii k S i).1
  have upper (i:Fin N) := (dressed_hol_radii k S i).2
  change Real.log ‖cartanAt z‖=_
  simp only [z,cartanAt,norm_prod,norm_pow,norm_mul,lower,upper]
  rw [Real.log_prod (fun i _=>pow_ne_zero _ (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)))]
  simp only [Real.log_pow,Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp]
  rw [←mul_sum,sum_add_distrib];ring

theorem genuine_denominator_log {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (hk : 0<k) (S : State p (levelTime k hk) η w) :
    let z := hol (physicalPoint k η w)
    Real.log ‖denominator z‖=2*(N:ℝ)*(∑ i,rpart w i)+
      ∑ i,∑ j∈univ.erase i,Real.log ‖vectorAt z i j‖ := by
  let z := hol (physicalPoint k η w)
  have nz := (selected_factors_nonzero hk S).1
  change cartanAt z*(∏ i,∏ j,vectorAt z i j)≠0 at nz
  have A := left_ne_zero_of_mul nz
  have B := right_ne_zero_of_mul nz
  have row (i:Fin N) := prod_ne_zero_iff.mp B i (mem_univ _)
  have entry (i j:Fin N) := prod_ne_zero_iff.mp (row i) j (mem_univ _)
  have e (i:Fin N) : Real.log ‖∏ j,vectorAt z i j‖=∑ j∈univ.erase i,Real.log ‖vectorAt z i j‖ := by
    rw [norm_prod,Real.log_prod (fun j _=>norm_ne_zero_iff.mpr (entry i j)),←sum_erase_add _ _ (mem_univ i)]
    simp [vectorAt]
  dsimp only
  change Real.log ‖cartanAt z*(∏ i,∏ j,vectorAt z i j)‖=_
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr A) (norm_ne_zero_iff.mpr B),
    genuine_cartan_log k S,norm_prod,Real.log_prod (fun i _=>norm_ne_zero_iff.mpr (row i))]
  exact congrArg _ (sum_congr rfl (fun i _=>e i))

#print axioms genuine_vector_short
#print axioms genuine_denominator_log
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
