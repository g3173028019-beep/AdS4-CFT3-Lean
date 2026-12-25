import AdS4CFT3.TwistedABJMPhysicalSplitDisk
/-! # Actual complex Ramond pair response folds to the radial disk
For the same four independent chemical potentials, the original
additive holonomy is q−η+i t. Its two opposite chiralities use
opposite radial signs. The exact reflection of the chord log
adds a radial linear term that cancels *within each doublet*.
No diagonal approximation or uniform spacing is used. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Complex
open AdS4CFT3.Twisted.RadialBethe
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open AdS4CFT3.Twisted

theorem complex_chord_factor (θ t:ℝ):
    1-Complex.exp (Complex.I*((θ:ℂ)+Complex.I*(t:ℂ)))=node θ (-t):=by
  have E:Complex.I*((θ:ℂ)+Complex.I*(t:ℂ))=((-t:ℝ):ℂ)+(θ:ℂ)*Complex.I:=by
    push_cast
    linear_combination (t:ℂ)*Complex.I_sq
  rw [E,Complex.exp_add,←Complex.ofReal_exp]
  unfold node phase
  rw [Complex.ofReal_cos,Complex.ofReal_sin,Complex.exp_mul_I]

theorem node_angle_reverse_norm (θ t:ℝ):‖node (2*π-θ) t‖=‖node θ t‖:=by
  have E:node (2*π-θ) t=starRingEnd ℂ (node θ t):=by
    unfold node phase
    rw [map_sub,map_one,map_mul,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
      Complex.conj_ofReal,Complex.conj_I,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
    push_cast;ring
  rw [E,Complex.norm_conj]

theorem doublet_log_fold {θ φ t:ℝ}(nθ:node θ (-|t|)≠0)(nφ:node φ (-|t|)≠0):
    Real.log ‖node θ t‖-Real.log ‖node φ t‖=diskLog θ |t|-diskLog φ |t|:=by
  unfold diskLog
  rcases le_total t 0 with h|h
  · rw [abs_of_nonpos h,neg_neg]
  · rw [abs_of_nonneg h] at nθ nφ ⊢
    rw [modulus_flip θ t,modulus_flip φ t,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr nθ),
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr nφ),Real.log_exp]
    ring

def physicalChemical (α β η:ℝ):Fin 4→ℝ:=
    ![π/2+η-α,π/2+η+α,π/2-η-β,π/2-η+β]
def physicalPairHolonomy (η q t:ℝ):ℂ:=((q-η:ℝ):ℂ)+Complex.I*(t:ℂ)
theorem actual_pair_chord_nodes (α β η q t:ℝ):
    let A:=physicalChemical α β η
    let V:=physicalPairHolonomy η q t
    1-Complex.exp (Complex.I*((chirality 0:ℂ)*V+(A 0:ℂ)))=node (2*π-lowRight α q) (-t) ∧
    1-Complex.exp (Complex.I*((chirality 1:ℂ)*V+(A 1:ℂ)))=node (2*π-lowLeft α q) (-t) ∧
    1-Complex.exp (Complex.I*((chirality 2:ℂ)*V+(A 2:ℂ)))=node (highLeft β q) t ∧
    1-Complex.exp (Complex.I*((chirality 3:ℂ)*V+(A 3:ℂ)))=node (highRight β q) t:=by
  dsimp
  have a:((chirality 0:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 0:ℂ))=
    ((2*π-lowRight α q:ℝ):ℂ)+Complex.I*(t:ℂ):=by
      norm_num [chirality,physicalPairHolonomy,physicalChemical,lowRight];push_cast;ring
  have b:((chirality 1:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 1:ℂ))=
    ((2*π-lowLeft α q:ℝ):ℂ)+Complex.I*(t:ℂ):=by
      norm_num [chirality,physicalPairHolonomy,physicalChemical,lowLeft];push_cast;ring
  have c:((chirality 2:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 2:ℂ))=
    ((highLeft β q:ℝ):ℂ)+Complex.I*((-t:ℝ):ℂ):=by
      norm_num [chirality,physicalPairHolonomy,physicalChemical,highLeft];push_cast;ring
  have d:((chirality 3:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 3:ℂ))=
    ((highRight β q:ℝ):ℂ)+Complex.I*((-t:ℝ):ℂ):=by
      norm_num [chirality,physicalPairHolonomy,physicalChemical,highRight];push_cast;ring
  rw [a,b,c,d,complex_chord_factor,complex_chord_factor,complex_chord_factor,complex_chord_factor,neg_neg]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem original_split_response_folds_to_disk (α β η q t:ℝ)
    (R:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η q t+
      (physicalChemical α β η a:ℂ)))≠0)
    (A:node (lowLeft α q) (-|t|)≠0)(B:node (lowRight α q) (-|t|)≠0)
    (C:node (highLeft β q) (-|t|)≠0)(D:node (highRight β q) (-|t|)≠0):
    let W:=physicalWeight (fun a=>(physicalChemical α β η a:ℂ)) (physicalPairHolonomy η q t)
    Real.log ‖fluxResponse W firstSplit‖= -(firstKernel α q |t|) ∧
    Real.log ‖fluxResponse W secondSplit‖= -(secondKernel β q |t|):=by
  have ⟨X,Y⟩:=pair_split_response_exact (physicalChemical α β η) (physicalPairHolonomy η q t) R
  have ⟨a,b,c,d⟩:=actual_pair_chord_nodes α β η q t
  unfold physicalChordLog complexChordLog at X Y
  rw [a,b,node_angle_reverse_norm,node_angle_reverse_norm,
    doublet_log_fold (t:=-t) (by simpa using B) (by simpa using A),abs_neg] at X
  rw [c,d,doublet_log_fold C D] at Y
  dsimp
  unfold firstKernel secondKernel
  exact ⟨by linarith,by linarith⟩

#print axioms original_split_response_folds_to_disk
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

