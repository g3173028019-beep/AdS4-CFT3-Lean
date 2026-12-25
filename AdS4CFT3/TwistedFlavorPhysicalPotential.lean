import AdS4CFT3.TwistedFlavorMinimax
import AdS4CFT3.TwistedVacuumPhysical
/-! # Original physical imaginary Bethe potential on unequal-flavor vacua
All four principal dilogarithms, both Chern–Simons squares, and both
integer row-label branches appear before evaluation. The exact minimax
value is half that original expression. No continuum replacement or
large-N saddle hypothesis enters the identity. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Set Chamber Chamber.Homotopy Independent Baryonic RadialBethe
def raw {N:ℕ}(D:Charges)(k:ℕ)(u v:Fin N→ℂ):ℝ:=
  (k:ℝ)*(∑i,((v i^2-u i^2)/2).im)+(∑i,∑j,bare D ((v j).re-(u i).re) ((u i).im-(v j).im))+
  2*Real.pi*(∑i,(((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im))
def physical {N:ℕ}(D:Charges)(k:ℕ)(z:Point N):ℝ:=raw D k (fun i=>gaugeU z (low i)) (fun i=>gaugeU z (high i))
theorem levelShift_re (k:ℕ):(levelShift k).re=0:=by unfold levelShift Homotopy.center;rw [Complex.div_re];simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
theorem physical_radius {N k:ℕ}(η:ℝ)(w:Point N)(i:Fin N):rpart (physicalPoint k η w) i=rpart w i:=by
  change (w (low i)+levelShift k-Strip.imShift (η/2)).re=(w (low i)).re
  simp [Strip.imShift,Complex.mul_re,levelShift_re]
theorem strict_order {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:Baryonic.State p (levelTime k hk) η w):StrictAnti (rpart w):=by
  have R:=Baryonic.strict_radial_order (physical_window k S) (logPhysical hk S)
  intro i j ij;simpa only [physical_radius] using R ij
theorem ordered_dist {N:ℕ}{r:Fin N→ℝ}(R:Antitone r)(i j:Fin N):orderedGap r i j=|r i-r j|:=by
  unfold orderedGap;split_ifs with ij
  · rw [abs_of_nonneg (sub_nonneg.mpr (R ij.le))]
  · rw [abs_of_nonpos (sub_nonpos.mpr (R (le_of_not_gt ij)))];ring
theorem true_bethe_potential {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:Baryonic.State p (levelTime k hk) η w):
    physical (chemical p η) k (physicalPoint k η w)=2*energy p k η (rpart w) (apart w):=by
  let r:=rpart w;let a:=apart w;let z:=physicalPoint k η w;let u:=fun i=>gaugeU z (low i);let v:=fun i=>gaugeU z (high i)
  let c:=Real.pi+(levelShift k).im
  have uu(i:Fin N):(u i).re=c+(a i-η/2) ∧ (u i).im= -r i:=by
    dsimp [u,z,physicalPoint,gaugeU,a,apart,r,rpart,c,twist,low];simp [Strip.imShift,Complex.mul_re,Complex.mul_im,levelShift_re];ring
  have vv(i:Fin N):(v i).re=c-(a i-η/2) ∧ (v i).im= -r i:=by
    change (-I*(w (high i)+levelShift k- -Strip.imShift (η/2))).re=_ ∧ (-I*(w (high i)+levelShift k- -Strip.imShift (η/2))).im=_
    rw [Baryonic.highEq S i];dsimp [c,a,r,apart,rpart];simp [Strip.imShift,bar,period,Complex.mul_re,Complex.mul_im,levelShift_re];ring
  have cs(i:Fin N):((v i^2-u i^2)/2).im=2*(r i*(a i-η/2)):=by
    simp only [Complex.div_ofNat_im,Complex.sub_im,pow_two,Complex.mul_im,(uu i).1,(uu i).2,(vv i).1,(vv i).2];ring
  have branch(i:Fin N):((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im= -(((N:ℝ)-1-i)*r i-(i:ℝ)*r i):=by rw [(uu i).2,(vv i).2];ring
  have R:Antitone r:=(strict_order hk S).antitone
  have B(i j:Fin N):bare (chemical p η) ((v j).re-(u i).re) ((u i).im-(v j).im)=pair p r a i j+2*Real.pi*max (r j-r i) 0:=by
    rw [(vv j).1,(uu i).1,(vv j).2,(uu i).2,show c-(a j-η/2)-(c+(a i-η/2))=η-(a i+a j) by ring,neg_sub_neg]
    rw [bare_branch (Baryonic.halfOk S i j),abs_sub_comm];unfold pair;rw [ordered_dist R]
  change (k:ℝ)*(∑i,((v i^2-u i^2)/2).im)+(∑i,∑j,bare (chemical p η) ((v j).re-(u i).re) ((u i).im-(v j).im))+2*Real.pi*(∑i,(((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im))=2*((k:ℝ)*(∑i,r i*(a i-η/2))+(∑i,∑j,pair p r a i j)/2)
  simp_rw [cs,branch,B,sum_neg_distrib,sum_add_distrib,←mul_sum]
  rw [sorted_positive_differences r R];ring
theorem genuine_minimax (N k:ℕ)(hk:0<k)(p:Region){η:ℝ}(h:Independent.allowed p η):
    ∃w:Point N,Baryonic.fullActive k p η (physicalPoint k η w) ∧
      (∀b:Fin N→ℝ,phaseBox p b→2*energy p k η (rpart w) b≤physical (chemical p η) k (physicalPoint k η w)) ∧
      (∀x:Fin N→ℝ,physical (chemical p η) k (physicalPoint k η w)≤2*energy p k η x (apart w)):=by
  obtain ⟨z,A,_⟩:=fullPositiveCanonical N k hk p h
  have t:0<(levelTime k hk:ℝ):=inv_pos.mpr (by exact_mod_cast hk)
  obtain ⟨w,S,_⟩:=threeFlavorState N p t h
  have l:=logPhysical hk S
  have eq:z=physicalPoint k η w:=fullInj p (by exact_mod_cast hk.ne':(k:ℝ)≠0) η A.1 (physical_window k S) (funext fun u=>(A.2.1 u).trans (l u).symm)
  refine ⟨w,eq ▸ A,?_,?_⟩
  · intro b B;rw [true_bethe_potential hk S];exact mul_le_mul_of_nonneg_left (saddle_max hk S B) (by norm_num)
  · intro x;rw [true_bethe_potential hk S];exact mul_le_mul_of_nonneg_left (saddle_min hk S x) (by norm_num)
#print axioms true_bethe_potential
#print axioms genuine_minimax
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

