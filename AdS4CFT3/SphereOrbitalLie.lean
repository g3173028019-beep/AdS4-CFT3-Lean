import AdS4CFT3.SpinCommutator
/-! Actual orbital even–even commutators internally and their spin lift.
Vector-field pullback derivation has the opposite sign from the active
linear-isometry representation, explicitly checked by Fréchet derivatives. -/
noncomputable section
namespace AdS4CFT3.SphereOrbitalLie
open HopfClifford SphereSpinConnection SphereSpinLiftPlane SphereKillingCurrent BivectorLift
open LensUnitary SpinCommutator InternalKillingBracket KillingSuperalgebra Orthosymplectic Matrix

theorem active_vector_bracket (A B : Map) (x : Vec) :
    fderiv ℝ (fun v=>A v) x (B x)-fderiv ℝ (fun v=>B v) x (A x)=br A B x := by
  have hd (T : Map) : fderiv ℝ (fun v=>T v) x=T.toContinuousLinearMap := T.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [hd,hd];rfl

theorem rotating_plane (A : Map) (hA : Skew A) (u v : Vec) :
    br A (mix u v)=mix (A u) v+mix u (A v) := by
  apply LinearMap.ext;intro x
  change A (dot u x • v-dot v x • u)-(dot u (A x) • v-dot v (A x) • u)=
    (dot (A u) x • v-dot v x • A u)+(dot u x • A v-dot (A v) x • u)
  have h (z : Vec) : dot z (A x)= -dot (A z) x := by linarith only [hA z x]
  rw [map_sub,map_smul,map_smul,h u,h v,neg_smul,neg_smul];abel

theorem spin_plane (A : Map) (hA : Skew A) (u v : Vec) :
    br (lift A) (lift (mix u v))=lift (br A (mix u v)) := by
  rw [rotating_plane A hA];change left ℂ (lift A) (lift (mix u v))=liftMap (mix (A u) v+mix u (A v))
  rw [map_add,signed_plane,map_smul]
  change (-1/4:ℂ) • br (lift A) (br (slash u) (slash v))=lift (mix (A u) v)+lift (mix u (A v))
  have hu (x : Vec) : br (lift A) (slash x)=slash (A x) := covers A hA x
  rw [deriv_rule,hu,hu,signed_plane,signed_plane,smul_add];rfl

private theorem plane_as_mix (p : TrialityTable.Plane) : BivectorLift.generator p=mix (unit (TrialityTable.a p)) (unit (TrialityTable.b p)) := by
  apply LinearMap.ext;intro x
  change _=dot (unit _) x • unit _-dot (unit _) x • unit _
  rw [dot_rev (unit _) x,dot_rev (unit _) x,dot_unit,dot_unit];rfl

theorem lift_bracket (A B : Map) (hA : Skew A) (hB : Skew B) : lift (br A B)=br (lift A) (lift B) := by
  change liftMap (left ℝ A B)=left ℝ (lift A) (liftMap B)
  have hh p : liftMap (left ℝ A (BivectorLift.generator p))=left ℝ (lift A) (liftMap (BivectorLift.generator p)) := by
    rw [plane_as_mix];exact (spin_plane A hA _ _).symm
  rw [←decompose B hB];simp only [map_sum,map_smul,hh]

variable {k : ℕ} {q : ℤ}
theorem geometric_even_even (Q P T U : Odd (Label k q)) (w : RealSpin k q) :
    lift (br (physical Q P) (physical T U)) w.val=
    ((coords k q).symm ((br (ri Q P) (ri T U)) *ᵥ coords k q w)).val := by
  rw [lift_bracket _ _ (is_Killing Q P) (is_Killing T U)]
  change lift (physical Q P) (lift (physical T U) w.val)-lift (physical T U) (lift (physical Q P) w.val)=_
  rw [internal_Dirac_bracket T U w,internal_Dirac_bracket Q P w,internal_Dirac_bracket,internal_Dirac_bracket]
  simp only [LinearEquiv.apply_symm_apply,br,Matrix.sub_mulVec,Matrix.mulVec_mulVec,map_sub,Submodule.coe_sub]

end AdS4CFT3.SphereOrbitalLie
#print axioms AdS4CFT3.SphereOrbitalLie.geometric_even_even
