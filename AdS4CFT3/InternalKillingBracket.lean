import AdS4CFT3.BivectorLift
import AdS4CFT3.SpinTriality
import AdS4CFT3.AdSKillingCurrent

/-! Identify the *internal* odd-odd bracket for all global Killing
spinors with the infinitesimal Clifford lift of the actual descended
tangent Killing current. This is a classical spinorial statement, not
an assumption of a microscopic duality or a supergroup integration. -/
noncomputable section
namespace AdS4CFT3.InternalKillingBracket
open HopfClifford HopfSpinCover HopfMajorana SphereSpinConnection SphereKillingCurrent
open FockSpinMetric BivectorLift SpinTriality TrialityTable KillingSuperalgebra
open GravitinoClifford AdSSymplectic Orthosymplectic Matrix

theorem current_action (u v w : Spinor) (hu : RealWeyl u) (hv : RealWeyl v) (hw : RealWeyl w) :
    lift (field u v) w=(-2:ℝ) • (h v w • u-h u w • v) := by
  calc _ = (-1/2:ℝ) • (∑ p : Plane,h u (K p v) • K p w) := by
         simp only [lift,LinearMap.sum_apply,LinearMap.smul_apply,current_plane,Finset.smul_sum]
         apply Finset.sum_congr rfl;intro p _
         funext s;change (-↑(h u (K p v))/2)*(K p w s)=((-1/2:ℝ):ℂ)*((h u (K p v):ℂ)*(K p w s))
         push_cast;ring
       _ = _ := by rw [fierz u v w hu hv hw,smul_smul];norm_num

def wedge {ι : Type*} (u v : ι→ℝ) := vecMulVec u v-vecMulVec v u

private theorem omega_swap (i j : Fiber) : Ω j i= -Ω i j := congrFun (congrFun omega_skew i) j

/-- Expansion of the abstract internal block in symplectic row pairs. -/
theorem ri_by_rows {ι : Type*} [Fintype ι] (Q P : Odd ι) :
    ri Q P=∑ i,∑ j,(-Ω i j) • wedge (Q i) (P j) := by
  ext a b
  have bil (U V : Odd ι) : (U.transpose*Ω*V) a b=∑ i,∑ j,Ω i j*(U i a*V j b) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    repeat' (apply Finset.sum_congr rfl;intro _ _)
    ring
  have sw : (∑ i,∑ j,Ω i j*(P i a*Q j b))=∑ i,∑ j,(-Ω i j)*(P j a*Q i b) := by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;rw [omega_swap j i,neg_neg]
  simp only [ri,Matrix.neg_apply,Matrix.add_apply,bil,sw,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,wedge,Matrix.sub_apply,Matrix.vecMulVec_apply,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  repeat' (apply Finset.sum_congr rfl;intro _ _)
  ring

variable {k : ℕ} {q : ℤ}
abbrev Label (k : ℕ) (q : ℤ) := Fin (N k q)
def rowSpin (Q : Odd (Label k q)) (i : Fiber) : RealSpin k q := (coords k q).symm (Q i)
def wedgeSpin (u v w : RealSpin k q) : RealSpin k q := h v.val w.val • u-h u.val w.val • v

theorem coord_wedge (u v w : RealSpin k q) :
    coords k q (wedgeSpin u v w)=wedge (coords k q u) (coords k q v) *ᵥ coords k q w := by
  rw [wedgeSpin,map_sub,map_smul,map_smul,wedge,Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec]
  have m (x y : RealSpin k q) : coords k q x ⬝ᵥ coords k q y=h x.val y.val := metric_coords k q x y
  rw [m,m];funext i;simp [Pi.smul_apply,smul_eq_mul,mul_comm]

def action (Q P : Odd (Label k q)) (w : RealSpin k q) : RealSpin k q :=
  ∑ i,∑ j,(-Ω i j) • wedgeSpin (rowSpin Q i) (rowSpin P j) w

theorem coordinates_action (Q P : Odd (Label k q)) (w : RealSpin k q) :
    coords k q (action Q P w)=ri Q P *ᵥ coords k q w := by
  rw [ri_by_rows]
  simp only [action,map_sum,map_smul,Matrix.sum_mulVec,Matrix.smul_mulVec,coord_wedge,
    rowSpin,LinearEquiv.apply_symm_apply]

/-- On the unit internal sphere the geometric current carries the
coefficient one half. The radii R=2L and Clifford/gravitino conventions
are fixed in the separate metric and global Killing-spinor modules. -/
def physical (Q P : Odd (Label k q)) : Vec→ₗ[ℝ]Vec :=
  ∑ i,∑ j,(Ω i j/2) • field (rowSpin Q i).val (rowSpin P j).val

theorem actual_action (Q P : Odd (Label k q)) (w : RealSpin k q) :
    lift (physical Q P) w.val=(action Q P w).val := by
  change liftMap (physical Q P) w.val=_
  simp only [physical,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    action,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  change _ • lift (field _ _) w.val=_
  rw [current_action _ _ _ (fixed_realWeyl _) (fixed_realWeyl _) (fixed_realWeyl _),smul_smul]
  change (Ω i j/2*(-2):ℝ) • _= (-Ω i j) • _
  rw [show Ω i j/2*(-2) = -Ω i j by ring];rfl

/-- Equality on the entire physical space, in the same true spin
orthonormal coordinates used to construct the candidate superbracket. -/
theorem internal_Dirac_bracket (Q P : Odd (Label k q)) (w : RealSpin k q) :
    lift (physical Q P) w.val=((coords k q).symm (ri Q P *ᵥ coords k q w)).val := by
  rw [actual_action,←coordinates_action,LinearEquiv.symm_apply_apply]

private theorem dot_sum {ι : Type*} (s : Finset ι) (f : ι→Vec) (x : Vec) :
    dot (∑ i∈s,f i) x=∑ i∈s,dot (f i) x := by
  simp only [dot,Finset.sum_apply,Finset.sum_mul];rw [Finset.sum_comm]

private theorem dot_smul (c : ℝ) (z x : Vec) : dot (c • z) x=c*dot z x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

private theorem dot_sym (x y : Vec) : dot x y=dot y x := by simp [dot,mul_comm]

theorem physical_metric (Q P : Odd (Label k q)) (n x : Vec) (ht : dot n x=0) :
    dot (physical Q P n) x=∑ i,∑ j,(Ω i j/2)*
      h (rowSpin Q i).val (intrinsic n x (rowSpin P j).val) := by
  simp only [physical,LinearMap.sum_apply,LinearMap.smul_apply,dot_sum,dot_smul]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  rw [show (field _ _) n=raw _ _ n by rfl,geometric_current _ _ _ _ ht]

theorem is_Killing (Q P : Odd (Label k q)) (n x : Vec) :
    dot (physical Q P n) x+dot n (physical Q P x)=0 := by
  rw [dot_sym n]
  simp only [physical,LinearMap.sum_apply,LinearMap.smul_apply,dot_sum,dot_smul,
    ←Finset.sum_add_distrib,←mul_add]
  apply Finset.sum_eq_zero;intro i _
  apply Finset.sum_eq_zero;intro j _
  rw [dot_sym ((field _ _) x) n,show dot ((field _ _) n) x+dot n ((field _ _) x)=0 from field_is_Killing _ _ _ _,mul_zero]

theorem tangent (Q P : Odd (Label k q)) (n : Vec) : dot n (physical Q P n)=0 := by
  have hh:=is_Killing Q P n n;rw [dot_sym (physical Q P n) n] at hh;linarith

private def rotation (g : Circle) : Vec→ₗ[ℝ]Vec where
  toFun := rotate g
  map_add' x y := by funext ⟨j,b⟩;cases b <;> simp [rotate,Pi.add_apply] <;> ring
  map_smul' t x := by funext ⟨j,b⟩;cases b <;> simp [rotate,Pi.smul_apply] <;> ring

theorem descends (Q P : Odd (Label k q)) (g : ABJM.residual k) (n : Vec) :
    physical Q P (rotate g.val n)=rotate g.val (physical Q P n) := by
  change _=rotation g.val _
  simp only [physical,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  congr 1;exact SphereKillingCurrent.descends k q (rowSpin Q i) (rowSpin P j) g n

theorem geometric_lift (Q P : Odd (Label k q)) (x : Vec) :
    lift (physical Q P)*slash x-slash x*lift (physical Q P)=slash (physical Q P x) :=
  BivectorLift.covers _ (is_Killing Q P) x

end AdS4CFT3.InternalKillingBracket
#print axioms AdS4CFT3.InternalKillingBracket.internal_Dirac_bracket
