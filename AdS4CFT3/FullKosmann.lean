import AdS4CFT3.AdSKosmann
import AdS4CFT3.LensKosmann

/-! Match the actual two-factor spinorial Lie derivative with the
even–odd bracket on arbitrary, non-factorized global Killing solutions.
The row-coordinate transpose gives the sign in DQ−QA. -/
noncomputable section
namespace AdS4CFT3.FullKosmann
open Geometry AdSKillingCurrent InternalKillingBracket KillingSuperalgebra Orthosymplectic
open SphereSpinConnection Matrix

variable {k : ℕ} {q : ℤ}
def internalAct (R : ℝ) (hR : R≠0) (m : Vec) (Q P : Odd (Label k q)) (w : RealSpin k q) : RealSpin k q :=
  ⟨LensKosmann.active R m (physical Q P) w.val 0,by
    rw [LensKosmann.internal_even_odd R hR];exact ((coords k q).symm _).property⟩

theorem coords_internal (R : ℝ) (hR : R≠0) (m : Vec) (Q P : Odd (Label k q)) (w : RealSpin k q) :
    coords k q (internalAct R hR m Q P w)=ri Q P *ᵥ coords k q w := by
  have he : internalAct R hR m Q P w=(coords k q).symm (ri Q P *ᵥ coords k q w) :=
    Subtype.ext (LensKosmann.internal_even_odd R hR m Q P w)
  rw [he,LinearEquiv.apply_symm_apply]

def active (L R : ℝ) (hR : R≠0) (n : Ambient) (m : Vec) (Q P T : Odd (Label k q)) : Odd (Label k q) :=
  fun i a=>AdSKosmann.active L n (ad Q P) (column T a) 0 i+
    coords k q (internalAct R hR m Q P (rowSpin T i)) a

theorem coordinates (L R : ℝ) (hL : L≠0) (hR : R≠0) (n : Ambient) (m : Vec) (Q P T : Odd (Label k q)) :
    active L R hR n m Q P T=ad Q P*T-T*ri Q P := by
  ext i a
  simp only [active,AdSKosmann.external_even_odd L hL,coords_internal,rowSpin,LinearEquiv.apply_symm_apply,
    Matrix.sub_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,column]
  have hr (b : Label k q) : ri Q P a b= -ri Q P b a := congrFun (congrFun (ri_skew Q P) b) a
  simp only [hr,mul_comm (ri Q P _ _) (T i _),neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

/-- On genuine global Killing PDE solutions, the supermatrix even–odd
bracket *is* the independently constructed active geometric action. -/
theorem bulk_even_odd (L : ℝ) (hL : 0<L) (n : Ambient) (m : Vec)
    (ψ φ χ : GlobalKillingSpinors.solutions L k q) :
    embedOdd (active L (2*L) (by positivity) n m (oddCoordinates L k q ψ) (oddCoordinates L k q φ) (oddCoordinates L k q χ)) =
      superBracket false true (superBracket true true (supercharge L k q ψ) (supercharge L k q φ)) (supercharge L k q χ) := by
  rw [coordinates L (2*L) hL.ne',supercharge,supercharge,supercharge,odd_odd,even_odd _ _ _ (ri_skew _ _) (ad_symplectic _ _)]
end AdS4CFT3.FullKosmann
#print axioms AdS4CFT3.FullKosmann.bulk_even_odd
