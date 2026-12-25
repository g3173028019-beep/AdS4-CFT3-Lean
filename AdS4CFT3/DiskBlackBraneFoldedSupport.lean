import AdS4CFT3.DiskBlackBraneVerticalAnnulus
import AdS4CFT3.DiskBlackBraneFoldValley

/-!
# Unit-comass comparison for folded planar RT competitors

Each negative-oriented sheet pays an actual positive area cost; it is
not treated as negative area. The other, signed part of the excess is
a sum of optical warp remainders. Its nonnegativity is the ordered-fold
valley theorem. The only term of indeterminate sign left is an explicit
boundary work derivative, which telescopes on gluing neighboring pieces.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

namespace SheetStack
variable {X : Type*}

def reversed (f : X→ℝ) : SheetStack X→ℝ
  | .single _ => 0
  | .prepend _ y t => f y+reversed f t

theorem reversed_nonneg (t : SheetStack X) {f : X→ℝ} (P : ∀x,0≤f x) : 0≤t.reversed f := by
  induction t with | single _ => exact le_rfl | prepend x y t K => exact add_nonneg (P y) K

theorem signed_with_reverse_cost (t : SheetStack X) {A F C : X→ℝ} (pos : ∀x,F x≤A x) (neg : ∀x,C x≤A x+F x) :
    t.signed F+t.reversed C≤t.unsigned A := by
  induction t with
  | single x => simpa only [signed,reversed,unsigned,add_zero] using pos x
  | prepend x y t K => dsimp only [signed,reversed,unsigned]; linarith only [pos x,neg y,K]

end SheetStack

def reversePenalty (M R ρ z : ℝ) := ρ*leafNormalZ M R ρ/z^2

theorem reversePenalty_pos {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) (Z : z∈exteriorHeight M) :
    0<reversePenalty M R ρ z :=
  div_pos (mul_pos hρ.1 (leafNormalZ_pos hM hr hρ)) (sq_pos_of_pos Z.1)

theorem reversed_sheet_cost {M R ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R)
    (Z : z∈exteriorHeight M) (p q : ℝ) : reversePenalty M R ρ z≤verticalAreaDensity M ρ z p q+verticalFlux M R ρ z p := by
  let b := leafNormalR M R ρ
  let B := opticalStretch M z
  let u := B*p
  let E := sqrt (1^2+radialMetric M z*((-p)^2+(-q/ρ)^2))
  have unit := leaf_unit_normal hM hr hρ
  have small : |b|≤1 := (sq_le_sq₀ (abs_nonneg b) zero_le_one).mp (by
    rw [sq_abs]; change (leafNormalR M R ρ)^2≤_; linarith only [sq_nonneg (leafNormalZ M R ρ),unit])
  have U : b*u≤|u| := (le_abs_self _).trans (by
    rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right small (abs_nonneg u))
  have W : |u|≤E := by
    apply (Real.le_sqrt (abs_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg (radialMetric_pos Z.2).le (add_nonneg (sq_nonneg _) (sq_nonneg _))))).mpr
    rw [sq_abs,show u^2=radialMetric M z*p^2 by rw [show u=B*p from rfl,mul_pow,opticalStretch_sq Z.2]]
    nlinarith only [mul_nonneg (radialMetric_pos Z.2).le (sq_nonneg (-q/ρ))]
  have F := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (U.trans W) (sq_nonneg z)) hρ.1.le
  change ρ*(b*(B*p)/z^2)≤ρ*(E/z^2) at F
  change _≤ρ*(E/z^2)+ρ*(_/z^2-b*(B/z^2)*p)
  unfold reversePenalty
  calc _ = ρ*(b*(B*p)/z^2)+ρ*(leafNormalZ M R ρ/z^2-b*(B/z^2)*p) := by ring
       _ ≤ _ := add_le_add F le_rfl

theorem one_sheet_flux_identity {M R l ρ z : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R) (p : ℝ) :
    ρ*leafNormalZ M R ρ*heightRemainder M l (properAltitude M R ρ) z =
      verticalFlux M R ρ z p-leafVerticalArea M R ρ+heightWorkRate M R l ρ z p := by
  rw [vertical_leaf_saturation hM hr hρ]
  unfold heightRemainder verticalFlux heightWorkRate; ring

theorem folded_density_support {X : Type*} {M R l ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hρ : ρ∈Ioo (0:ℝ) R)
    (L : l∈exteriorHeight M) (t : SheetStack X) (z p q : X→ℝ) (Z : ∀i,z i∈exteriorHeight M) (ord : t.ordered z) :
    leafVerticalArea M R ρ+t.reversed (fun i=>reversePenalty M R ρ (z i)) ≤
      t.unsigned (fun i=>verticalAreaDensity M ρ (z i) (p i) (q i)) + t.signed (fun i=>heightWorkRate M R l ρ (z i) (p i)) := by
  let h := properAltitude M R ρ
  let A (i : X) := verticalAreaDensity M ρ (z i) (p i) (q i)
  let F (i : X) := verticalFlux M R ρ (z i) (p i)
  let C (i : X) := reversePenalty M R ρ (z i)
  let K (i : X) := heightWorkRate M R l ρ (z i) (p i)
  let G (i : X) := heightRemainder M l h (z i)
  have P : t.signed F+t.reversed C≤t.unsigned A := t.signed_with_reverse_cost
    (fun i=>vertical_comass hM hr hρ (Z i).2 (p i) (q i)) (fun i=>reversed_sheet_cost hM hr hρ (Z i) (p i) (q i))
  have E : (fun i=>ρ*leafNormalZ M R ρ*G i)=(fun i=>F i-leafVerticalArea M R ρ+K i) :=
    funext (fun i=>one_sheet_flux_identity hM hr hρ (p i))
  have Q := congrArg (fun g=>t.signed g) E
  change t.signed (fun i=>(ρ*leafNormalZ M R ρ)*G i)=t.signed (fun i=>(F i-leafVerticalArea M R ρ)+K i) at Q
  rw [SheetStack.signed_scale,SheetStack.signed_add,SheetStack.signed_sub,SheetStack.signed_const] at Q
  have H := mul_nonneg (mul_nonneg hρ.1.le (leafNormalZ_pos hM hr hρ).le)
    (optical_stack_gap hM L (altitude_exterior hM hr hρ) Z ord)
  change 0≤(ρ*leafNormalZ M R ρ)*t.signed G at H
  change leafVerticalArea M R ρ+t.reversed C≤t.unsigned A+t.signed K
  linarith only [P,H,Q]

#print axioms folded_density_support
end AdS4CFT3.DiskThermal.BlackBrane
