import AdS4CFT3.TiltedGas
import AdS4CFT3.QuantumCoercivity

/-! # Asymmetric dual certificate for the positive mass tilt

The two affine pieces of the compact tent have unrelated left/right
slopes. The Gram representation and affine primitives are reused
from the undeformed quantum determinant proof. -/
noncomputable section
namespace AdS4CFT3.MassGas.Tilt
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology

def leftSlope (w:ℝ) := 1+w
def rightSlope (w:ℝ) := 1-w
def gap (w:ℝ) := 1-w^2
lemma slopes {w:ℝ} (hw:|w|<1) : 0<leftSlope w ∧ 0<rightSlope w ∧ 0<gap w := by
  have h:=abs_lt.mp hw;unfold leftSlope rightSlope gap
  refine ⟨by linarith,by linarith,?_⟩;nlinarith [mul_pos (show 0<1+w by linarith) (show 0<1-w by linarith)]
lemma slopes_id {w:ℝ} (hw:|w|<1) :
    leftSlope w+rightSlope w=2 ∧ 1/leftSlope w+1/rightSlope w=2/gap w := by
  have hs:=slopes hw
  have hg:gap w=leftSlope w*rightSlope w := by unfold gap leftSlope rightSlope;ring
  constructor
  · unfold leftSlope rightSlope;ring
  · rw [hg];field_simp [hs.1.ne',hs.2.1.ne'];unfold leftSlope rightSlope;ring

def tentW (w A x:ℝ) := max (A-trap w x) 0
def testW (w c A t:ℝ) :=
  affineSegment c A (leftSlope w) (-A/leftSlope w) 0 t+
    affineSegment c A (-rightSlope w) 0 (A/rightSlope w) t
lemma trap_left {t:ℝ} (ht:t≤0) (w:ℝ) : trap w t= -(leftSlope w*t) := by rw [trap,abs_of_nonpos ht,leftSlope];ring
lemma trap_right {t:ℝ} (ht:0≤t) (w:ℝ) : trap w t=rightSlope w*t := by rw [trap,abs_of_nonneg ht,rightSlope];ring
lemma feature_int (w c A x:ℝ) : Integrable (fun t=>feature c x t*testW w c A t) := by
  simp only [testW,mul_add]; exact (feature_affineSegment_integrable ..).add (feature_affineSegment_integrable ..)

lemma reproduce {w A:ℝ} (hw:|w|<1) (hA:0≤A) (c x:ℝ) :
    (∫t,feature c x t*testW w c A t)=tentW w A x := by
  let L:=leftSlope w;let R:=rightSlope w
  have hs:=slopes hw
  have hl : 0<L:=hs.1;have hr:0<R:=hs.2.1
  have hL : -A/L≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hl.le
  have hR : 0≤A/R := div_nonneg hA hr.le
  have bl : A+L*(-A/L)=0 := by field_simp <;> ring
  have br : A+-R*(A/R)=0 := by field_simp <;> ring
  simp_rw [testW,mul_add,integral_add (feature_affineSegment_integrable ..) (feature_affineSegment_integrable ..),
    feature_affineSegment_integral]
  change (if -A/L≤min 0 x then exp (c*(min 0 x-x))*(A+L*min 0 x)-exp (c*(-A/L-x))*(A+L*(-A/L)) else 0)+
    (if 0≤min (A/R) x then exp (c*(min (A/R) x-x))*(A+-R*min (A/R) x)-exp (c*(0-x))*(A+-R*0) else 0)=_
  rw [bl,mul_zero,sub_zero]
  rcases lt_or_ge x (-A/L) with hx|hx
  · have h0:=hx.trans_le hL;have h1:=h0.le.trans hR
    rw [min_eq_right h0.le,min_eq_right h1,if_neg hx.not_ge,if_neg h0.not_ge,tentW,trap_left h0.le]
    have hx' := (lt_div_iff₀ hl).mp hx;change 0+0=max (A- -(L*x)) 0
    rw [max_eq_right (by linarith : A- -(L*x)≤0)];ring
  · rcases lt_or_ge x 0 with h0|h0
    · have h1:=h0.le.trans hR
      rw [min_eq_right h0.le,min_eq_right h1,if_pos hx,if_neg h0.not_ge,tentW,trap_left h0.le]
      have ht:0≤A+L*x := by have := (div_le_iff₀ hl).mp hx;linarith
      change exp (c*(x-x))*(A+L*x)+0=max (A- -(L*x)) 0
      simp [ht]
    · rw [min_eq_left h0,if_pos hL,tentW,trap_right h0]
      rcases le_or_gt x (A/R) with h1|h1
      · rw [min_eq_right h1,if_pos h0]
        have ht:0≤A-R*x := by have := (le_div_iff₀ hr).mp h1;linarith
        change _=max (A-R*x) 0;rw [max_eq_left ht];simp;ring
      · rw [min_eq_left h1.le,if_pos hR,br,mul_zero]
        have ht:A-R*x≤0 := by have := (div_lt_iff₀ hr).mp h1;linarith
        change _=max (A-R*x) 0;rw [max_eq_right ht];simp

def sqSeg (c A d l r:ℝ) := (Ioc l r).indicator (fun t:ℝ=>(d+c*(A+d*t))^2)
lemma sqSeg_int (c A d l r:ℝ) : Integrable (sqSeg c A d l r) := by
  unfold sqSeg;rw [integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun t:ℝ=>(d+c*(A+d*t))^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
lemma test_sq (w c A t:ℝ) : testW w c A t^2=
    sqSeg c A (leftSlope w) (-A/leftSlope w) 0 t+
    sqSeg c A (-rightSlope w) 0 (A/rightSlope w) t := by
  change (((Ioc _ _).indicator (fun s:ℝ=>_+c*(A+_*s)) t)+((Ioc _ _).indicator (fun s:ℝ=>_+c*(A+_*s)) t))^2=_
  unfold sqSeg
  by_cases hl:t∈Ioc (-A/leftSlope w) 0 <;> by_cases hr:t∈Ioc 0 (A/rightSlope w)
  · exact False.elim (not_lt_of_ge hl.2 hr.1)
  all_goals simp [Set.indicator,hl,hr]
lemma test_sq_int (w c A:ℝ) : Integrable (fun t=>testW w c A t^2) := by
  simp_rw [test_sq];exact (sqSeg_int ..).add (sqSeg_int ..)
lemma int_sqSeg (c A d l r:ℝ) (h:l≤r) : (∫t,sqSeg c A d l r t)=
    squarePrimitive (c*d) (d+c*A) r-squarePrimitive (c*d) (d+c*A) l := by
  unfold sqSeg;rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le h]
  have he(t:ℝ):d+c*(A+d*t)=(c*d)*t+(d+c*A) := by ring
  simp_rw [he,affine_square_integral]

theorem test_sq_mass {w A:ℝ} (hw:|w|<1) (hA:0≤A) (c:ℝ) :
    (∫t,testW w c A t^2)=2*A+2*c^2*A^3/(3*gap w) := by
  let L:=leftSlope w;let R:=rightSlope w
  have hs:=slopes hw;have hl:0<L:=hs.1;have hr:0<R:=hs.2.1
  simp_rw [test_sq,integral_add (sqSeg_int ..) (sqSeg_int ..)]
  rw [int_sqSeg _ _ _ _ _ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hl.le),
    int_sqSeg _ _ _ _ _ (div_nonneg hA hr.le)]
  have e1 : L+R=2 := (slopes_id hw).1;have e2 : 1/L+1/R=2/gap w := (slopes_id hw).2
  calc _ = A*(L+R)+c^2*A^3/3*(1/L+1/R) := by
          change ((c*L)^2*0^3/3+(c*L)*(L+c*A)*0^2+(L+c*A)^2*0)-
            ((c*L)^2*(-A/L)^3/3+(c*L)*(L+c*A)*(-A/L)^2+(L+c*A)^2*(-A/L))+
            (((c*(-R))^2*(A/R)^3/3+(c*(-R))*(-R+c*A)*(A/R)^2+(-R+c*A)^2*(A/R))-
            ((c*(-R))^2*0^3/3+(c*(-R))*(-R+c*A)*0^2+(-R+c*A)^2*0))=_
          field_simp [hl.ne',hr.ne'];ring
       _ = _ := by rw [e1,e2];ring

end AdS4CFT3.MassGas.Tilt
