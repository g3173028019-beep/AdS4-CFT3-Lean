import AdS4CFT3.FockSpinMetric

/-! Intrinsic spinor bilinear on the actual unit S⁷. Its metric dual is
a linear skew field on ℝ⁸, hence restricts to a tangent Killing field.
The four-plane rotor intertwining and unitarity establish deck descent,
without assuming that a spinor bilinear is geometrically invariant. -/
noncomputable section
namespace AdS4CFT3.SphereKillingCurrent
open HopfClifford HopfSpinCover HopfMajorana SphereSpinConnection FockSpinMetric

def raw (u v : Spinor) (n : Vec) (i : Axis) : ℝ :=
  (h u (slash n (gamma i v))-h u (gamma i (slash n v)))/2

theorem field_pair (u v : Spinor) (n x : Vec) :
    dot (raw u v n) x = (h u (slash n (slash x v))-h u (slash x (slash n v)))/2 := by
  rw [FockSpinMetric.slash_apply x v,FockSpinMetric.slash_apply x (slash n v),map_sum]
  have sm (i : Axis) : slash n (x i • gamma i v)=x i • slash n (gamma i v) :=
    (slash n).restrictScalars ℝ |>.map_smul _ _
  simp only [sm,hsum,hsmul,←Finset.sum_sub_distrib,Finset.sum_div,dot,raw]
  apply Finset.sum_congr rfl;intro i _;ring

theorem field_is_Killing (u v : Spinor) (n x : Vec) :
    dot (raw u v n) x+dot n (raw u v x)=0 := by
  rw [show dot n (raw u v x)=dot (raw u v x) n by simp [dot,mul_comm],field_pair,field_pair];ring

theorem tangent (u v : Spinor) (n : Vec) : dot n (raw u v n)=0 := by
  have he:=field_is_Killing u v n n
  rw [show dot (raw u v n) n = dot n (raw u v n) by simp [dot,mul_comm]] at he;linarith

theorem geometric_current (u v : Spinor) (n x : Vec) (ht : dot n x=0) :
    dot (raw u v n) x=h u (intrinsic n x v) := by
  rw [field_pair];have hh:=LinearMap.congr_fun (slash_normal_anti n x ht) v
  change slash n (slash x v) = -(slash x (slash n v)) at hh
  change _=h u (slash n (slash x v));rw [hh]
  simp only [h,Pi.neg_apply,inner_neg_right,Finset.sum_neg_distrib];ring

def field (u v : Spinor) : Vec →ₗ[ℝ] Vec where
  toFun := raw u v
  map_add' x y := by
    funext i
    simp only [raw,slash_add,LinearMap.add_apply,map_add,hadd,Pi.add_apply];ring
  map_smul' r x := by
    funext i;change raw u v (r • x) i=r*raw u v x i
    rw [raw,raw,slash_smul]
    have e (w : Spinor) : ((r:ℂ) • slash x) w = r • slash x w := by
      rw [LinearMap.smul_apply,Complex.coe_smul]
    rw [e,e,show gamma i (r • slash x v)=r • gamma i (slash x v) from ((gamma i).restrictScalars ℝ).map_smul _ _,hsmul,hsmul];ring

/-- Spinor phase intertwiners cover exactly the physical rotation on each
real and imaginary coordinate pair. -/
def rotate (g : Circle) (x : Vec) (a : Axis) :=
  if a.2 then (g:ℂ).im*x (a.1,false)+(g:ℂ).re*x (a.1,true)
  else (g:ℂ).re*x (a.1,false)-(g:ℂ).im*x (a.1,true)

local instance : MulAction Circle Gravity.SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Gravity.Transverse) 1))

/-- This is exactly the actual deck action in normal coordinates. -/
theorem normal_rotation (g : Circle) (s : Gravity.SevenSphere) :
    LensKillingSpinors.normal (g • s)=rotate g (LensKillingSpinors.normal s) := by
  funext ⟨j,b⟩
  cases b
  · change ((g:ℂ)*s.val j).re=_
    simp [rotate,LensKillingSpinors.normal,SphereAtlas.coords,Complex.mul_re]
  · change ((g:ℂ)*s.val j).im=_
    simp [rotate,LensKillingSpinors.normal,SphereAtlas.coords,Complex.mul_im];ring

theorem rotate_metric (g : Circle) (x y : Vec) : dot (rotate g x) (rotate g y)=dot x y := by
  simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,rotate,if_true,Bool.false_eq_true,if_false]
  apply Finset.sum_congr rfl;intro j _
  have hg:=g.normSq_coe;change (g:ℂ).re*(g:ℂ).re+(g:ℂ).im*(g:ℂ).im=1 at hg
  linear_combination (x (j,true)*y (j,true)+x (j,false)*y (j,false))*hg

theorem rotate_inv (g : Circle) (x : Vec) : rotate g (rotate g⁻¹ x)=x := by
  funext ⟨j,b⟩
  have hg:=g.normSq_coe;change (g:ℂ).re*(g:ℂ).re+(g:ℂ).im*(g:ℂ).im=1 at hg
  cases b <;> simp [rotate,Circle.coe_inv_eq_conj] <;> first
    | linear_combination x (j,true)*hg
    | linear_combination x (j,false)*hg

theorem rotor_covariance (g : Circle) (x : Vec) (v : Spinor) :
    spinLift g (slash x v)=slash (rotate g x) (spinLift g v) := by
  simp only [slash,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Fintype.sum_prod_type,Fintype.sum_bool]
  apply Finset.sum_congr rfl;intro j _
  obtain ⟨hx,hy⟩:=covers_rotation g j v
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul];rw [hx,hy];funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,rotate,if_true,Bool.false_eq_true,if_false]
  push_cast;ring

theorem twist_covariance (q : ℤ) (g : Circle) (x : Vec) (v : Spinor) :
    twisted q g (slash x v)=slash (rotate g x) (twisted q g v) := by
  simp only [twisted,LinearMap.smul_apply,map_smul,rotor_covariance]

private theorem dot_detect (u v : Vec) (h : ∀ x, dot u x=dot v x) : u=v := by
  funext i;simpa [dot,Pi.single_apply,mul_ite] using h (Pi.single i 1)

theorem transported (q : ℤ) (g : Circle) (u v : Spinor) (n : Vec) :
    raw (twisted q g u) (twisted q g v) (rotate g n)=rotate g (raw u v n) := by
  apply dot_detect;intro y
  let x:=rotate g⁻¹ y
  have he : rotate g x=y := rotate_inv g y
  rw [←he,rotate_metric,field_pair,field_pair]
  simp only [←twist_covariance,twist_unitary]

/-- The vector transforms equivariantly under the actual deck group, so
it defines a tangent field downstairs; the spin structure sign cancels. -/
theorem descends (k : ℕ) (q : ℤ) (u v : majorana (fixedChiral k q))
    (g : ABJM.residual k) (n : Vec) : raw u.val v.val (rotate g.val n)=rotate g.val (raw u.val v.val n) := by
  have fix (a : majorana (fixedChiral k q)) : twisted q g.val a.val=a.val :=
    ((mem_fixed k q a.val).mp ((majorana_iff _ _).mp a.property).1).2 g
  simpa only [fix u,fix v] using transported q g.val u.val v.val n

end AdS4CFT3.SphereKillingCurrent
#print axioms AdS4CFT3.SphereKillingCurrent.geometric_current
#print axioms AdS4CFT3.SphereKillingCurrent.descends
