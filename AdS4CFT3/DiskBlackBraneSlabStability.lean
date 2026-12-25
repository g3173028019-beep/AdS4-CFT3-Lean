import AdS4CFT3.DiskBlackBraneSlabFlow

/-!
# Coherent shooting and continuous dependence on the tip load

On each positive UV cutoff the nonlinear cap solution is unique and
Lipschitz in the tip data. Restricting the cutoff does not change the
solution on the overlap, since the clipping extension disappears there.
All constants below may depend on the positive cutoff, not on q.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem capPrimitive_congr {F G : ℝ→ℝ×ℝ} (q : ℝ) {x : ℝ} (hx : 0≤x) (h : EqOn F G (Icc 0 x)) :
    capPrimitive q F x=capPrimitive q G x := by
  apply Prod.ext
  · change q+_=q+_
    congr 1; apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun z hz=>congrArg Prod.fst (h hz)
  · unfold capPrimitive axisPrimitive; dsimp
    congr 1; apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]; intro z hz; change axisWeight z*(F z).2=axisWeight z*(G z).2; rw [h hz]

theorem SlabShot.restrict {a b q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) (ab : a≤b) (b1 : b≤1) :
    SlabShot b q A := by
  have inc : Icc (0:ℝ) (1-b)⊆Icc (0:ℝ) (1-a) := Icc_subset_Icc_right (by linarith)
  refine ⟨S.floorPositive.trans_le ab,b1,S.tipLoad,S.continuous,S.tip,fun x h=>S.square x (inc h),?_⟩
  intro x hx; rw [S.flow x (inc hx)]
  apply capPrimitive_congr q hx.1; intro z hz
  have s : z∈Icc (0:ℝ) (1-b) := ⟨hz.1,hz.2.trans hx.2⟩
  have H := S.square z (inc s)
  change clipShoot S.floorLeOne (z,A z)=clipShoot b1 (z,A z)
  rw [S.original (inc s)]
  change squareField (1-z,(A z).1,shotTilt A z)=squareField (slabRay b1 z,unitClip (A z).1,unitClip ((slabRay b1 z)^2*(A z).2))
  rw [slabRay_fixed b1 s,clip_fixed ⟨H.1,H.2.1.trans S.tipLoad.2⟩]
  change squareField (1-z,(A z).1,shotTilt A z)=squareField (1-z,(A z).1,unitClip (shotTilt A z))
  rw [clip_fixed H.2.2]

theorem slab_dependence {a : ℝ} (a0 : 0<a) (a1 : a≤1) :
    ∃ L≥0, ∀ q r : ℝ, ∀ A B : ℝ→ℝ×ℝ, SlabShot a q A → SlabShot a r B →
      ∀ x∈Icc (0:ℝ) (1-a), dist (A x) (B x)≤L*dist q r := by
  obtain ⟨K,S⟩ := clipShoot_regular a0 a1
  let c := 2*(K:ℝ)+1
  have cp : 0<c := by unfold c; positivity
  refine ⟨2*exp c,by positivity,?_⟩
  intro q r A B s t
  let D (x : ℝ) := exp (-(c*x))*dist (A x) (B x)
  have dc : Continuous D := by unfold D; have ca := s.continuous; have cb := t.continuous; fun_prop
  obtain ⟨v,hv,MAX⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (sub_nonneg.mpr a1)) dc.continuousOn
  have vd : 0≤D v := mul_nonneg (exp_pos _).le dist_nonneg
  have pt (x : ℝ) (hx : x∈Icc (0:ℝ) (1-a)) : dist (A x) (B x)≤D v*exp (c*x) := by
    have H := MAX hx
    change exp (-(c*x))*dist (A x) (B x)≤D v at H
    rwa [exp_neg,←div_eq_inv_mul,div_le_iff₀ (exp_pos _)] at H
  let F (x : ℝ) := clipShoot a1 (x,A x)
  let G (x : ℝ) := clipShoot a1 (x,B x)
  have cf : Continuous F := Continuous.comp (f:=fun x:ℝ=>(x,A x)) S.continuous (continuous_id.prodMk s.continuous)
  have cg : Continuous G := Continuous.comp (f:=fun x:ℝ=>(x,B x)) S.continuous (continuous_id.prodMk t.continuous)
  have hD (x : ℝ) (hx : x∈Icc (0:ℝ) v) : dist (F x) (G x)≤((K:ℝ)*D v)*exp (c*x) := by
    have X := S.state x (A x) (B x)
    exact (X.trans (mul_le_mul_of_nonneg_left (pt x ⟨hx.1,hx.2.trans hv.2⟩) K.coe_nonneg)).trans_eq (mul_assoc _ _ _).symm
  have H := damped_primitive_dist cf cg ⟨hv.1,by linarith [hv.2]⟩ cp (mul_nonneg K.coe_nonneg vd) q r hD
  change exp (-(c*v))*dist (capPrimitive q (fun x=>clipShoot a1 (x,A x)) v) (capPrimitive r (fun x=>clipShoot a1 (x,B x)) v)≤_ at H
  rw [←s.flow v hv,←t.flow v hv] at H
  change D v≤dist q r+(K:ℝ)*D v/c at H
  have khalf : (K:ℝ)/c≤1/2 := (div_le_iff₀ cp).mpr (by unfold c; linarith)
  have kh := mul_le_mul_of_nonneg_right khalf vd
  rw [show (K:ℝ)*D v/c=(K/c)*D v by ring] at H
  have vv : D v≤2*dist q r := by linarith
  intro x hx
  have ex : exp (c*x)≤exp c := exp_le_exp.mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show x≤1 by linarith [hx.2]) cp.le)
  exact ((pt x hx).trans (mul_le_mul vv ex (exp_pos _).le (by positivity))).trans_eq (by ring)

theorem SlabShot.equal_on {a q : ℝ} {A B : ℝ→ℝ×ℝ} (S : SlabShot a q A) (T : SlabShot a q B) :
    EqOn A B (Icc 0 (1-a)) := by
  obtain ⟨L,_,D⟩ := slab_dependence S.floorPositive S.floorLeOne
  intro x hx; have d := D q q A B S T x hx
  rw [dist_self,mul_zero,dist_le_zero] at d; exact d

#print axioms slab_dependence
#print axioms SlabShot.equal_on
end AdS4CFT3.DiskThermal.BlackBrane
