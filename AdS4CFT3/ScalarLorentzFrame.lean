import AdS4CFT3.ScalarRobinCovariance

/-! Explicit observer separation of every point outside the closed forward
light cone, including spacelike points not separable in the original time axis. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real Set
open scoped InnerProductSpace
noncomputable section
abbrev Spatial := EuclideanSpace ℝ (Fin 2)

def boostMap (n:Spatial)(a b:ℝ)(x:Momentum):Momentum:=
  (a*x.1-b*⟪n,x.2⟫_ℝ, x.2+((a-1)*⟪n,x.2⟫_ℝ-b*x.1) • n)

def boostLinear (n:Spatial)(a b:ℝ):Momentum→ₗ[ℝ]Momentum where
  toFun:=boostMap n a b
  map_add' x y:=by
    apply Prod.ext
    · simp [boostMap,inner_add_right];ring
    · simp [boostMap,inner_add_right];module
  map_smul' r x:=by
    apply Prod.ext
    · simp [boostMap,real_inner_smul_right];ring
    · simp [boostMap,real_inner_smul_right];module

private theorem boost_projection {n:Spatial}(hn:‖n‖=1)(a b:ℝ)(x:Momentum):
    ⟪n,(boostMap n a b x).2⟫_ℝ=a*⟪n,x.2⟫_ℝ-b*x.1 := by
  simp only[boostMap,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one];ring

private theorem boost_undo {n:Spatial}(hn:‖n‖=1){a b:ℝ}(H:a^2-b^2=1)(x:Momentum):
    boostMap n a (-b) (boostMap n a b x)=x := by
  apply Prod.ext
  · change a*(a*x.1-b*⟪n,x.2⟫_ℝ)-(-b)*⟪n,(boostMap n a b x).2⟫_ℝ=x.1
    rw[boost_projection hn];linear_combination x.1*H
  · change (x.2+((a-1)*⟪n,x.2⟫_ℝ-b*x.1) • n)+((a-1)*⟪n,(boostMap n a b x).2⟫_ℝ-(-b)*(a*x.1-b*⟪n,x.2⟫_ℝ)) • n=x.2
    rw[boost_projection hn,add_assoc,←add_smul]
    have h:((a-1)*⟪n,x.2⟫_ℝ-b*x.1)+((a-1)*(a*⟪n,x.2⟫_ℝ-b*x.1)-(-b)*(a*x.1-b*⟪n,x.2⟫_ℝ))=0:=by linear_combination ⟪n,x.2⟫_ℝ*H
    rw[h,zero_smul,add_zero]

def observerBoost {n:Spatial}(hn:‖n‖=1){a b:ℝ}(H:a^2-b^2=1):Momentum≃L[ℝ]Momentum:=
  (LinearEquiv.ofLinear (boostLinear n a b) (boostLinear n a (-b))
    (by apply LinearMap.ext;intro x;have hNeg:a^2-(-b)^2=1:=by simpa only[neg_sq] using H
        change boostMap n a b (boostMap n a (-b) x)=x
        simpa only[neg_neg] using boost_undo hn hNeg x)
    (by apply LinearMap.ext;intro x;exact boost_undo hn H x)).toContinuousLinearEquiv

theorem boost_mass {n:Spatial}(hn:‖n‖=1){a b:ℝ}(H:a^2-b^2=1)(x:Momentum):
    massSquared (observerBoost hn H x)=massSquared x := by
  let v:=⟪n,x.2⟫_ℝ;let w:=(a-1)*v-b*x.1
  change (a*x.1-b*v)^2-‖x.2+w • n‖^2=x.1^2-‖x.2‖^2
  rw[norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hn,mul_one,sq_abs,real_inner_comm n x.2]
  change _-(_+2*(w*v)+_)=_;unfold w
  linear_combination (x.1^2-v^2)*H

theorem boost_orientation {n:Spatial}(hn:‖n‖=1){a b:ℝ}(H:a^2-b^2=1)(ha:0<a):0<(observerBoost hn H rest).1 := by
  change 0<a*1-b*⟪n,(0:Spatial)⟫_ℝ;simp [ha]

def closedFuture :Set Momentum:={x|‖x.2‖≤x.1}
theorem closedFuture_closed:IsClosed closedFuture :=isClosed_le (continuous_norm.comp continuous_snd) continuous_fst

/-- Closed forward light cone = intersection of all orthochronous observer
time half-spaces. The separating observer is explicitly a standard boost. -/
theorem separating_observer {x:Momentum}(hx:x∉closedFuture):
    ∃L:Momentum≃L[ℝ]Momentum,(∀k,massSquared (L k)=massSquared k) ∧ 0<(L rest).1 ∧ (L x).1<0 := by
  by_cases ht:x.1<0
  · exact ⟨ContinuousLinearEquiv.refl ℝ Momentum,fun _=>rfl,by norm_num[rest],ht⟩
  have ht':0≤x.1:=le_of_not_gt ht
  have hgap:x.1<‖x.2‖:=lt_of_not_ge hx
  let r:=‖x.2‖;have hr:0<r:=ht'.trans_lt hgap
  let n:=r⁻¹ • x.2
  have hn:‖n‖=1:=by unfold n;rw[norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)];change r⁻¹*r=1;exact inv_mul_cancel₀ hr.ne'
  have hproj:⟪n,x.2⟫_ℝ=r:=by unfold n;rw[real_inner_smul_left,real_inner_self_eq_norm_sq];change r⁻¹*r^2=r;field_simp
  let v:=(x.1/r+1)/2
  have hv0:0≤v:=by unfold v;positivity
  have hv1:v<1:=by have := (div_lt_one hr).mpr hgap;unfold v;linarith
  have hvr:x.1<v*r:=by
    have hEq:v*r=(x.1+r)/2:=by unfold v;field_simp
    rw[hEq];linarith
  let d:=√(1-v^2);have hd:0<d:=sqrt_pos.mpr (by nlinarith[mul_pos (sub_pos.mpr hv1) (add_pos_of_pos_of_nonneg one_pos hv0)])
  let a:=d⁻¹;let b:=a*v;have ha:0<a:=inv_pos.mpr hd
  have hs:d^2=1-v^2:=sq_sqrt (by have :=hd;unfold d at this;exact (sqrt_pos.mp this).le)
  have H:a^2-b^2=1:=by unfold b a;field_simp;linear_combination -hs
  refine ⟨observerBoost hn H,boost_mass hn H,boost_orientation hn H ha,?_⟩
  change a*x.1-b*⟪n,x.2⟫_ℝ<0;rw[hproj];unfold b;nlinarith[mul_lt_mul_of_pos_left hvr ha]

#print axioms separating_observer
end
end AdS4CFT3.Scalar.RobinSpectral
