import AdS4CFT3.D4GravitationalWZ
/-! Explicit affine, horizontal coordinate chart centered on any projective
line. It identifies horizontal vectors with genuine tangent coordinates;
the orthogonal coordinate of the CP² hyperplane is an actual normal line.
This supplements the Hom-bundle calculation: no formal smooth tangent
bundle identification is assumed just from its dimension. -/
noncomputable section
namespace AdS4CFT3.ProjectiveMovingChart
open ToricProjective ToricLift ProjectiveHyperplane ProjectiveProjector ProjectiveChernTrace D4GravitationalWZ
open scoped LinearAlgebra.Projectivization ComplexConjugate
def lift {n:ℕ} (u:E n) (x:P n):E n:=Projectivization.lift
  (fun v:{w:E n//w≠0}=>(inner ℂ u v.val)⁻¹ • v.val) (by
    intro v w a h;have ha:a≠0:=by intro e;rw [e,zero_smul] at h;exact v.property h
    change (inner ℂ u v.val)⁻¹ • v.val=_
    rw [h,inner_smul_right,←smul_assoc,smul_eq_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ha,mul_one]) x
@[simp] theorem lift_mk {n:ℕ} (u v:E n) (hv:v≠0):lift u (Projectivization.mk ℂ v hv)=(inner ℂ u v)⁻¹ • v:=rfl
def U {n:ℕ} (u:E n):Set (P n):={x | inner ℂ u (lift u x)=1}
theorem in_U {n:ℕ} (u v:E n) (hv:v≠0):Projectivization.mk ℂ v hv∈U u ↔ inner ℂ u v≠0:=by
  change inner ℂ u ((inner ℂ u v)⁻¹ • v)=1 ↔ _
  rw [inner_smul_right];by_cases h:inner ℂ u v=0 <;> simp [h]
theorem open_U {n:ℕ} (u:E n):IsOpen (U u):=by
  rw [←Projectivization.isQuotientMap_mk'.isOpen_preimage]
  change IsOpen {v:{w:E n//w≠0} | Projectivization.mk ℂ v.val v.property∈U u}
  simp_rw [in_U];exact isOpen_ne_fun (continuous_const.inner continuous_subtype_val) continuous_const
theorem cont {n:ℕ} (u:E n):Continuous (fun x:U u=>lift u x.val):=by
  apply (Projectivization.isQuotientMap_mk'.restrictPreimage_isOpen (open_U u)).continuous_iff.2
  let C:=(Projectivization.mk' ℂ : {w:E n//w≠0}→P n) ⁻¹' U u
  let f:C→E n:=fun v=>v.val.val
  have hf:Continuous f:=continuous_subtype_val.comp continuous_subtype_val
  have h (v:C):inner ℂ u (f v)≠0:=(in_U _ _ _).mp v.property
  exact ((continuous_const.inner hf).inv₀ h).smul hf
abbrev H {n:ℕ} (u:E n):={v:E n // inner ℂ u v=0}
theorem aff_normal {n:ℕ} (u:E n) (hu:‖u‖=1) (v:H u):inner ℂ u (u+v.val)=1:=by rw [inner_add_right,normed hu,v.property,add_zero]
theorem aff_ne {n:ℕ} (u:E n) (hu:‖u‖=1) (v:H u):u+v.val≠0:=by intro e;have h:=aff_normal u hu v;rw [e,inner_zero_right] at h;exact zero_ne_one h
def chart {n:ℕ} (u:E n) (hu:‖u‖=1):U u ≃ₜ H u where
  toFun x:=⟨lift u x.val-u,by rw [inner_sub_right,show inner ℂ u (lift u x.val)=1 from x.property,normed hu,sub_self]⟩
  invFun v:=⟨Projectivization.mk ℂ (u+v.val) (aff_ne u hu v),(in_U _ _ _).2 (by rw [aff_normal u hu v];exact one_ne_zero)⟩
  left_inv x:=by
    apply Subtype.ext;change Projectivization.mk ℂ (u+(lift u x.val-u)) _=x.val
    conv_rhs=>rw [←x.val.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨(inner ℂ u x.val.rep)⁻¹,?_⟩
    rw [show u+(lift u x.val-u)=lift u x.val by abel];conv_rhs=>rw [←x.val.mk_rep]
    rw [lift_mk]
  right_inv v:=by apply Subtype.ext;change lift u (Projectivization.mk ℂ (u+v.val) _)-u=v.val;rw [lift_mk,aff_normal u hu v,inv_one,one_smul,add_sub_cancel_left]
  continuous_toFun:=Continuous.subtype_mk ((cont u).sub continuous_const) _
  continuous_invFun:=Continuous.subtype_mk (Projectivization.continuous_mk (continuous_const.add continuous_subtype_val) _) _
def lastVector (n:ℕ):E (n+1):=WithLp.toLp 2 (Fin.lastCases 1 (fun _=>0))
theorem transverse {n:ℕ} (v:E n):inner ℂ (append v) (lastVector n)=0:=by
  rw [PiLp.inner_apply,Fin.sum_univ_castSucc];simp only [cast_coord,last_coord,inner_zero_left,add_zero]
  apply Finset.sum_eq_zero;intro i _;change inner ℂ _ (Fin.lastCases (motive:=fun _=>ℂ) 1 (fun _=>0) i.castSucc)=0;rw [Fin.lastCases_castSucc,inner_zero_right]
theorem hyperplane_normal {n:ℕ} (u x y:E n) (hu:‖u‖=1):
    let z:=(append u).ofLp;let a:=(append x).ofLp;let b:=(append y).ofLp;let e:=(lastVector n).ofLp
    T z a b*out e z=(-S a b) • out e z:=by
  dsimp only;apply normal_hom
  · rw [ip_inner,normed ((norm_preserved _).trans hu)]
  all_goals rw [ip_inner,transverse]
end AdS4CFT3.ProjectiveMovingChart
#print axioms AdS4CFT3.ProjectiveMovingChart.chart
#print axioms AdS4CFT3.ProjectiveMovingChart.hyperplane_normal
