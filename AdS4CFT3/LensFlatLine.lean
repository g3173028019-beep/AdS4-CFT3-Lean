import AdS4CFT3.LensFundamental
import AdS4CFT3.HopfWeightedDensity
/-! Line local systems on the actual lens covering. Fibers are
equivariant complex amplitudes on the k-element lift torsor. Path
transport is descent of genuine homotopy-invariant covering monodromy.
Convention: upstairs functions transform by g^t, so parallel
transport around a positive closed Hopf loop acts by g^(−t). -/
noncomputable section
namespace AdS4CFT3.LensFlatLine
open Gravity LensCover LensWinding LensFundamental HopfWeightedDensity
open scoped Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
abbrev Fiber (k:ℕ) (x:Lens k):=(projection k) ⁻¹' {x}
def act {k:ℕ} [NeZero k] {x:Lens k} (g:HopfGroup k) (e:Fiber k x):Fiber k x:=
  (lens_quotient_cover k).toPermFiber x g e
def between {k:ℕ} [NeZero k] {x:Lens k} (e e':Fiber k x):HopfGroup k:=(lens_quotient_cover k).fiberEquivGroup e e'
theorem act_between {k:ℕ} [NeZero k] {x:Lens k} (e e':Fiber k x):act (between e e') e=e':=
  Subtype.ext ((lens_quotient_cover k).fiberEquivGroup_smul_self e)
theorem between_left {k:ℕ} [NeZero k] {x:Lens k} (e e':Fiber k x) (g:HopfGroup k):between e (act g e')=g*between e e':=by
  apply ((lens_quotient_cover k).fiberEquivGroup_eq_iff e _ _).2
  change g • e'.val=(g*between e e') • e.val
  rw [mul_smul];exact congrArg (fun a:SevenSphere=>g • a) (congrArg Subtype.val (act_between e e')).symm
def line (k:ℕ) [NeZero k] (t:ℤ) (x:Lens k):Submodule ℂ (Fiber k x→ℂ) where
  carrier:={f | ∀g:HopfGroup k,∀e:Fiber k x,f (act g e)=weight t g*f e}
  zero_mem':=by simp
  add_mem' {f h} A B:=by intro g e;change f _+h _=weight t g*(f e+h e);rw [A g e,B g e];ring
  smul_mem' c f A:=by intro g e;change c*f _=weight t g*(c*f e);rw [A g e];ring
def frame {k:ℕ} [NeZero k] (t:ℤ) {x:Lens k} (e:Fiber k x):line k t x ≃ₗ[ℂ] ℂ where
  toFun f:=f.val e
  invFun z:=⟨fun e'=>weight t (between e e')*z,fun g v=>by dsimp only;rw [between_left,wmul];ring⟩
  left_inv f:=by apply Subtype.ext;funext e';simp only;rw [←f.property (between e e') e,act_between]
  right_inv z:=by simp [between,weight]
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem dimension {k:ℕ} [NeZero k] (t:ℤ) {x:Lens k} (e:Fiber k x):Module.finrank ℂ (line k t x)=1:=by rw [(frame t e).finrank_eq];simp
theorem norm_intrinsic {k:ℕ} [NeZero k] (t:ℤ) {x:Lens k} (e v:Fiber k x) (f:line k t x):‖frame t e f‖=‖frame t v f‖:=by
  change ‖f.val e‖=‖f.val v‖;rw [←act_between e v,f.property,norm_mul,wnorm,one_mul]

def shuttle {k:ℕ} [NeZero k] {x y:Lens k} (γ:Path.Homotopic.Quotient x y):Fiber k x→Fiber k y:=
  (lens_cover k).monodromy γ
theorem commutes {k:ℕ} [NeZero k] {x y:Lens k} (γ:Path.Homotopic.Quotient x y) (g:HopfGroup k) (e:Fiber k x):
    shuttle γ (act g e)=act g (shuttle γ e):=(lens_quotient_cover k).monodromy_toPermFiber
theorem back {k:ℕ} [NeZero k] {x y:Lens k} (γ:Path.Homotopic.Quotient x y) (e:Fiber k x):shuttle γ.symm (shuttle γ e)=e:=by
  unfold shuttle;rw [←IsCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,IsCoveringMap.monodromy_refl];rfl
theorem forth {k:ℕ} [NeZero k] {x y:Lens k} (γ:Path.Homotopic.Quotient x y) (e:Fiber k y):shuttle γ (shuttle γ.symm e)=e:=by
  unfold shuttle;rw [←IsCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.symm_trans,IsCoveringMap.monodromy_refl];rfl
def carry {k:ℕ} [NeZero k] (t:ℤ) {x y:Lens k} (γ:Path.Homotopic.Quotient x y):line k t x ≃ₗ[ℂ] line k t y where
  toFun f:=⟨fun e=>f.val (shuttle γ.symm e),fun g e=>by dsimp only;rw [commutes,f.property]⟩
  invFun f:=⟨fun e=>f.val (shuttle γ e),fun g e=>by dsimp only;rw [commutes,f.property]⟩
  left_inv f:=by apply Subtype.ext;funext e;change f.val (shuttle γ.symm (shuttle γ e))=_;rw [back]
  right_inv f:=by apply Subtype.ext;funext e;change f.val (shuttle γ (shuttle γ.symm e))=_;rw [forth]
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem carry_parallel {k:ℕ} [NeZero k] (t:ℤ) {x y:Lens k} (γ:Path.Homotopic.Quotient x y) (e:Fiber k x) (f:line k t x):
    frame t (shuttle γ e) (carry t γ f)=frame t e f:=by change f.val (shuttle γ.symm (shuttle γ e))=_;rw [back];rfl
theorem isometric {k:ℕ} [NeZero k] (t:ℤ) {x y:Lens k} (γ:Path.Homotopic.Quotient x y) (e:Fiber k x) (v:Fiber k y) (f:line k t x):
    ‖frame t v (carry t γ f)‖=‖frame t e f‖:=by rw [norm_intrinsic t v (shuttle γ e),carry_parallel]
theorem transfer (k:ℕ) [NeZero k] (p:FundamentalGroup (Lens k) (point k)):
    shuttle p.asHom (based k)=act ((lens_quotient_cover k).fundamentalGroupToMulOpposite (based k) p).unop (based k):=
  Subtype.ext ((lens_quotient_cover k).unop_fundamentalGroupToMulOpposite_smul).symm
theorem holonomy (k:ℕ) [NeZero k] (t:ℤ) (p:FundamentalGroup (Lens k) (point k)) (f:line k t (point k)):
    carry t p.asHom f=weight (-t) ((lens_quotient_cover k).fundamentalGroupToMulOpposite (based k) p).unop • f:=by
  let g:=((lens_quotient_cover k).fundamentalGroupToMulOpposite (based k) p).unop
  apply (frame t (shuttle p.asHom (based k))).injective
  rw [carry_parallel];change f.val (based k)=weight (-t) g*f.val (shuttle p.asHom (based k))
  rw [transfer,f.property];change _=weight (-t) g*(weight t g*f.val (based k))
  unfold weight;rw [zpow_neg,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero _)),one_mul]
theorem positive_hopf_loop (k:ℕ) [NeZero k] (t q:ℤ) (f:line k t (point k)):
    carry t (Path.Homotopic.Quotient.mk (loop k q)) f=RankOneBF.unitRoot k^(-q*t) • f:=by
  have E:=holonomy k t (FundamentalGroup.fromPath (.mk (loop k q))) f
  rw [monodromy] at E
  change carry _ _ _=weight (-t) (deck k q) • f at E
  rw [show weight (-t) (deck k q)=(RankOneBF.unitRoot k^q)^(-t) by unfold weight;rw [←end_char];rfl,←zpow_mul,mul_neg,←neg_mul] at E
  exact E
end AdS4CFT3.LensFlatLine
#print axioms AdS4CFT3.LensFlatLine.holonomy
#print axioms AdS4CFT3.LensFlatLine.positive_hopf_loop
