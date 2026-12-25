import AdS4CFT3.HopfAffine
/-! Every affine chart of CP³ admits an explicit product
trivialization of S⁷/μₖ. The residual circle coordinate is the unit
phase of u_j^k; continuity does not require a continuous global kth
root. Transition functions are the kth powers of Hopf transitions. -/
noncomputable section
namespace AdS4CFT3.HopfBundle
open Gravity LensCover HopfReduction HopfAffine Complex Topology
open scoped Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def coordinate (k:ℕ) (j:Fin 4):Lens k→ℂ:=Quotient.lift (fun u:SevenSphere=>(u.val j)^k) (by
  rintro u v ⟨g,h⟩;rw [←h];change ((g.val:ℂ)*v.val j)^k=(v.val j)^k
  rw [mul_pow,←Circle.coe_pow,show g.val^k=1 from g.property];simp)
theorem coord_cont (k:ℕ) (j:Fin 4):Continuous (coordinate k j):=continuous_quot_lift _ (((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).pow _)
theorem coord_action (k:ℕ) [NeZero k] (j:Fin 4) (a:Circle) (x:Lens k):
    coordinate k j (action k a x)=(a:ℂ)*coordinate k j x:=by
  induction x using Quotient.inductionOn with | _ u=>
    change (((root k a:Circle):ℂ)*u.val j)^k=(a:ℂ)*(u.val j)^k
    rw [mul_pow,←Circle.coe_pow,root_pow]
def unit (z:ℂ):ℂ:=z/(‖z‖:ℂ)
theorem unit_cont {X:Type*} [TopologicalSpace X] {f:X→ℂ} (h:Continuous f) (hn:∀x,f x≠0):Continuous (fun x=>unit (f x)):=
  h.div (Complex.continuous_ofReal.comp h.norm) (fun x=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x)))
theorem unit_norm {z:ℂ} (h:z≠0):‖unit z‖=1:=by simp [unit,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_ne_zero_iff.mpr h]
theorem unit_turn (a:Circle) (z:ℂ):unit ((a:ℂ)*z)=(a:ℂ)*unit z:=by simp [unit,norm_mul,mul_div_assoc]
theorem unit_real {x:ℝ} (hx:0<x):unit (x:ℂ)=1:=by simp [unit,Complex.norm_real,Real.norm_of_nonneg hx.le,hx.ne']
abbrev Domain (k:ℕ) (j:Fin 4):=(toCP k) ⁻¹' U j
theorem coord_ne (k:ℕ) [NeZero k] (j:Fin 4) (x:Lens k) (h:x∈Domain k j):coordinate k j x≠0:=by
  induction x using Quotient.inductionOn with | _ u=>
    exact pow_ne_zero _ ((mem_mk _ _ _).mp h)
def phase (k:ℕ) [NeZero k] (j:Fin 4) (x:Domain k j):Circle:=
  ⟨unit (coordinate k j x.val),mem_sphere_zero_iff_norm.mpr (unit_norm (coord_ne k j _ x.property))⟩
theorem phase_cont (k:ℕ) [NeZero k] (j:Fin 4):Continuous (phase k j):=by
  apply Continuous.subtype_mk;exact unit_cont ((coord_cont k j).comp continuous_subtype_val) (fun x=>coord_ne k j x.val x.property)
def localPoint (k:ℕ) (j:Fin 4) (p:U j):Lens k:=projection k (localLift j p)
theorem base_localPoint (k:ℕ) (j:Fin 4) (p:U j):toCP k (localPoint k j p)=p.val:=section_base _ _
theorem normalized (k:ℕ) (j:Fin 4) (p:U j):unit (coordinate k j (localPoint k j p))=1:=by
  change unit (((localLift j p).val j)^k)=1
  rw [section_coord,←Complex.ofReal_pow];apply unit_real
  exact pow_pos (inv_pos.mpr (norm_pos_iff.mpr (nz p))) _
def inverseChart (k:ℕ) [NeZero k] (j:Fin 4) (z:U j×Circle):Domain k j:=
  ⟨action k z.2 (localPoint k j z.1),by change toCP _ _∈U j;rw [base_action,base_localPoint];exact z.1.property⟩
theorem phase_inv (k:ℕ) [NeZero k] (j:Fin 4) (z:U j×Circle):phase k j (inverseChart k j z)=z.2:=by
  apply Circle.ext;change unit (coordinate k j (action k z.2 (localPoint k j z.1)))=_
  rw [coord_action,unit_turn,normalized,mul_one]
theorem inverse_cont (k:ℕ) [NeZero k] (j:Fin 4):Continuous (inverseChart k j):=by
  have g:Continuous (localPoint k j):=(lens_cover k).continuous.comp (continuous_section j)
  have P:Continuous (fun z:U j×Circle=>(z.2,localPoint k j z.1)):=continuous_snd.prodMk (g.comp continuous_fst)
  exact ((action_continuous k).comp P).subtype_mk _
set_option maxHeartbeats 650000 in
def chart (k:ℕ) [NeZero k] (j:Fin 4):Domain k j ≃ₜ U j×Circle where
  toFun x:=(⟨toCP k x.val,x.property⟩,phase k j x)
  invFun:=inverseChart k j
  left_inv x:=by
    let p:U j:=⟨toCP k x.val,x.property⟩
    have H:toCP k x.val=toCP k (localPoint k j p):=(base_localPoint k j p).symm
    obtain ⟨a,ha,_⟩:=(fiber_torsor _ _ _).1 H
    have e:inverseChart k j (p,a)=x:=Subtype.ext ha
    have h:=phase_inv k j (p,a);rw [e] at h
    apply Subtype.ext;change action k (phase k j x) (localPoint k j p)=x.val;rw [h];exact ha
  right_inv z:=by
    apply Prod.ext
    · apply Subtype.ext;exact (base_action _ _ _).trans (base_localPoint _ _ _)
    · exact phase_inv _ _ _
  continuous_toFun:=((continuous_toCP k).comp continuous_subtype_val).subtype_mk _ |>.prodMk (phase_cont k j)
  continuous_invFun:=inverse_cont k j
theorem coordinate_exponent (k:ℕ) [NeZero k] (j:Fin 4) (u:SevenSphere) (hu:base u∈U j):
    ((phase k j ⟨projection k u,hu⟩:Circle):ℂ)=unit (u.val j)^k:=by
  change unit ((u.val j)^k)=_
  simp [unit,norm_pow,div_pow]
end AdS4CFT3.HopfBundle
#print axioms AdS4CFT3.HopfBundle.chart
#print axioms AdS4CFT3.HopfBundle.coordinate_exponent
