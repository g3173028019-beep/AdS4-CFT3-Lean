import AdS4CFT3.HopfReduction
/-! Holomorphic homogeneous coordinate charts and continuous unit
Hopf lifts on all of genuine complex projective three-space. -/
noncomputable section
namespace AdS4CFT3.HopfAffine
open Gravity LensCover HopfReduction Complex Topology
open scoped LinearAlgebra.Projectivization Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def affine (j:Fin 4) (x:CP3):Transverse:=Projectivization.lift (fun u:{v:Transverse//v≠0}=>(u.val j)⁻¹ • u.val) (by
  intro u v a h
  have ha:a≠0:=by intro z;rw [z,zero_smul] at h;exact u.property h
  change (u.val j)⁻¹ • u.val=_
  rw [h];change (a*v.val j)⁻¹ • (a • v.val)=_
  rw [←smul_assoc,smul_eq_mul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ ha,mul_one]) x
@[simp] theorem affine_mk (j:Fin 4) (u:Transverse) (hu:u≠0):affine j (Projectivization.mk ℂ u hu)=(u j)⁻¹ • u:=rfl
def U (j:Fin 4):Set CP3:={x | affine j x j=1}
theorem mem_mk (j:Fin 4) (u:Transverse) (hu:u≠0):Projectivization.mk ℂ u hu∈U j ↔ u j≠0:=by
  change (u j)⁻¹*u j=1 ↔ u j≠0;by_cases c:u j=0 <;> simp [c]
theorem open_U (j:Fin 4):IsOpen (U j):=by
  rw [←Projectivization.isQuotientMap_mk'.isOpen_preimage]
  change IsOpen {u:{v:Transverse//v≠0} | Projectivization.mk ℂ u.val u.property∈U j}
  simp_rw [mem_mk];exact isOpen_ne_fun ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val) continuous_const
theorem atlas (x:CP3):∃j:Fin 4,x∈U j:=by
  obtain ⟨u,rfl⟩:=sphere_onto x
  obtain ⟨j,h⟩:=sphere_has_nonzero_coord u;exact ⟨j,(mem_mk _ _ _).2 h⟩
theorem affine_cont (j:Fin 4):Continuous (fun x:U j=>affine j x.val):=by
  apply (Projectivization.isQuotientMap_mk'.restrictPreimage_isOpen (open_U j)).continuous_iff.2
  let V:=(Projectivization.mk' ℂ : {v:Transverse//v≠0}→CP3) ⁻¹' U j
  let f:V→Transverse:=fun u=>u.val.val
  have C:Continuous f:=continuous_subtype_val.comp continuous_subtype_val
  have H (u:V):f u j≠0:=(mem_mk _ _ _).mp u.property
  exact (((PiLp.continuous_apply 2 _ j).comp C).inv₀ H).smul C
theorem nz {j:Fin 4} (x:U j):affine j x.val≠0:=by
  intro h;have H:x.val∈U j:=x.property;change affine j x.val j=1 at H;rw [h] at H;exact zero_ne_one H
def localLift (j:Fin 4) (x:U j):SevenSphere:=SevenSphereTopology.wrap (affine j x.val) (nz x)
theorem continuous_section (j:Fin 4):Continuous (localLift j):=SevenSphereTopology.cont_wrap _ (affine_cont j) nz
theorem section_base (j:Fin 4) (x:U j):base (localLift j x)=x.val:=by
  obtain ⟨u,hu⟩:=sphere_onto x.val
  rw [←hu];apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨((‖affine j x.val‖⁻¹:ℝ):ℂ)*(u.val j)⁻¹,?_⟩
  change _=‖affine j x.val‖⁻¹ • affine j x.val
  rw [mul_smul,Complex.coe_smul,←hu];rfl
theorem section_coord (j:Fin 4) (x:U j):((localLift j x).val j:ℂ)=(‖affine j x.val‖⁻¹:ℝ):=by
  change (‖affine j x.val‖⁻¹:ℝ) • (affine j x.val j)=_
  rw [show affine j x.val j=1 from x.property,Complex.real_smul,mul_one]
theorem action_continuous (k:ℕ) [NeZero k]:Continuous (fun a:Circle×Lens k=>action k a.1 a.2):=by
  let Q:Circle×SevenSphere→Circle×Lens k:=Prod.map (fun a=>a^k) (projection k)
  have H: IsOpenQuotientMap Q:=(Circle.isQuotientCoveringMap_npow k).isOpenQuotientMap.prodMap (lens_quotient_cover k).isOpenQuotientMap
  apply H.isQuotientMap.continuous_iff.2
  have h:(fun a:Circle×Lens k=>action k a.1 a.2) ∘ Q=fun z:Circle×SevenSphere=>projection k (z.1 • z.2):=by funext z;exact action_pow k _ _
  rw [h];apply (lens_cover k).continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun z:Circle×SevenSphere=>(z.1:ℂ) • z.2.val)
  exact (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)
theorem base_action (k:ℕ) [NeZero k] (a:Circle) (x:Lens k):toCP k (action k a x)=toCP k x:=by
  induction x using Quotient.inductionOn with | _ v=>exact (fiber _ _).2 ⟨root k a,rfl⟩
end AdS4CFT3.HopfAffine
#print axioms AdS4CFT3.HopfAffine.continuous_section
#print axioms AdS4CFT3.HopfAffine.action_continuous
