import AdS4CFT3.HydroElectricRNVectorBulkJets
import AdS4CFT3.HydroElectricRNRadialMatterWard
/-!
# General forced charge-transport vector: independent metric equations

Retain an arbitrary density gradient ν, mass/pressure gradient p,
fluid acceleration A, and applied electric field E. The locally
diagonal radial chart splits the EF vector equation into time and radial
mixed projections. The combination Eᵛₓ=Eᵗₓ+Eʳₓ/U eliminates the ideal
constraint instead of silently assuming it. Tensor and scalar gradients
are absent at the center of this vector patch.
-/
noncomputable section
set_option maxHeartbeats 840000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci Constraint

def boundary (p ν A:ℝ):Data:=
  ⟨fun i=>if i=2 then p else 0,fun i=>if i=2 then ν else 0,
   fun i j=>if i=1 ∧ j=2 then A else 0⟩

def corrected (r U P n p ν A H K L:ℝ):Off.H:=
  let b:=promoted r U P n (boundary p ν A)
  ⟨fun a i j=>b.d a i j+(if a=0 ∧ Bulk.tx i j then K-2*H/r else 0),
   fun a c i j=>b.dd a c i j+(if a=0 ∧ c=0 ∧ Bulk.tx i j then L-2*H/r^2 else 0)⟩

theorem mixed_curvature {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n p ν A H K L:ℝ):
    let g:=Base.metric r U P B;let h:=corrected r U P n p ν A H K L
    inv g 1*Off.linearRicci g h 1 2=(L-2*H/r^2)/2+A*P/(2*U)+(p*r-n*ν)/(2*r^3*U) ∧
    inv g 0*Off.linearRicci g h 0 2=
      -(P*A*r^3-2*U*A*r^2+p*r-n*ν)/(2*r^3) := by
  constructor <;>
    norm_num [Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
      di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,corrected,boundary,Bulk.tx,promoted,pulled,coefficient,Constraint.slope,
      shift,shiftSlope,dt,dtSlope,velocity,Source.tilt,Source.tiltSlope,Fin.sum_univ_four] <;>
    field_simp [rn,un] <;>ring

def electric (r n ν A E:ℝ):ℝ:=(n*A+ν)/r-E

def em (r U n ν A E b e:ℝ) (i j:I):ℝ:=
  let f (k l:I):ℝ:=if k=0 ∧ l=1 then n/r^2 else
    if k=0 ∧ l=2 then e*(b+electric r n ν A E/U) else
    if k=1 ∧ l=2 then e*electric r n ν A E else 0
  f i j-f j i

def emProjection (r U P B n ν A E b:ℝ) (i:I) (e:ℝ):ℝ:=
  let g:=Base.metric r U P B;let f:=em r U n ν A E b e
  ∑k,inv g i*inv g k*f i k*f 2 k/2

theorem mixed_maxwell {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n ν A E b e:ℝ):
    emProjection r U P B n ν A E b 1 e=e*(-n/(2*r^2)*(b+electric r n ν A E/U)) ∧
    emProjection r U P B n ν A E b 0 e=e*(n/(2*r^2)*electric r n ν A E) := by
  constructor <;>norm_num [emProjection,em,inv,Base.metric,radial,Fin.sum_univ_four] <;>
    field_simp [rn,un] <;>ring

def projection (r U P B n p ν A E H K L b:ℝ) (i:I) (e:ℝ):ℝ:=
  let g:=Base.metric r U P B;let h:=corrected r U P n p ν A H K L
  inv g i*Off.ricci g h e i 2-emProjection r U P B n ν A E b i e

theorem projected_derivatives {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n p ν A E H K L b:ℝ):
    let F:=projection r U P B n p ν A E H K L b
    HasDerivAt (fun e=>F 1 e+F 0 e/U) ((r^2*L-2*H+n*b+2*r*A)/(2*r^2)) 0 ∧
    HasDerivAt (F 0) (-(A*(r*P-2*U)*r^2+p*r+n^2*A-n*E*r)/(2*r^3)) 0 := by
  let g:=Base.metric r U P B;let h:=corrected r U P n p ν A H K L
  let c₁:= -n/(2*r^2)*(b+electric r n ν A E/U)
  let c₀:=n/(2*r^2)*electric r n ν A E
  have M₁:HasDerivAt (emProjection r U P B n ν A E b 1) c₁ 0:=by
    have z:HasDerivAt (fun e:ℝ=>e*c₁) c₁ 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const c₁
    apply z.congr_of_eventuallyEq;filter_upwards with e;exact (mixed_maxwell rn un P B n ν A E b e).1
  have M₀:HasDerivAt (emProjection r U P B n ν A E b 0) c₀ 0:=by
    have z:HasDerivAt (fun e:ℝ=>e*c₀) c₀ 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const c₀
    apply z.congr_of_eventuallyEq;filter_upwards with e;exact (mixed_maxwell rn un P B n ν A E b e).2
  obtain ⟨Ct,Cr⟩:=mixed_curvature rn un P B n p ν A H K L
  have D₁:=((Off.actual_offdiagonal g h 1 2).const_mul (inv g 1)).fun_sub M₁
  have D₀:=((Off.actual_offdiagonal g h 0 2).const_mul (inv g 0)).fun_sub M₀
  constructor
  · apply (D₁.fun_add (D₀.div_const U)).congr_deriv
    unfold g h c₁ c₀;rw [Ct,Cr];unfold electric;field_simp [rn,un] <;>ring
  · apply D₀.congr_deriv;unfold g h c₀;rw [Cr];unfold electric;field_simp [rn,un] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
