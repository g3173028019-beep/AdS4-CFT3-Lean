import AdS4CFT3.AnnularRTCoaxialCircles
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Extending the boundary circle map to a hyperbolic bulk isometry

The map X↦e₁+(v−u)(X−v e₁)/|X−v e₁|² preserves the Poincaré
metric on the upper half-space, not just its boundary conformal angles.
The proof differentiates the coordinates on arbitrary curves and checks
the pullback bilinear form in every pair of tangent directions. Hence it
is legitimate to compare vacuum RT annuli to separated round disks.
-/
noncomputable section
open Real
namespace AdS4CFT3.AnnularRT

structure UpperCoord where
  x : ℝ
  y : ℝ
  z : ℝ
  deriving DecidableEq

def dot3 (p q : UpperCoord) := p.x*q.x+p.y*q.y+p.z*q.z
def norm3 (p : UpperCoord) := dot3 p p
def centered3 (c : ℝ) (p : UpperCoord) : UpperCoord := ⟨p.x-c,p.y,p.z⟩
def bulkMap (u v : ℝ) (p : UpperCoord) : UpperCoord :=
  let h:=centered3 v p; let k:=v-u; let D:=norm3 h
  ⟨1+k*h.x/D,k*h.y/D,k*h.z/D⟩
def mappedTangent (k : ℝ) (h w : UpperCoord) : UpperCoord :=
  let D:=norm3 h; let b:=2*dot3 h w
  ⟨k*(w.x*D-h.x*b)/D^2,k*(w.y*D-h.y*b)/D^2,k*(w.z*D-h.z*b)/D^2⟩
def hyperMetric (p v w : UpperCoord) := dot3 v w/p.z^2

theorem denom_pos {p : UpperCoord} (hp : 0<p.z) (c : ℝ) : 0<norm3 (centered3 c p) := by
  change 0<(p.x-c)*(p.x-c)+p.y*p.y+p.z*p.z
  nlinarith only [sq_nonneg (p.x-c),sq_nonneg p.y,sq_pos_of_pos hp]

theorem upper_preserved {p : UpperCoord} (hp : 0<p.z) {u v : ℝ} (ord : u<v) : 0<(bulkMap u v p).z := by
  exact div_pos (mul_pos (sub_pos.mpr ord) hp) (denom_pos hp v)

theorem tangent_gram_inversion (k : ℝ) (h v w : UpperCoord) (D : norm3 h≠0) :
    dot3 (mappedTangent k h v) (mappedTangent k h w)=k^2/(norm3 h)^2*dot3 v w := by
  unfold mappedTangent dot3
  field_simp [D]; unfold norm3 dot3; ring

theorem hyperbolic_isometry {p : UpperCoord} (hp : 0<p.z) {u v : ℝ} (ord : u<v) (b c : UpperCoord) :
    hyperMetric (bulkMap u v p) (mappedTangent (v-u) (centered3 v p) b) (mappedTangent (v-u) (centered3 v p) c)=hyperMetric p b c := by
  unfold hyperMetric; rw [tangent_gram_inversion _ _ _ _ (denom_pos hp v).ne']
  change (v-u)^2/(norm3 (centered3 v p))^2*dot3 b c/((v-u)*p.z/norm3 (centered3 v p))^2=_
  field_simp [(sub_pos.mpr ord).ne',hp.ne',(denom_pos hp v).ne']

theorem map_radial_ratio (p : UpperCoord) (u v : ℝ) (D : norm3 (centered3 v p)≠0) :
    norm3 (bulkMap u v p)=norm3 (centered3 u p)/norm3 (centered3 v p) := by
  change (1+(v-u)*(p.x-v)/norm3 (centered3 v p))*(1+(v-u)*(p.x-v)/norm3 (centered3 v p))+
    ((v-u)*p.y/norm3 (centered3 v p))*((v-u)*p.y/norm3 (centered3 v p))+
    ((v-u)*p.z/norm3 (centered3 v p))*((v-u)*p.z/norm3 (centered3 v p))=_
  field_simp [D]; unfold norm3 dot3 centered3; ring

structure VelocityAt (f : ℝ→UpperCoord) (p : UpperCoord) (t : ℝ) : Prop where
  x : HasDerivAt (fun s=>(f s).x) p.x t
  y : HasDerivAt (fun s=>(f s).y) p.y t
  z : HasDerivAt (fun s=>(f s).z) p.z t

theorem derivative_bulkMap {f : ℝ→UpperCoord} {p : UpperCoord} {t : ℝ} (D : VelocityAt f p t)
    (zpos : 0<(f t).z) (u v : ℝ) :
    VelocityAt (fun s=>bulkMap u v (f s)) (mappedTangent (v-u) (centered3 v (f t)) p) t := by
  let h := centered3 v (f t)
  have dx := D.x.sub_const v
  have dD : HasDerivAt (fun s=>norm3 (centered3 v (f s))) (2*dot3 h p) t := by
    apply (((dx.fun_mul dx).fun_add (D.y.fun_mul D.y)).fun_add (D.z.fun_mul D.z)).congr_deriv
    unfold h centered3 dot3; ring
  have nz := (denom_pos zpos v).ne'
  constructor
  · apply ((((dx.const_mul (v-u)).div dD nz).const_add 1)).congr_deriv
    dsimp only [mappedTangent,centered3,h]; ring
  · apply (((D.y.const_mul (v-u)).div dD nz)).congr_deriv
    dsimp only [mappedTangent,centered3,h]; ring
  · apply (((D.z.const_mul (v-u)).div dD nz)).congr_deriv
    dsimp only [mappedTangent,centered3,h]; ring

#print axioms derivative_bulkMap
#print axioms hyperbolic_isometry
end AdS4CFT3.AnnularRT
