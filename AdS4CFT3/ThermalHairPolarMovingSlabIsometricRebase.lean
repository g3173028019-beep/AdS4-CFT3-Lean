import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic

/-! # Exact moving-distance rebase of the compact physical horizon slab

The actual original horizon proof lives on the varying
absolute slab [R,R+a]. A translation transports it
without changing the sup norm to [0,a], where joint
parameter continuity of the actual profiles and bounded
normal operators is well-typed. No resampling or physical
approximation enters this change of radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Complex
open scoped Topology

def movingSlabHomeomorph (R a:ℝ):Icc (0:ℝ) a≃ₜIcc R (R+a) where
  toFun t:=⟨R+t.val,by rcases t.property with ⟨h,k⟩;exact ⟨by linarith,by linarith⟩⟩
  invFun r:=⟨r.val-R,by rcases r.property with ⟨h,k⟩;exact ⟨by linarith,by linarith⟩⟩
  left_inv t:=by apply Subtype.ext;dsimp;ring
  right_inv r:=by apply Subtype.ext;dsimp;ring
  continuous_toFun:=(continuous_const.add continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.sub continuous_const).subtype_mk _

def movingSlabPullback (R a:ℝ) (f:C(Icc R (R+a),ℂ)):C(Icc (0:ℝ) a,ℂ):=
  f.comp (movingSlabHomeomorph R a).toContinuousMap

def movingSlabPushforward (R a:ℝ) (f:C(Icc (0:ℝ) a,ℂ)):C(Icc R (R+a),ℂ):=
  f.comp (movingSlabHomeomorph R a).symm.toContinuousMap

theorem movingSlabPullback_norm (R a:ℝ) (f:C(Icc R (R+a),ℂ)):
    ‖movingSlabPullback R a f‖=‖f‖:=by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    exact f.norm_coe_le_norm _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro r
    let t:=(movingSlabHomeomorph R a).symm r
    have K:‖movingSlabPullback R a f t‖≤‖movingSlabPullback R a f‖:=
      (movingSlabPullback R a f).norm_coe_le_norm t
    simpa [movingSlabPullback,t] using K

theorem movingSlabPullback_pushforward (R a:ℝ) (f:C(Icc (0:ℝ) a,ℂ)):
    movingSlabPullback R a (movingSlabPushforward R a f)=f:=by
  ext t
  simp [movingSlabPullback,movingSlabPushforward]

theorem movingSlabPushforward_pullback (R a:ℝ) (f:C(Icc R (R+a),ℂ)):
    movingSlabPushforward R a (movingSlabPullback R a f)=f:=by
  ext t
  simp [movingSlabPullback,movingSlabPushforward]

#print axioms movingSlabPullback_norm
end AdS4CFT3.Scalar.Thermal.Polar.Frequency

