import AdS4CFT3.D4FluxRealSphereRotationalGreen
import AdS4CFT3.D4FluxFockHermitianClifford
import AdS4CFT3.D4FluxOrdinarySphereContinuousCore

/-! # Green symmetry of the actual ordinary angular Dirac

A smooth rotation jet is represented by its uniform Banach
derivative for every genuine round-sphere rotation. This concrete
condition is sufficient to differentiate the invariant L² pairing.
The orbital generator is skew, and each constant Clifford bivector
is skew as well; their commuting product is symmetric.
The full ordinary angular Dirac therefore has Green symmetry,
without assuming self-adjointness or a prior complete eigenbasis.
The diagonal rotation jet is explicitly zero, as it is for any
differentiable field along the identity rotation. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinarySpinorGreen
open D4FluxOrdinarySphereContinuousCore (Fun)
open D4FluxRealSphereRotationalGreen (pull green_rotation)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxEightCliffordChiralRealization (Ket roots phase flip)
open D4FluxChiralRaritaTwoFormRank (Axis)
open scoped InnerProductSpace

abbrev Orbit:=Axis→Axis→Fun
structure HasOrbit (f:Fun) (J:Orbit):Prop where
  derivative:∀i j c b,HasDerivAt (fun t=>pull i j t (f c b)) (J i j c b) 0
  diagonal:∀i,J i i=0
def gammaC (i:Axis):Fun→ₗ[ℂ] Fun where
  toFun f c b:=roots (phase c i b) • f (!c) (flip i b)
  map_add' f g:=by funext c b;simp [smul_add]
  map_smul' r f:=by funext c b;exact smul_comm (roots (phase c i b)) r (f (!c) (flip i b))
def gammaOrbit (i:Axis) (J:Orbit):Orbit:=fun a b=>gammaC i (J a b)
theorem gamma_orbit (i:Axis) {f:Fun} {J:Orbit} (H:HasOrbit f J):
    HasOrbit (gammaC i f) (gammaOrbit i J):=by
  constructor
  · intro a b c s
    have E:=(H.derivative a b (!c) (flip i s)).const_smul (roots (phase c i s))
    have Q:(fun t=>pull a b t (gammaC i f c s))=
      fun t=>roots (phase c i s) • pull a b t (f (!c) (flip i s)):=by
      funext t;ext n;rfl
    rw [Q]
    exact E
  · intro j
    simp [gammaOrbit,H.diagonal]
def array:Fun→ₗ[ℂ] (D4FluxFockHermitianClifford.State→HilbScalar) where
  toFun f s:=embed (f s.1 s.2)
  map_add' f h:=by funext s;simp
  map_smul' r f:=by funext s;simp
def pair (f g:Fun):ℂ:=D4FluxFockHermitianClifford.pair (array f) (array g)
theorem array_gamma (i:Axis) (f:Fun):
    array (gammaC i f)=D4FluxFockHermitianClifford.gamma i (array f):=by
  funext s
  change embed (roots (phase s.1 i s.2) • f (!s.1) (flip i s.2))=
    roots (phase s.1 i s.2) • embed (f (!s.1) (flip i s.2))
  rw [map_smul]
theorem gamma_skew (i j:Axis) (h:i≠j) (f g:Fun):
    pair (gammaC i (gammaC j f)) g= -pair f (gammaC i (gammaC j g)):=by
  simp only [pair,array_gamma]
  exact D4FluxFockHermitianClifford.bivector_skew i j h (array f) (array g)
theorem pair_def (f g:Fun):
    pair f g=∑s:D4FluxFockHermitianClifford.State,
      D4FluxRealSphereRotationalGreen.pair (f s.1 s.2) (g s.1 s.2):=rfl
theorem orbit_skew {f g:Fun} {J K:Orbit} (hf:HasOrbit f J) (hg:HasOrbit g K) (i j:Axis):
    pair (J i j) g+pair f (K i j)=0:=by
  simp only [pair_def,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro s _
  exact green_rotation i j _ _ _ _ (hf.derivative i j s.1 s.2) (hg.derivative i j s.1 s.2)
theorem bivector_rotation_green {f g:Fun} {J K:Orbit}
    (hf:HasOrbit f J) (hg:HasOrbit g K) (i j:Axis):
    pair (gammaC i (gammaC j (J i j))) g=pair f (gammaC i (gammaC j (K i j))) :=by
  by_cases H:i=j
  · subst j;simp [hf.diagonal,hg.diagonal,pair,D4FluxFockHermitianClifford.pair]
  · rw [gamma_skew i j H]
    have E:=orbit_skew hf (gamma_orbit i (gamma_orbit j hg)) i j
    change pair (J i j) (gammaC i (gammaC j g))+
      pair f (gammaC i (gammaC j (K i j)))=0 at E
    exact (eq_neg_iff_add_eq_zero.mpr (by rw [add_comm];exact E)).symm

def angular (f:Fun) (J:Orbit):Fun:=
  (1/2:ℂ) • (∑i:Axis,∑j:Axis,gammaC i (gammaC j (J i j)))-(7/2:ℂ) • f

theorem pair_smul_left (r:ℂ) (f g:Fun):pair (r • f) g=star r * pair f g:=by
  simp only [pair,map_smul,D4FluxFockHermitianClifford.pair,Pi.smul_apply,inner_smul_left,Finset.mul_sum]
  rfl
theorem pair_smul_right (r:ℂ) (f g:Fun):pair f (r • g)=r * pair f g:=by
  simp only [pair,map_smul,D4FluxFockHermitianClifford.pair,Pi.smul_apply,inner_smul_right,Finset.mul_sum]
theorem pair_sub_left (f h g:Fun):pair (f-h) g=pair f g-pair h g:=by
  simp only [pair,map_sub,D4FluxFockHermitianClifford.pair,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib]
theorem pair_sub_right (f g k:Fun):pair f (g-k)=pair f g-pair f k:=by
  simp only [pair,map_sub,D4FluxFockHermitianClifford.pair,Pi.sub_apply,inner_sub_right,Finset.sum_sub_distrib]
theorem pair_sum_left {I:Type*} [Fintype I] (f:I→Fun) (g:Fun):
    pair (∑i,f i) g=∑i,pair (f i) g:=by
  simp only [pair,map_sum,D4FluxFockHermitianClifford.pair,Finset.sum_apply,sum_inner]
  exact Finset.sum_comm
theorem pair_sum_right {I:Type*} [Fintype I] (f:Fun) (g:I→Fun):
    pair f (∑i,g i)=∑i,pair f (g i):=by
  simp only [pair,map_sum,D4FluxFockHermitianClifford.pair,Finset.sum_apply,inner_sum]
  exact Finset.sum_comm
theorem ordinary_green {f g:Fun} {J K:Orbit} (hf:HasOrbit f J) (hg:HasOrbit g K):
    pair (angular f J) g=pair f (angular g K):=by
  simp only [angular,pair_sub_left,pair_sub_right,pair_smul_left,pair_smul_right,pair_sum_left,pair_sum_right,
    bivector_rotation_green hf hg]
  norm_num
end D4FluxOrdinarySpinorGreen
#print axioms AdS4CFT3.D4FluxOrdinarySpinorGreen.ordinary_green
