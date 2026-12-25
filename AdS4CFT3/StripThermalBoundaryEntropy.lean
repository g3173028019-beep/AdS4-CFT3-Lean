import AdS4CFT3.StripThermalPhysicalCutoff
/-! Boundary-width formulation. The thermal RT finite entropy is the
lower envelope of affine functions of physical strip width. Its sharp
slope brackets, concavity and strict strip SSA follow from the derived
global minimum and ordered turning depths. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set Filter MeasureTheory
open scoped Topology

def depth (w:ℝ):ℝ:=if h:0<w then Classical.choose (unique_turning_depth h).exists else 0
def finiteEntropy (w:ℝ):ℝ:=boundAt w (depth w)

theorem depth_spec {w:ℝ}(hw:0<w):depth w∈Ioo 0 1 ∧ width (depth w)=w:=by
  unfold depth
  rw [dif_pos hw]
  exact Classical.choose_spec (unique_turning_depth hw).exists

theorem entropy_exact {w:ℝ}(hw:0<w):finiteEntropy w=area (depth w):=by
  unfold finiteEntropy boundAt
  rw [area_width_identity (depth_spec hw).1,(depth_spec hw).2]

theorem entropy_lower_envelope {w Z:ℝ}(hw:0<w)(hz:Z∈Ioo 0 1):
    finiteEntropy w≤boundAt w Z:=
  boundDepth_min (depth_spec hw).1 hz (depth_spec hw).2

theorem depth_strict {a b:ℝ}(ha:0<a)(hb:0<b)(h:a<b):depth a<depth b:=by
  by_contra! l
  rcases eq_or_lt_of_le l with e|e
  · have eq:=congrArg width e
    rw [(depth_spec ha).2,(depth_spec hb).2] at eq
    linarith
  · have t:=width_strict (depth_spec hb).1 (depth_spec ha).1 e
    rw [(depth_spec ha).2,(depth_spec hb).2] at t
    linarith

theorem affine_difference (a b Z:ℝ):
    boundAt b Z-boundAt a Z=(b-a)/Z^2:=by
  unfold boundAt;ring

theorem slope_bracket {a b:ℝ}(ha:0<a)(hb:0<b):
    (b-a)/(depth b)^2≤finiteEntropy b-finiteEntropy a ∧
      finiteEntropy b-finiteEntropy a≤(b-a)/(depth a)^2:=by
  have A:=entropy_lower_envelope ha (depth_spec hb).1
  have B:=entropy_lower_envelope hb (depth_spec ha).1
  have e1:=affine_difference a b (depth b)
  have e2:=affine_difference a b (depth a)
  unfold finiteEntropy at *
  constructor <;> linarith

theorem entropy_strict {a b:ℝ}(ha:0<a)(hb:0<b)(h:a<b):
    b-a<finiteEntropy b-finiteEntropy a:=by
  have d:depth b∈Ioo 0 1:=(depth_spec hb).1
  have D:0<(depth b)^2:=sq_pos_of_pos d.1
  have H:(depth b)^2<1:=pow_lt_one₀ d.1.le d.2 (by norm_num)
  have L:b-a<(b-a)/(depth b)^2:=by
    apply (lt_div_iff₀ D).mpr
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr H)]
  exact L.trans_le (slope_bracket ha hb).1

theorem entropy_concave : ConcaveOn ℝ (Ioi (0:ℝ)) finiteEntropy:=by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have w:0<a*x+b*y:=by
    by_cases hp:0<a
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
    · have az:a=0:=le_antisymm (not_lt.mp hp) ha
      have bo:b=1:=by linarith
      simpa [az,bo] using (show 0<y from hy)
  let Z:=depth (a*x+b*y)
  have hz:Z∈Ioo 0 1:=(depth_spec w).1
  have h1:=entropy_lower_envelope hx hz
  have h2:=entropy_lower_envelope hy hz
  change a*finiteEntropy x+b*finiteEntropy y≤finiteEntropy (a*x+b*y)
  have eq:finiteEntropy (a*x+b*y)=a*boundAt x Z+b*boundAt y Z:=by
    unfold finiteEntropy
    change boundAt (a*x+b*y) Z=_
    unfold boundAt
    calc (a*x+b*y)/Z^2+2/Z*(offset Z-1)=
      (a*x+b*y)/Z^2+(a+b)*(2/Z*(offset Z-1)):=by rw [hab,one_mul]
      _=_:=by ring
  rw [eq]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

theorem thermal_strict_ssa {a b c:ℝ}(ha:0<a)(hb:0<b)(hc:0<c):
    finiteEntropy (a+b+c)+finiteEntropy b<finiteEntropy (a+b)+finiteEntropy (b+c):=by
  have ab:0<a+b:=by positivity
  have bc:0<b+c:=by positivity
  have abc:0<a+b+c:=by positivity
  -- A strict slope separation follows by splitting at midpoint of a
  -- if the two increments overlap; use strict concavity directly via
  -- the unique minimizing depth at the interior weighted point.
  have hx:=depth_spec ab
  have hy:=depth_spec bc
  have hu:=depth_spec abc
  have hv:=depth_spec hb
  let α:ℝ:=a/(a+c)
  have an:0<α:=div_pos ha (by positivity)
  have bn:0<1-α:=by dsimp [α];apply sub_pos.mpr;apply (div_lt_one (by positivity : 0<a+c)).mpr;linarith
  have expr1:α*(a+b+c)+(1-α)*b=a+b:=by dsimp [α];field_simp [show a+c≠0 by positivity];ring
  have expr2:(1-α)*(a+b+c)+α*b=b+c:=by dsimp [α];field_simp [show a+c≠0 by positivity];ring
  have m1:=entropy_lower_envelope abc hx.1
  have m2:=entropy_lower_envelope hb hx.1
  have m3:=entropy_lower_envelope abc hy.1
  have m4:=entropy_lower_envelope hb hy.1
  have A:finiteEntropy (a+b)=α*boundAt (a+b+c) (depth (a+b))+(1-α)*boundAt b (depth (a+b)):=by
    let z:=depth (a+b)
    change boundAt (a+b) z=α*boundAt (a+b+c) z+(1-α)*boundAt b z
    calc boundAt (a+b) z=boundAt (α*(a+b+c)+(1-α)*b) z:=congrArg (fun w=>boundAt w z) expr1.symm
      _=_:=by unfold boundAt;ring
  have B:finiteEntropy (b+c)=(1-α)*boundAt (a+b+c) (depth (b+c))+α*boundAt b (depth (b+c)):=by
    let z:=depth (b+c)
    change boundAt (b+c) z=(1-α)*boundAt (a+b+c) z+α*boundAt b z
    calc boundAt (b+c) z=boundAt ((1-α)*(a+b+c)+α*b) z:=congrArg (fun w=>boundAt w z) expr2.symm
      _=_:=by unfold boundAt;ring
  have strict:finiteEntropy b<boundAt b (depth (a+b)):=by
    have dp:=depth_strict hb ab (by linarith)
    have M:StrictMonoOn (boundAt b) (Icc (depth b) (depth (a+b))):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro t ht
        have t0:t∈Ioo 0 1:=⟨hv.1.1.trans_le ht.1,ht.2.trans_lt hx.1.2⟩
        exact (bound_derivative t0 b).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have t0:t∈Ioo 0 1:=⟨hv.1.1.trans ht.1,ht.2.trans hx.1.2⟩
        rw [(bound_derivative t0 b).deriv]
        have l:=width_strict hv.1 t0 ht.1
        rw [hv.2] at l
        exact div_pos (by linarith) (pow_pos t0.1 _)
    exact M ⟨le_rfl,dp.le⟩ ⟨dp.le,le_rfl⟩ dp
  have L:=add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left m1 an.le) (mul_lt_mul_of_pos_left strict bn)
  have R:=add_le_add (mul_le_mul_of_nonneg_left m3 bn.le) (mul_le_mul_of_nonneg_left m4 an.le)
  rw [←A] at L
  rw [←B] at R
  linarith

#print axioms slope_bracket
#print axioms entropy_concave
#print axioms thermal_strict_ssa
end AdS4CFT3.StripThermal
