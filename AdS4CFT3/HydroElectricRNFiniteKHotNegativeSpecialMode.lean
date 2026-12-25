import AdS4CFT3.HydroElectricRNFiniteKHotDarbouxGreenIdentity
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinal
/-!
# Exact physical hot negative-root algebraically special axial mode

For c=c₋<0 the positive causal special frequency is s=−b.
The actual regular axial unit-source solution is explicitly
Y(u)=(K+c u)/K with constant slope c/K, by the genuine
charged potential identity. Its canonical Dirichlet readout
is c/K+b. The forward EF intertwiner vanishes identically
at that point: both partner numerator and source are zero,
not a physical polar pole. The true polar Robin solution
instead exists independently and remains holomorphic there.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
open Polar

def specialAxialY (K c:ℝ) (u:ℝ):ℂ:=((K:ℂ)+(c:ℂ)*(u:ℂ))/(K:ℂ)
def specialAxialD (K c:ℝ) (_:ℝ):ℂ:=(c:ℂ)/(K:ℂ)

lemma special_axial_field_deriv (K c u:ℝ):
    HasDerivAt (specialAxialY K c) (specialAxialD K c u) u:=by
  unfold specialAxialY specialAxialD
  have X:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  simpa only [mul_one] using (((X.const_mul (c:ℂ)).const_add (K:ℂ)).div_const (K:ℂ))

theorem actual_special_axial_regular {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (rt:rootEq a K c):
    RegularEF a K c (-(b K c:ℂ)) (specialAxialY K c) (specialAxialD K c):=by
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  refine ⟨fun u _=>(special_axial_field_deriv K c u).continuousAt.continuousWithinAt,continuousOn_const,?_⟩
  intro u U
  have d:=denom_positive ha.le hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have E:((V a K c u:ℂ))*((denom K c u:ℂ))=(K:ℂ)^2+(c:ℂ)*(fp a u:ℂ):=by
    have H:=axial_identity rt (d.1.trans_le d.2).ne'
    exact_mod_cast ((eq_div_iff (d.1.trans_le d.2).ne').mp H)
  have B:(2:ℂ)*(c:ℂ)*(b K c:ℂ)=(K:ℂ)^2:=by
    exact_mod_cast b_identity (K:=K) (root_nonzero ha K0 rt)
  refine ⟨0,special_axial_field_deriv K c u,hasDerivAt_const u _,?_⟩
  unfold specialAxialY specialAxialD
  unfold denom at E
  push_cast at E
  field_simp [k0]
  linear_combination (norm:=ring) -E+B

theorem actual_hot_negative_special_green {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K):
    let c:=rootM a K
    let s:=-(b K c:ℂ)
    FiniteKStability.greenCurve a K c ha.le hot s=(c/K:ℝ)+(b K c:ℂ):=by
  let c:=rootM a K
  let s:=-(b K c:ℂ)
  have cneg:c<0:=(root_signs ha K0).2
  have bn:b K c<0:=by unfold b;exact div_neg_of_pos_of_neg (sq_pos_of_pos K0) (by linarith)
  have S:s∈closedRight:=by change 0≤(-(b K c:ℂ)).re;rw [neg_re,ofReal_re];linarith
  have A:=actual_special_axial_regular ha hot K0 (roots ha.le K0.le).2
  have Y0:specialAxialY K c 0=1:=by
    unfold specialAxialY
    simp [ofReal_ne_zero.mpr K0.ne']
  have G:=physical_response ha.le hot K0 (roots ha.le K0.le).2 S _ _ A
  rw [Y0,one_mul] at G
  have E:FiniteKStability.greenCurve a K c ha.le hot s=FiniteKStability.response (K:=K) (c:=c) ha.le hot S:=
    actual_green ha.le hot K0 (roots ha.le K0.le).2 S
  rw [E,←G]
  unfold canonical specialAxialD s
  rw [Y0,mul_one]
  push_cast
  ring

lemma actual_negative_special_partner_zero {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {u:ℝ} (U:u∈Icc 0 1):
    let c:=rootM a K
    partnerY a K c (-(b K c:ℂ)) (specialAxialY K c) (specialAxialD K c) u=0:=by
  let c:=rootM a K
  have d:=denom_positive ha.le hot.le K0 (roots ha.le K0.le).2 U
  have dn:(denom K c u:ℂ)≠0:=ofReal_ne_zero.mpr (d.1.trans_le d.2).ne'
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  unfold partnerY W specialAxialY specialAxialD
  unfold S
  push_cast
  field_simp [dn,k0]
  unfold denom
  push_cast
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
