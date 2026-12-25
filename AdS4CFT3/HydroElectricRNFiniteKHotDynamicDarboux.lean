import AdS4CFT3.HydroElectricRNFiniteKHotDarbouxFactorDerivative
import AdS4CFT3.HydroElectricRNFiniteKPolarGlobalRobin
/-!
# Genuine hot EF axial-to-polar partner for every causal complex frequency

Generalize the actual extremal first-order intertwiner to
every strictly positive nonextremal charge. Both true EF
radial derivatives and endpoint regularity are maintained.
The algebra does not divide by either algebraically
special factor s±b, and therefore is valid even there.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
open Polar

def W (a K c u:ℝ):ℂ:=(b K c+S a K c u:ℝ)
lemma W_deriv {a K c u:ℝ} (d:denom K c u≠0):
    HasDerivAt (W a K c) (Sp a K c u:ℂ) u:=by
  unfold W
  exact ((SD (a:=a) d).const_add (b K c)).ofReal_comp

def partnerY (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (W a K c u+s)*Y u-(f a u:ℂ)*D u
def partnerD (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (W a K c u-s)*D u+((Sp a K c u:ℂ)-(V a K c u:ℂ))*Y u
def partnerDD (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (Z:ℂ) (u:ℝ):ℂ:=
  (W a K c u-s)*Z+(2*(Sp a K c u:ℂ)-(V a K c u:ℂ))*D u+
    ((Sp2 a K c u:ℂ)-(-(c:ℂ)+8*(a:ℂ)*(u:ℂ)))*Y u

lemma partnerY_actual_derivative {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (partnerY a K c s Y D) (partnerD a K c s Y D u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  have d:=denom_positive ha.le hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have WD:=W_deriv (a:=a) (d.1.trans_le d.2).ne'
  apply ((((WD.add_const s).fun_mul P).fun_sub ((fp_is_deriv a u).ofReal_comp.fun_mul Q))).congr_deriv
  unfold partnerD
  linear_combination (norm:=ring) -E

lemma partnerD_actual_derivative {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    {s:ℂ} {Y D:ℝ→ℂ} {u:ℝ} (U:u∈Ioo 0 1) {Z:ℂ}
    (P:HasDerivAt Y (D u) u) (Q:HasDerivAt D Z u):
    HasDerivAt (partnerD a K c s Y D) (partnerDD a K c s Y D Z u) u:=by
  have d:=denom_positive ha.le hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have h:denom K c u≠0:=(d.1.trans_le d.2).ne'
  have WD:=W_deriv (a:=a) h
  have P1:=((Sp_deriv (a:=a) h).ofReal_comp.fun_sub (axial_potential_deriv a K c u).ofReal_comp)
  apply (((WD.sub_const s).fun_mul Q).fun_add (P1.fun_mul P)).congr_deriv
  unfold partnerDD
  push_cast
  ring

lemma partner_equation {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    {s:ℂ} {Y D:ℝ→ℂ} {u:ℝ} (U:u∈Ioo 0 1) {Z:ℂ}
    (E:(f a u:ℂ)*Z+((fp a u:ℂ)-2*s)*D u-(V a K c u:ℂ)*Y u=0):
    (f a u:ℂ)*partnerDD a K c s Y D Z u+((fp a u:ℂ)-2*s)*partnerD a K c s Y D u-
      (potential a K c u:ℂ)*partnerY a K c s Y D u=0:=by
  have P:(potential a K c u:ℂ)=(V a K c u:ℂ)-2*(Sp a K c u:ℂ):=by
    exact_mod_cast partner_potential_difference ha hot K0 rt U
  have Q:(fp a u:ℂ)*(V a K c u:ℂ)+(f a u:ℂ)*(-(c:ℂ)+8*(a:ℂ)*(u:ℂ))=
      2*W a K c u*(Sp a K c u:ℂ)+(fp a u:ℂ)*(Sp a K c u:ℂ)+(f a u:ℂ)*(Sp2 a K c u:ℂ):=by
    unfold W
    exact_mod_cast partner_factor_D ha hot K0 rt U
  unfold partnerDD partnerD partnerY
  rw [P]
  linear_combination (norm:=ring) (W a K c u-s)*E-Y u*Q

theorem actual_hot_dynamic_partner {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a K c s Y D):
    Polar.Regular a K c s (partnerY a K c s Y D) (partnerD a K c s Y D):=by
  have WC:ContinuousOn (W a K c) (Icc 0 1):=by
    intro u U
    have d:=denom_positive ha.le hot.le K0 rt U
    exact (W_deriv (a:=a) (d.1.trans_le d.2).ne').continuousAt.continuousWithinAt
  have SC:ContinuousOn (fun u:ℝ=>(Sp a K c u:ℂ)) (Icc 0 1):=by
    intro u U
    have d:=denom_positive ha.le hot.le K0 rt U
    exact (Sp_deriv (a:=a) (d.1.trans_le d.2).ne').ofReal_comp.continuousAt.continuousWithinAt
  have VC:ContinuousOn (fun u:ℝ=>(V a K c u:ℂ)) (Icc 0 1):=
    fun u _=>(axial_potential_deriv a K c u).ofReal_comp.continuousAt.continuousWithinAt
  have FC:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  refine ⟨((WC.add continuousOn_const).mul A.fieldC).sub (FC.mul A.slopeC),
    ((WC.sub continuousOn_const).mul A.slopeC).add ((SC.sub VC).mul A.fieldC),?_⟩
  intro u U
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  exact ⟨partnerDD a K c s Y D Z u,partnerY_actual_derivative ha hot K0 rt A U,
    partnerD_actual_derivative ha hot K0 rt U P Q,partner_equation ha hot K0 rt U E⟩

lemma actual_partner_UV {a K c:ℝ} (ha:0<a) (K0:0<K) (rt:rootEq a K c) (s:ℂ) (Y D:ℝ→ℂ):
    partnerY a K c s Y D 0=((b K c:ℂ)+(c/K:ℝ)+s)*Y 0-D 0∧
    robin K c s (partnerY a K c s Y D) (partnerD a K c s Y D)=
      (b K c:ℂ)*(D 0-((c/K:ℝ)+s)*Y 0)-s^2*Y 0:=by
  have n:K≠0:=K0.ne'
  have q:(2:ℂ)*(c:ℂ)*(b K c:ℂ)=(K:ℂ)^2:=by exact_mod_cast b_identity (K:=K) (root_nonzero ha K0 rt)
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr n
  constructor
  · unfold partnerY W
    rw [uv_shift a K c n]
    norm_num [f] <;>push_cast
  · unfold robin partnerY partnerD W
    rw [uv_shift a K c n]
    norm_num [f,fp,Sp,V,denom]
    push_cast
    field_simp [k0]
    linear_combination (norm:=ring) (K:ℂ)*Y 0*q

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
