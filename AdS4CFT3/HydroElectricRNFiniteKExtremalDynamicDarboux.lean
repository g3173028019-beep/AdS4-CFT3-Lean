import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialHigherRegular
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticPartner
import AdS4CFT3.HydroElectricRNFiniteKPolarComponentShearConstraint
/-!
# Genuine axial-to-polar Darboux transform in extremal EF chart

The intertwiner must transform the actual EF derivative,
not only the formal Schwarzschild equation. The regular
EF maps are Yp=(b+S+s)Y−fY' and
Dp=(b+S−s)Y'+(S'−V)Y. The exact potential factorization
and its actual radial derivative imply the polar equation
without dividing by s±b. Continuous endpoint values and
the exact Robin source map are obtained directly.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremalAxial

def Sp2 (K c u:ℝ):ℝ:=
  c*fppRN 3 u/denom K c u-2*c^2*fp 3 u/(denom K c u)^2+
    2*c^3*f 3 u/(denom K c u)^3

lemma actual_Sp_derivative {K c u:ℝ} (h:denom K c u≠0):
    HasDerivAt (Sp 3 K c) (Sp2 K c u) u:=by
  have F:=fp_is_deriv 3 u
  have G:=fppRN_deriv 3 u
  have D:=denomD K c u
  have W:=(((G.const_mul c).fun_div D h).fun_sub
    ((F.const_mul (c^2)).fun_div (D.fun_pow 2) (pow_ne_zero 2 h)))
  apply W.congr_deriv
  unfold Sp2
  field_simp [h] <;>ring

lemma actual_V_derivative (K c u:ℝ):HasDerivAt (V 3 K c) (-c+24*u) u:=by
  have X:=hasDerivAt_id' u
  unfold V
  convert (((X.const_mul c).const_sub K).fun_add ((X.fun_pow 2).const_mul 12)) using 1 <;>ring

lemma actual_partner_potential_difference {K c u:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (U:u∈Ioo 0 1):potential 3 K c u=V 3 K c u-2*Sp 3 K c u:=by
  have ⟨L,R⟩:=partner_complex_factorization K0 rt ⟨U.1.le,U.2.le⟩
  have F:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have E:(potential 3 K c u:ℂ)=(V 3 K c u:ℂ)-2*(Sp 3 K c u:ℂ):=by
    apply (mul_right_inj' F).mp
    linear_combination (norm:=ring) R-L
  exact_mod_cast E

lemma actual_partner_factorization_D {K c u:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (U:u∈Ioo 0 1):
    fp 3 u*V 3 K c u+f 3 u*(-c+24*u)=
      2*(b K c+S 3 K c u)*Sp 3 K c u+fp 3 u*Sp 3 K c u+f 3 u*Sp2 K c u:=by
  have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
  have h:denom K c u≠0:=(d.1.trans_le d.2).ne'
  have W:=((SD (a:=3) h).const_add (b K c))
  have F:=fp_is_deriv 3 u
  have G:=actual_Sp_derivative h
  have L:=F.fun_mul (actual_V_derivative K c u)
  have R:=((W.fun_pow 2).sub_const ((b K c)^2)).fun_add (F.fun_mul G)
  have E:(fun v=>f 3 v*V 3 K c v)=ᶠ[𝓝 u]
      (fun v=>(b K c+S 3 K c v)^2-(b K c)^2+f 3 v*Sp 3 K c v):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨V.1.le,V.2.le⟩
    exact (partner_factorization rt (extremal_root_nonzero K0 rt) (d.1.trans_le d.2).ne').1
  have H:=(L.congr_of_eventuallyEq E.symm).unique R
  linear_combination (norm:=ring) H

def EFPartnerY (K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (staticW K c u+s)*Y u-(f 3 u:ℂ)*D u
def EFPartnerD (K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (staticW K c u-s)*D u+((Sp 3 K c u:ℂ)-(V 3 K c u:ℂ))*Y u
def EFPartnerDD (K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (Z:ℂ) (u:ℝ):ℂ:=
  (staticW K c u-s)*Z+
    (2*(Sp 3 K c u:ℂ)-(V 3 K c u:ℂ))*D u+
      ((Sp2 K c u:ℂ)-(-(c:ℂ)+24*(u:ℂ)))*Y u

lemma EFPartnerY_actual_derivative {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:RegularEF 3 K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (EFPartnerY K c s Y D) (EFPartnerD K c s Y D u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
  have h:denom K c u≠0:=(d.1.trans_le d.2).ne'
  have W:=staticWD h
  apply ((((W.add_const s).fun_mul P).fun_sub ((fp_is_deriv 3 u).ofReal_comp.fun_mul Q))).congr_deriv
  unfold EFPartnerD
  linear_combination (norm:=ring) -E

lemma EFPartnerD_actual_derivative {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) {u:ℝ} (U:u∈Ioo 0 1)
    {Z:ℂ} (P:HasDerivAt Y (D u) u) (Q:HasDerivAt D Z u):
    HasDerivAt (EFPartnerD K c s Y D) (EFPartnerDD K c s Y D Z u) u:=by
  have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩
  have h:denom K c u≠0:=(d.1.trans_le d.2).ne'
  have W:=staticWD h
  have P1:=((actual_Sp_derivative h).ofReal_comp.fun_sub (actual_V_derivative K c u).ofReal_comp)
  apply (((W.sub_const s).fun_mul Q).fun_add (P1.fun_mul P)).congr_deriv
  unfold EFPartnerDD
  push_cast
  ring

lemma EFPartner_equation {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) {u:ℝ} (U:u∈Ioo 0 1)
    {Z:ℂ} (E:(f 3 u:ℂ)*Z+((fp 3 u:ℂ)-2*s)*D u-(V 3 K c u:ℂ)*Y u=0):
    (f 3 u:ℂ)*EFPartnerDD K c s Y D Z u+((fp 3 u:ℂ)-2*s)*EFPartnerD K c s Y D u-
      (potential 3 K c u:ℂ)*EFPartnerY K c s Y D u=0:=by
  have P:(potential 3 K c u:ℂ)=(V 3 K c u:ℂ)-2*(Sp 3 K c u:ℂ):=by
    exact_mod_cast actual_partner_potential_difference K0 rt U
  have W:(fp 3 u:ℂ)*(V 3 K c u:ℂ)+(f 3 u:ℂ)*(-(c:ℂ)+24*(u:ℂ))=
      2*staticW K c u*(Sp 3 K c u:ℂ)+(fp 3 u:ℂ)*(Sp 3 K c u:ℂ)+(f 3 u:ℂ)*(Sp2 K c u:ℂ):=by
    unfold staticW
    exact_mod_cast actual_partner_factorization_D K0 rt U
  unfold EFPartnerDD EFPartnerD EFPartnerY
  rw [P]
  linear_combination (norm:=ring) (staticW K c u-s)*E-Y u*W

theorem actual_extremal_dynamic_partner {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:RegularEF 3 K c s Y D):
    Regular 3 K c s (EFPartnerY K c s Y D) (EFPartnerD K c s Y D):=by
  have WC:ContinuousOn (staticW K c) (Icc 0 1):=by
    intro u U
    have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
    exact (staticWD (d.1.trans_le d.2).ne').continuousAt.continuousWithinAt
  have SC:ContinuousOn (fun u:ℝ=>(Sp 3 K c u:ℂ)) (Icc 0 1):=by
    intro u U
    have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
    exact (actual_Sp_derivative (d.1.trans_le d.2).ne').ofReal_comp.continuousAt.continuousWithinAt
  have VC:ContinuousOn (fun u:ℝ=>(V 3 K c u:ℂ)) (Icc 0 1):=
    fun u _=>(actual_V_derivative K c u).ofReal_comp.continuousAt.continuousWithinAt
  have FC:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  refine ⟨((WC.add continuousOn_const).mul A.fieldC).sub (FC.mul A.slopeC),
    ((WC.sub continuousOn_const).mul A.slopeC).add ((SC.sub VC).mul A.fieldC),?_⟩
  intro u U
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  exact ⟨EFPartnerDD K c s Y D Z u,EFPartnerY_actual_derivative K0 rt A U,
    EFPartnerD_actual_derivative K0 rt U P Q,EFPartner_equation K0 rt U E⟩

lemma actual_EFPartner_UV {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) (s:ℂ) (Y D:ℝ→ℂ):
    EFPartnerY K c s Y D 0=((b K c:ℂ)+(c/K:ℝ)+s)*Y 0-D 0∧
    robin K c s (EFPartnerY K c s Y D) (EFPartnerD K c s Y D)=
      (b K c:ℂ)*(D 0-((c/K:ℝ)+s)*Y 0)-s^2*Y 0:=by
  have n:K≠0:=K0.ne'
  have C:c≠0:=extremal_root_nonzero K0 rt
  have q:(2:ℂ)*(c:ℂ)*(b K c:ℂ)=(K:ℂ)^2:=by exact_mod_cast b_identity (K:=K) C
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr n
  constructor
  · unfold EFPartnerY staticW
    rw [uv_shift 3 K c n]
    norm_num [f]
  · unfold robin EFPartnerY EFPartnerD staticW
    rw [uv_shift 3 K c n]
    norm_num [f,fp,Sp,V,denom]
    push_cast
    field_simp [k0]
    linear_combination (norm:=ring) (K:ℂ)*Y 0*q

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
