import AdS4CFT3.HydroElectricRNFiniteKPolarDeformation
/-!
# Radial derivative of the general charged RN partner factorization

For any strictly positive nonextremal charge a, real K>0
and either exact master root, the denominator is nonzero
across the entire radial interval. Differentiate the true
charged factorization, not an abstract equality of constant
potentials. This makes the actual EF Darboux transformation
valid for the finite-temperature polar channel.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
open Polar

def fpp (a u:ℝ):ℝ:= -6*(1+a)*u+12*a*u^2
lemma fpp_deriv (a u:ℝ):HasDerivAt (fp a) (fpp a u) u:=by
  unfold fp fpp
  apply ((((hasDerivAt_id' u).fun_pow 2).const_mul (-3*(1+a))).fun_add
    (((hasDerivAt_id' u).fun_pow 3).const_mul (4*a))).congr_deriv
  ring

def Sp2 (a K c u:ℝ):ℝ:=
  c*fpp a u/denom K c u-2*c^2*fp a u/(denom K c u)^2+
    2*c^3*f a u/(denom K c u)^3

lemma Sp_deriv {a K c u:ℝ} (h:denom K c u≠0):
    HasDerivAt (Sp a K c) (Sp2 a K c u) u:=by
  have F:=fp_is_deriv a u
  have G:=fpp_deriv a u
  have D:=denomD K c u
  apply (((G.const_mul c).fun_div D h).fun_sub
    ((F.const_mul (c^2)).fun_div (D.fun_pow 2) (pow_ne_zero 2 h))).congr_deriv
  unfold Sp2
  field_simp [h] <;>ring

lemma axial_potential_deriv (a K c u:ℝ):HasDerivAt (V a K c) (-c+8*a*u) u:=by
  have X:=hasDerivAt_id' u
  unfold V
  convert (((X.const_mul c).const_sub K).fun_add ((X.fun_pow 2).const_mul (4*a))) using 1 <;>ring

lemma root_nonzero {a K c:ℝ} (ha:0<a) (K0:0<K) (rt:rootEq a K c):c≠0:=by
  intro z
  unfold rootEq at rt
  rw [z] at rt
  nlinarith [mul_pos ha K0]

lemma partner_potential_difference {a K c u:ℝ} (ha:0<a) (hot:a<3)
    (K0:0<K) (rt:rootEq a K c) (U:u∈Ioo 0 1):
    potential a K c u=V a K c u-2*Sp a K c u:=by
  have d:=denom_positive ha.le hot.le K0 rt ⟨U.1.le,U.2.le⟩
  obtain ⟨L,R⟩:=partner_factorization rt (root_nonzero ha K0 rt) (d.1.trans_le d.2).ne'
  have F:f a u≠0:=(exterior_positive ha.le hot ⟨U.1.le,U.2⟩).ne'
  apply (mul_right_inj' F).mp
  linear_combination (norm:=ring) R-L

lemma partner_factor_D {a K c u:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (U:u∈Ioo 0 1):
    fp a u*V a K c u+f a u*(-c+8*a*u)=
      2*(b K c+S a K c u)*Sp a K c u+fp a u*Sp a K c u+f a u*Sp2 a K c u:=by
  have d:=denom_positive ha.le hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have h:denom K c u≠0:=(d.1.trans_le d.2).ne'
  have W:=((SD (a:=a) h).const_add (b K c))
  have F:=fp_is_deriv a u
  have G:=Sp_deriv (a:=a) h
  have L:=F.fun_mul (axial_potential_deriv a K c u)
  have R:=((W.fun_pow 2).sub_const ((b K c)^2)).fun_add (F.fun_mul G)
  have E:(fun v=>f a v*V a K c v)=ᶠ[𝓝 u]
      (fun v=>(b K c+S a K c v)^2-(b K c)^2+f a v*Sp a K c v):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
    have d:=denom_positive ha.le hot.le K0 rt ⟨V.1.le,V.2.le⟩
    exact (partner_factorization rt (root_nonzero ha K0 rt) (d.1.trans_le d.2).ne').1
  have H:=(L.congr_of_eventuallyEq E.symm).unique R
  linear_combination (norm:=ring) H

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
