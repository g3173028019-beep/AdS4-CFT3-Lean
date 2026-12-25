import AdS4CFT3.MellinInversionSquare
import AdS4CFT3.MellinInversionResolvent
/-! # True angular and subtracted Stieltjes moments, with justified Fubini
The three integrations (spectral x and two unit parameters) are interchanged
only after their positive integrated norm has been evaluated. -/
namespace AdS4CFT3.MellinInversionFubini
open Real MeasureTheory Filter Set MellinInversionZeta MellinInversionResolvent
noncomputable section
local instance : SFinite mu:=by unfold mu;infer_instance
local instance : SFinite nu:=by unfold nu;infer_instance
theorem flip_pos {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]{μ:Measure X}{ν:Measure Y}
    [SFinite μ][SFinite ν](a:X→Y→ℝ)(g:X→ℝ)(m:AEStronglyMeasurable (Function.uncurry a) (μ.prod ν))
    (hg:Integrable g μ)(hs:∀ᵐ t ∂μ,Integrable (a t) ν ∧ (∀ᵐ x ∂ν,0≤a t x) ∧ (∫x,a t x ∂ν)=g t):
    (∫x,∫t,a t x ∂μ ∂ν)=∫t,g t ∂μ:=by
  have tot:Integrable (Function.uncurry a) (μ.prod ν):=by
    apply (integrable_prod_iff m).2;refine ⟨hs.mono (fun _ h=>h.1),hg.congr ?_⟩
    filter_upwards [hs] with t ht;rw [←ht.2.2];apply integral_congr_ae
    filter_upwards [ht.2.1] with x hx;exact (Real.norm_of_nonneg hx).symm
  rw [←integral_integral_swap (f:=a) tot];exact integral_congr_ae (hs.mono (fun _ h=>h.2.2))
def theta (x:ℝ):=arctan (sqrt x)/sqrt x
def mono (k:ℕ)(x:ℝ):=∫t,t^k/(x+t) ∂mu
def sub (k:ℕ)(x:ℝ):=∫t,t^k*((x+t)⁻¹-(x+1)⁻¹) ∂mu
def ang (k:ℕ)(x:ℝ):=mono k x*theta x
theorem positiveJ (k:ℕ):0<(π^2/3+(H k:ℝ))/(2*(k:ℝ)+1):=by
  have hh:0≤H k:=by unfold H;positivity
  have h':0≤(H k:ℝ):=by exact_mod_cast hh
  positivity
theorem angular (k:ℕ):∫x,ang k x ∂nu=(π^2/3+(H k:ℝ))/(2*(k:ℝ)+1):=by
  let a (p:ℝ×ℝ)(x:ℝ):=p.1^k*f p.1 (p.2^2) x
  have hf:Integrable (MellinInversionSquare.K k) (mu.prod mu):=by
    by_contra bad;have v:=MellinInversionSquare.square k;rw [integral_undef bad] at v;exact (positiveJ k).ne' v.symm
  have c:=flip_pos (μ:=mu.prod mu) (ν:=nu) a _ (by unfold a f;fun_prop) hf (by
    filter_upwards [MellinInversionSquare.good] with p hp
    have ht:0<p.1:=hp.1.1;have hy:0<p.2:=hp.2.1
    have h:p.1*p.2^2<1:=by nlinarith [hp.1.2,hp.2.2,mul_pos ht (sub_pos.mpr hp.2.2),mul_pos (mul_pos ht hy) (sub_pos.mpr hp.2.2)]
    refine ⟨(int_f ht (by positivity) h).const_mul _,?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;have x':0<x:=hx;unfold a f;positivity
    · unfold a;rw [integral_const_mul,integral ht (by positivity) h];unfold MellinInversionSquare.K;rw [Real.log_pow];push_cast;ring)
  rw [←MellinInversionSquare.square,c.symm];apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have A: (fun p=>a p x)=fun p:ℝ×ℝ=>(p.1^k/(x+p.1))*(1/(1+x*p.2^2)):=by funext p;unfold a f;rw [mul_comm (p.2^2) x];simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [A,integral_prod_mul (fun t:ℝ=>t^k/(x+t)) (fun y:ℝ=>1/(1+x*y^2)),ang,mono,theta,MellinInversionResolvent.theta hx]
theorem angular_int (k:ℕ):Integrable (ang k) nu:=by
  by_contra bad;have e:=angular k;rw [integral_undef bad] at e;exact (positiveJ k).ne' e.symm
theorem pure (k:ℕ):∫x,sub k x ∂nu=1/((k:ℝ)+1)^2:=by
  let a (t x:ℝ):=t^k*((x+t)⁻¹-(x+1)⁻¹)
  have eq := flip_pos (μ:=mu) (ν:=nu) a _ (by unfold a;fun_prop) (int_logpow k) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht':0<t:=ht.1;have ht1:t<1:=ht.2
    have H:(fun x=>a t x)=ᵐ[nu] fun x=>t^k*(1-t)*f t 1 x:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;have xp:0<x:=hx;unfold a f;field_simp <;>ring
    refine ⟨((int_f ht' zero_lt_one (by simpa using ht1)).const_mul _).congr H.symm,?_,?_⟩
    · filter_upwards [H,ae_restrict_mem measurableSet_Ioi] with x hx hp;rw [hx];have xp:0<x:=hp;unfold f;positivity
    · unfold a;rw [integral_const_mul,sub_res ht])
  rw [←logarithm,←eq];rfl
theorem pure_int (k:ℕ):Integrable (sub k) nu:=by
  by_contra bad;have e:=pure k;rw [integral_undef bad] at e;have p:0<(1:ℝ)/((k:ℝ)+1)^2:=by positivity
  exact p.ne' e.symm
#print axioms angular
#print axioms pure
end
end AdS4CFT3.MellinInversionFubini
