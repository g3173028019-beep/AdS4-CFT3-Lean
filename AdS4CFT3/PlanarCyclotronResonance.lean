import AdS4CFT3.PlanarCyclotronConductivity
/-! # The hydrodynamically normalized cyclotron peak
The frequency and the half-width are expressed in true dyonic charge, magnetic
field, Brown--York enthalpy and the independent zero-field incoherent response.
Neither the ansatz for a fluid constitutive law nor an off-axis pole is used. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon.Cyclotron
open Complex Filter Set
open scoped Topology
def center(b l:ℝ):=b*(co l)*(si l)
def width(b H l:ℝ):=b*H*(si l)^2
def shifted(b H T l:ℝ):=b*(H*T-l)/(1+l^2)
def actual(b H l T:ℝ):=center b l+width b H l*T
lemma cos_sq(l:ℝ):(co l)^2=1/(1+l^2):=by
  have ne:1+l^2≠0:=by positivity
  apply (eq_div_iff ne).2
  have u:=unit l;unfold si at u;linear_combination (norm:=ring) u
lemma angular(b H l:ℝ):center b l=b*l/(1+l^2) ∧ width b H l=l^2*(b*H/(1+l^2)):=by
  have c:=cos_sq l
  unfold center width si;constructor
  · linear_combination (norm:=ring) (b*l)*c
  · linear_combination (norm:=ring) (b*H*l^2)*c
lemma frequency_center(b H:ℝ)(T:ℝ→ℝ)(l:ℝ):actual b H l (T l)=W b (fun q=>shifted b H (T q) q) l:=by
  unfold actual;rw [(angular b H l).1,(angular b H l).2];unfold W freq shifted
  field_simp [show 1+l^2≠0 by positivity] <;> ring
def incoherent(a g:ℝ):=(DC.h a)^2/g^2
theorem hydro_parameters {a μ g:ℝ}(ha:0≤a)(mu:μ^2=4*a)(gn:g≠0)(l:ℝ):
    center (DC.b a) l=charge (co l) μ g*Bfield (si l) μ/enthalpy a g ∧
    width (DC.b a) ((DC.h a)^2) l=incoherent a g*(Bfield (si l) μ)^2/enthalpy a g:=by
  have e:= (DC.thermodynamics ha mu).2.1
  have hn:DC.enthalpy a≠0:=by unfold DC.enthalpy DC.energy DC.pressure;linarith
  rw [e];unfold center width charge Bfield enthalpy incoherent
  constructor <;> field_simp [gn,hn] <;> ring
lemma detune {T:ℝ→ℝ}{d:ℝ}(t:Tendsto T (𝓝[≠] 0) (𝓝 d))(b H:ℝ):
    Tendsto (fun l:ℝ=>shifted b H (T l) l) (𝓝[≠] 0) (𝓝 (b*(H*d))):=by
  have l:Tendsto (fun l:ℝ=>l) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:=(((t.const_mul H).sub l).const_mul b).div ((l.pow 2).const_add 1) (by norm_num)
  simpa only [Pi.div_def,shifted,sub_zero,zero_pow (by decide:2≠0),add_zero,div_one] using h
/-- With detuning measured in widths the limiting longitudinal absorption is
1/(1+d²). The observable includes physical g₄-normalization. -/
theorem resonance {a g d:ℝ}(ha:0<a)(ht:a<3)(gn:g≠0){T:ℝ→ℝ}(td:Tendsto T (𝓝[≠] 0) (𝓝 d)):
    let b:=DC.b a;let H:=(DC.h a)^2
    Tendsto (fun l:ℝ=>width b H l*(SX ha.le ht l (actual b H l (T l))).re/g^2)
      (𝓝[≠] 0) (𝓝 (b/(2*g^2*(1+d^2)))):=by
  let b:=DC.b a;let H:=(DC.h a)^2
  have bp:0<b:=by dsimp [b,DC.b];positivity
  have hp:0<H:=sq_pos_of_pos (DC.hp ha.le ht)
  have tt:=detune td b H
  have x:=leading_absorption ha ht tt
  have l:Tendsto (fun l:ℝ=>l) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have n:Tendsto (fun l:ℝ=>b*H/(1+l^2)) (𝓝[≠] 0) (𝓝 (b*H)):=by
    have w:=tendsto_const_nhds (x:=b*H) |>.div ((l.pow 2).const_add 1) (by norm_num);simpa [Pi.div_def] using w
  have r:=(n.mul x).div_const (g^2)
  change Tendsto _ _ (𝓝 ((b*H*(b^2*H/(2*((b*(H*d))^2+b^2*H^2))))/g^2)) at r
  have e:(b*H*(b^2*H/(2*((b*(H*d))^2+b^2*H^2))))/g^2=b/(2*g^2*(1+d^2)):=by
    have den:0<(b*(H*d))^2+b^2*H^2:=add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos bp) (sq_pos_of_pos hp))
    field_simp [gn,den.ne',show 1+d^2≠0 by positivity] <;> ring
  rw [e] at r;apply r.congr;intro l
  rw [frequency_center b H T l,(angular b H l).2];ring
def shape(b g d:ℝ):=b/(2*g^2*(1+d^2))
theorem half_maximum{b g:ℝ}(bp:0<b)(gn:g≠0):
    shape b g 1=shape b g 0/2 ∧ shape b g (-1)=shape b g 0/2 ∧ ∀d:ℝ,shape b g d≤shape b g 0:=by
  unfold shape;constructor
  · norm_num;ring
  constructor
  · norm_num;ring
  · intro d;apply div_le_div_of_nonneg_left bp.le (by positivity)
    nlinarith [sq_nonneg (g*d)]
end AdS4CFT3.Planar.Dyon.Cyclotron
