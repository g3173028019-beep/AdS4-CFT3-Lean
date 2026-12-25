import AdS4CFT3.TwistedFlavorDensityVariation
import AdS4CFT3.TwistedFlavorDensityDefect
/-! # Positivity on the support, without strict flavor ordering
If the physical density is nonzero but the local quadratic coefficient
vanishes, KKT forces both a saturated wall and one exact coordinate.
There are at most two exceptional coordinates, including all collapsed
tail cases. This is enough for the empirical-law cutoff argument. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Set MeasureTheory Filter
theorem ramp_cont {a b:ℝ}(ab:a<b):Continuous (ramp a b):=by
  have eq:ramp a b=(fun t=>min 1 (max 0 (pull a b t))):=by
    funext t;unfold ramp;split_ifs with lo hi
    · have p:pull a b t≤0:=div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo.le) (sub_nonneg.mpr ab.le)
      simp [max_eq_left p]
    · have z:=pull_mem (le_of_not_gt lo) hi;rw [max_eq_right z.1,min_eq_right z.2]
    · have p:1≤pull a b t:=by unfold pull;rw [le_div_iff₀ (sub_pos.mpr ab)];linarith
      rw [max_eq_right (zero_le_one.trans p),min_eq_left p]
  rw [eq];unfold pull;fun_prop
theorem phase_ramp {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(p:0<μ)(t:ℝ):
    let u:=ramp (tB D μ) (tC D μ) t
    phase D μ t=mix (-D.c*L D μ) (D.a*R D μ) u/mix (L D μ) (R D μ) u:=by
  intro u;obtain ⟨ab,bc,_⟩:=chamber_order H ho p
  have l:L D μ≠0:=by rcases H with ⟨a,b,c,d⟩;unfold L;positivity
  have r:R D μ≠0:=by rcases H with ⟨a,b,c,d⟩;unfold R;positivity
  by_cases A:t<tA D μ
  · have B:=A.trans_le ab;simp [phase,site,ramp,u,A,B,mix];field_simp
  by_cases B:t<tB D μ
  · simp [phase,site,siteL,ramp,u,A,B,mix];field_simp
  by_cases C:t<tC D μ
  · simp [phase,site,siteM,midCell,ramp,u,A,B,C]
  by_cases Z:t<tD D μ
  · simp [phase,site,siteR,ramp,u,A,B,C,Z,mix,r]
  · simp [phase,site,ramp,u,A,B,C,Z,mix,r]
theorem voltage_cont {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}:Continuous (phaseLevel D k):=by
  let μ:=price D;let u:=fun t=>ramp (tB D μ) (tC D μ) (Real.sqrt k*t)
  have p:0<μ:=price_pos H;have bc:=(chamber_order H ho p).2.1
  have U:Continuous u:=(ramp_cont bc).comp (continuous_const.mul continuous_id)
  have mixC(a b:ℝ):Continuous (fun t=>mix a b (u t)):=by unfold mix;fun_prop
  have z(t:ℝ):mix (L D μ) (R D μ) (u t)≠0:=(mid_r_pos H p (ramp_mem ..)).ne'
  have eq:phaseLevel D k=(fun t=>mix (-D.c*L D μ) (D.a*R D μ) (u t)/mix (L D μ) (R D μ) (u t)):=funext (fun t=>phase_ramp H ho p _)
  rw [eq];exact (mixC ..).div (mixC ..) z
theorem P_zero_wall {D:Charges}(H:D.positive)(ho:D.ordered){v:ℝ}(hv:volt D v)(z:P D v=0):v= -D.c ∨ v=D.a:=by
  by_contra h;push_neg at h
  have l:0<v+D.c:=by linarith [lt_of_le_of_ne hv.1 (Ne.symm h.1)]
  have r:0<D.a-v:=sub_pos.mpr (lt_of_le_of_ne hv.2 h.2)
  have ac:0<D.a+D.c:=add_pos H.1 H.2.2.1
  have sn:0<D.sum:=by rcases H with ⟨a,b,c,d⟩;unfold Charges.sum;positivity
  have lo:=P_nonneg H ho (v:=-D.c) ⟨le_rfl,by linarith⟩;have hi:=P_nonneg H ho (v:=D.a) ⟨by linarith,le_rfl⟩
  have E:=P_interpolation D v;rw [z,mul_zero] at E
  nlinarith only [E,mul_nonneg r.le lo,mul_nonneg l.le hi,mul_pos (mul_pos (mul_pos (div_pos sn (by norm_num:0<(2:ℝ))) ac) l) r]
theorem almost_positive {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):
    ∀ᵐ t:ℝ,rhoLevel D k t=0 ∨ 0<P D (phaseLevel D k t):=by
  let μ:=μk D k
  filter_upwards [volume.ae_ne (μ/(k*(-D.c))),volume.ae_ne (μ/(k*D.a))] with t hl hr
  by_cases r:rhoLevel D k t=0;exact Or.inl r
  right;have K:=level_point H hk t;have pos:=P_nonneg H ho K.angle
  by_contra z;have e:P D (phaseLevel D k t)=0:=le_antisymm (le_of_not_gt z) pos
  have a:=P_zero_wall H ho K.angle e;have v:=((mul_eq_zero.mp K.vacuum).resolve_left r)
  unfold slope at v;rw [e,mul_zero,zero_mul,add_zero] at v
  rcases a with a|a
  · rw [a] at v;exact hl ((eq_div_iff (mul_ne_zero hk.ne' (neg_ne_zero.mpr H.2.2.1.ne'))).mpr (by change _=Real.sqrt k*price D;linarith only [v]))
  · rw [a] at v;exact hr ((eq_div_iff (mul_ne_zero hk.ne' H.1.ne')).mpr (by change _=Real.sqrt k*price D;linarith only [v]))
#print axioms voltage_cont
#print axioms almost_positive
end AdS4CFT3.Twisted.FlavorCertificate
