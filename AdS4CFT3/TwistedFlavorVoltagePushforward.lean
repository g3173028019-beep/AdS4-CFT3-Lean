import AdS4CFT3.TwistedFlavorPositiveCore
import AdS4CFT3.TwistedFlavorEmpiricalMesh
/-! # Push the three genuine density chambers forward to voltage
The two saturated tails contribute atoms of explicitly determined weight.
No endpoint separation is used, so a collapsed tail has zero mass. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Set MeasureTheory
def leftAtom (D:Charges):ℝ:=D.a*D.b*(D.d-D.c)/(D.d*(D.a+D.c)*(D.b+D.c))
def rightAtom (D:Charges):ℝ:=D.c*D.d*(D.b-D.a)/(D.b*(D.a+D.c)*(D.a+D.d))
def mob (a c l r u:ℝ):ℝ:=mix (-c*l) (a*r) u/mix l r u
theorem ramp_left {a b t:ℝ}(ab:a<b)(h:t≤a):ramp a b t=0:=by
  rcases h.lt_or_eq with lt|eq
  · simp [ramp,lt]
  · subst t;simp [ramp,ab,pull]
theorem ramp_right {a b t:ℝ}(ab:a≤b)(h:b≤t):ramp a b t=1:=by simp [ramp,not_lt.mpr (ab.trans h),not_lt.mpr h]
theorem mix_bounds {a b u:ℝ}(ab:a≤b)(hu:u∈Icc (0:ℝ) 1):mix a b u∈Icc a b:=by
  unfold mix;constructor <;>nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr ab),mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ab)]
theorem ramp_mix {a b u:ℝ}(ab:a<b)(hu:u∈Icc (0:ℝ) 1):ramp a b (mix a b u)=u:=by
  have n:0<b-a:=sub_pos.mpr ab;have z:=mix_bounds ab.le hu
  by_cases e:u=1
  · subst u;simp [mix,ramp_right ab.le le_rfl]
  · have r:mix a b u<b:=by unfold mix;nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne hu.2 e)) n]
    unfold ramp;rw [if_neg (not_lt.mpr z.1),if_pos r];unfold pull mix;field_simp [n.ne'];ring
theorem tail_factors {D:Charges}(H:D.positive):
    (tB D (price D)-tA D (price D))*L D (price D)/2=leftAtom D ∧
      (tD D (price D)-tC D (price D))*R D (price D)/2=rightAtom D:=by
  obtain ⟨a,b,c,d⟩:=H;have q:(price D)^2=2*(D.a*D.b*D.c*D.d):=Real.sq_sqrt (by change 0≤2*(D.a*D.b*D.c*D.d);positivity)
  simp only [tA,tB,tC,tD,L,R,leftAtom,rightAtom];constructor <;>
    field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos a c).ne',(add_pos b c).ne',(add_pos a d).ne'] <;>ring_nf <;>rw [q] <;>ring
theorem phase_integral_level {D:Charges}{k:ℝ}(hk:0<k)(f:ℝ→ℝ):
    (∫t,f (phaseLevel D k t)*rhoLevel D k t)=∫t,f (phase D (price D) t)*rho D (price D) t:=by
  let d:=Real.sqrt k;have hd:0<d:=Real.sqrt_pos.mpr hk
  let g:=fun t=>f (phase D (price D) t)*rho D (price D) t
  change (∫t,f (phase D (price D) (d*t))*(d*rho D (price D) (d*t)))=∫t,g t
  have eq(t:ℝ):f (phase D (price D) (d*t))*(d*rho D (price D) (d*t))=d*g (d*t):=by unfold g;ring
  simp_rw [eq];rw [integral_const_mul,integral_scale hd,←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]
theorem voltage_three_pieces {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){f:ℝ→ℝ}(hf:Continuous f):
    let μ:=price D;let l:=L D μ;let r:=R D μ
    (∫t,f (phaseLevel D k t)*rhoLevel D k t)=leftAtom D*f (-D.c)+rightAtom D*f D.a+
      (tC D μ-tB D μ)*(∫u in (0:ℝ)..1,f (mob D.a D.c l r u)*mix l r u):=by
  intro μ l r;have mp:0<μ:=price_pos H
  have ll:l≠0:=by rcases H with ⟨a,b,c,d⟩;dsimp [l,L];positivity
  have rr:r≠0:=by rcases H with ⟨a,b,c,d⟩;dsimp [r,R];positivity
  obtain ⟨ab,bc,cd⟩:=chamber_order H ho mp
  have C:Continuous (phase D μ):=by
    have c:=voltage_cont (k:=1) H ho;change Continuous (fun t=>phase D (price D) (Real.sqrt 1*t)) at c;simpa only [sqrt_one,one_mul] using c
  let F:=fun (t h _:ℝ)=>f (phase D μ t)*h
  have fc:continuousTest F:=(hf.comp (C.comp continuous_fst)).mul (continuous_fst.comp continuous_snd)
  have I:=evalSite_integral H ho mp (F:=F) (fun t=>mul_zero _) fc
  have Lc(u:ℝ)(hu:u∈Icc (0:ℝ) 1):phase D μ (mix (tA D μ) (tB D μ) u)= -D.c:=by
    rw [phase_ramp H ho mp,ramp_left bc (mix_bounds ab hu).2];simp only [mix,sub_zero,one_mul,zero_mul,add_zero];change -(D.c)*l/l= -D.c;field_simp
  have Rc(u:ℝ)(hu:u∈Icc (0:ℝ) 1):phase D μ (mix (tC D μ) (tD D μ) u)=D.a:=by
    rw [phase_ramp H ho mp,ramp_right bc.le (mix_bounds cd hu).1];simp only [mix,sub_self,zero_mul,one_mul,zero_add];change D.a*r/r=D.a;field_simp
  have Mc(u:ℝ)(hu:u∈Icc (0:ℝ) 1):phase D μ (mix (tB D μ) (tC D μ) u)=mob D.a D.c l r u:=by rw [phase_ramp H ho mp,ramp_mix bc hu];rfl
  have A:(∫u in (0:ℝ)..1,ltest D μ F u)=f (-D.c)*l/2:=by
    calc
      _=∫u in (0:ℝ)..1,f (-D.c)*mix 0 l u:=by apply intervalIntegral.integral_congr;intro u hu;rw [uIcc_of_le zero_le_one] at hu;change f (phase D μ (mix _ _ u))*_= _;rw [Lc u hu];rfl
      _=_:=by rw [intervalIntegral.integral_const_mul,mix_integral];ring
  have B:(∫u in (0:ℝ)..1,mtest D μ F u)=(∫u in (0:ℝ)..1,f (mob D.a D.c l r u)*mix l r u):=by
    apply intervalIntegral.integral_congr;intro u hu;rw [uIcc_of_le zero_le_one] at hu;change f (phase D μ (mix _ _ u))*_= _;rw [Mc u hu];rfl
  have C':(∫u in (0:ℝ)..1,rtest D μ F u)=f D.a*r/2:=by
    calc
      _=∫u in (0:ℝ)..1,f D.a*mix r 0 u:=by apply intervalIntegral.integral_congr;intro u hu;rw [uIcc_of_le zero_le_one] at hu;change f (phase D μ (mix _ _ u))*_= _;rw [Rc u hu];rfl
      _=_:=by rw [intervalIntegral.integral_const_mul,mix_integral];ring
  rw [phase_integral_level hk];change (∫t,evalSite D μ F t)=_
  rw [I,A,B,C'];obtain ⟨ltail,rtail⟩:=tail_factors H
  change (tB D μ-tA D μ)*l/2=leftAtom D at ltail
  change (tD D μ-tC D μ)*r/2=rightAtom D at rtail
  rw [←ltail,←rtail];ring
#print axioms voltage_three_pieces
end AdS4CFT3.Twisted.FlavorCertificate
