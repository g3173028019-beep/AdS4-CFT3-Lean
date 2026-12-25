import AdS4CFT3.TwistedIndependentAnalytic
/-! # Canonically labelled, fully coupled independent-flavor Bethe network
The nonlinear real equations and asymmetric angular margins follow from
the actual complex branch. No ordered eigenvalues or trial geometry. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Set Chamber Chamber.Homotopy
def space {N:ℕ}(p:Region)(w:Point N):Prop:=∀i j,window p (dif w i j)
def forceRow {N:ℕ}(p:Region)(w:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>∑j,logChi p (dif w i j)
  | .inr j=>∑i,logChi p (dif w i j)
def logBAE {N:ℕ}(p:Region)(k:ℝ)(w:Point N)(u:Cartan N):ℂ:=k*w u+forceRow p w u
theorem finite_secant {N:ℕ}(p:Region)(k:ℝ){a b:Point N}(ha:space p a)(hb:space p b):
    logBAE p k b-logBAE p k a=(jMatrix k (fun i j=>av p (dif a i j) (dif b i j))).mulVec (b-a):=by
  have e(i j:Fin N):av p (dif a i j) (dif b i j)*((b (high j)-a (high j))-(b (low i)-a (low i)))=logChi p (dif b i j)-logChi p (dif a i j):=by
    rw [show (b (high j)-a (high j))-(b (low i)-a (low i))=dif b i j-dif a i j by unfold dif;ring]
    exact (secant (ha i j) (hb i j)).1.symm
  funext u;rw [jac_action];cases u <;>simp only [Pi.sub_apply,logBAE,forceRow,tangent,e,sum_sub_distrib] <;>ring
theorem unique_logs {N:ℕ}(p:Region){k:ℝ}(hk:k≠0):Set.InjOn (logBAE (N:=N) p k) {w|space p w}:=by
  intro a ha b hb eq
  let g:=fun i j=>av p (dif a i j) (dif b i j)
  have D:=det_ne_zero_dissipative (g:=g) hk (fun i j=>(secant (ha i j) (hb i j)).2)
  have inj:Function.Injective (jMatrix k g).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr ((jMatrix k _).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr D))
  have sec:=finite_secant p k ha hb;rw [eq,sub_self] at sec
  exact (sub_eq_zero.mp (inj (sec.symm.trans (Matrix.mulVec_zero _).symm))).symm
def mField {N:ℕ}(p:Region)(t:ℝ)(w:Point N)(u:Cartan N):ℂ:=w u+t*forceRow p w u
def mState {N:ℕ}(p:Region)(t:ℝ)(w:Point N):Prop:=space p w ∧ mField p t w=goal t
theorem initialState (N:ℕ)(p:Split):mState p 0 (fun _:Cartan N=>Homotopy.center):=by
  constructor
  · intro i j;change allowed p (-(Homotopy.center-Homotopy.center).im);rw [sub_self,Complex.zero_im,neg_zero];exact bounds p
  · funext u;simp [mField,goal]
theorem scaledField {N:ℕ}(p:Region){t:ℝ}(ht:t≠0)(w:Point N)(u:Cartan N):mField p t w u=t*logBAE p (1/t) w u:=by
  rw [logBAE,mField];push_cast;field_simp [show (t:ℂ)≠0 by exact_mod_cast ht] <;>ring
theorem fieldInj {N:ℕ}(p:Region)(t:ℝ):Set.InjOn (mField (N:=N) p t) {w|space p w}:=by
  intro a ha b hb eq;by_cases z:t=0
  · subst t;simpa [mField,funext_iff] using eq
  · apply unique_logs p (div_ne_zero one_ne_zero z) ha hb
    funext u;have e:=congrFun eq u;rw [scaledField p z,scaledField p z] at e
    exact mul_left_cancel₀ (by exact_mod_cast z:(t:ℂ)≠0) e
theorem flip_window {p:Region}{z:ℂ}(h:window p z):window p (Chamber.flip z):=by simpa [window,Chamber.flip,bar] using h
private theorem force_reflect {N:ℕ}{p:Region}{w:Point N}(h:space p w)(u:Cartan N):
    forceRow p (reflect w) u=bar (forceRow p w (exch N u))-(N:ℂ)*period:=by
  have E(i j:Fin N):logChi p (dif (reflect w) i j)=bar (logChi p (dif w j i))-period:=by
    rw [dif_reflect,log_flip (h j i)]
  cases u with
  | inl i=>change (∑j,logChi p (dif (reflect w) i j))=bar (∑j,logChi p (dif w j i))-(N:ℂ)*period;simp only [E,bar,map_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  | inr j=>change (∑i,logChi p (dif (reflect w) i j))=bar (∑i,logChi p (dif w j i))-(N:ℂ)*period;simp only [E,bar,map_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
private theorem canonical_swap {N:ℕ}(u:Cartan N):canonical (exch N u)=1-(N:ℤ)-canonical u:=by
  cases u with
  | inl i=>exact eq_sub_of_add_eq' (canonical_complementary N i)
  | inr i=>exact eq_sub_of_add_eq (canonical_complementary N i)
theorem statePaired {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w):w=reflect w:=by
  have E(u:Cartan N):mField p t (reflect w) u=goal t u:=by
    have e:=congrFun S.2 (exch N u)
    have q:=congrArg (starRingEnd ℂ) e
    simp only [mField,goal,map_add,map_sub,map_mul,map_intCast,Complex.conj_ofReal] at q
    rw [mField,reflect,force_reflect S.1 u,goal]
    rw [canonical_swap] at q
    simp only [period,Homotopy.center,bar] at q ⊢;push_cast at q;simp only [map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal] at q
    linear_combination q
  have R:space p (reflect w):=by intro i j;rw [dif_reflect];exact flip_window (S.1 j i)
  exact fieldInj p t S.1 R (S.2.trans (funext E).symm)
theorem stateHigh {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i:Fin N):
    w (high i)=bar (w (low i))+period:=congrFun (statePaired S) (high i)
theorem stateAngles {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i:Fin N):apart w i∈Set.Ioo (lower p/2) (upper p/2):=by
  have h:=S.1 i i;change lower p< -(w (high i)-w (low i)).im ∧ -(w (high i)-w (low i)).im<upper p at h
  rw [stateHigh S i] at h;simp [bar,period,Complex.mul_im] at h;unfold apart;constructor <;>linarith [h.1,h.2]
theorem halfOk {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i j:Fin N):allowed p (apart w i+apart w j):=by
  have l:=stateAngles S i;have u:=stateAngles S j;exact ⟨by linarith [l.1,u.1],by linarith [l.2,u.2]⟩
theorem stateDif {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i j:Fin N):dif w i j=sa (rpart w j-rpart w i) (apart w i+apart w j):=by
  unfold dif;rw [stateHigh S j];apply Complex.ext <;>simp [rpart,apart,sa,bar,period,Complex.mul_re,Complex.mul_im] <;>ring
def radK (p:Region)(s q:ℝ):ℝ:= -(logChi p (sa s q)).re
def phK (p:Region)(s q:ℝ):ℝ:= -(logChi p (sa s q)).im-Real.pi
theorem sa_window {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):window p (sa s q):=by simpa only [window,sa_im,neg_neg] using h
theorem saFlip (s q:ℝ):sa (-s) q=Chamber.flip (sa s q):=by unfold sa Chamber.flip bar;push_cast;rw [map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal];ring
private theorem rad_re {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):(logChi p (sa (-s) q)).re= -radK p s q:=by
  rw [saFlip,log_flip (sa_window h s)];simp [radK,bar,period,Complex.mul_re]
private theorem phase_im {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):(logChi p (sa (-s) q)).im= -Real.pi+phK p s q:=by
  rw [saFlip,log_flip (sa_window h s)];simp [phK,bar,period,Complex.mul_im];ring
theorem rad_even {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):radK p (-s) q=radK p s q:=by change -(logChi p (sa (-s) q)).re=_;rw [rad_re h,neg_neg]
theorem phase_odd {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):phK p (-s) q= -phK p s q:=by change -(logChi p (sa (-s) q)).im-Real.pi=_;rw [phase_im h];ring
theorem stateRadial {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i:Fin N):
    rpart w i=t*(∑j,radK p (rpart w i-rpart w j) (apart w i+apart w j)):=by
  have E(j:Fin N):(logChi p (dif w i j)).re= -radK p (rpart w i-rpart w j) (apart w i+apart w j):=by
    rw [stateDif S i j,←neg_sub (rpart w i) (rpart w j)];exact rad_re (halfOk S i j) _
  have H:=congrArg Complex.re (congrFun S.2 (low i))
  change (w (low i)+t*∑j,logChi p (dif w i j)).re=(goal t (low i)).re at H
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,E,sum_neg_distrib] at H
  have q:(goal t (low i)).re=0:=by simp [goal,Homotopy.center,period,Complex.mul_re,Complex.mul_im]
  rw [q] at H;change (w (low i)).re=_;linear_combination H
theorem statePhase {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(S:mState p t w)(i:Fin N):
    apart w i+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,phK p (rpart w i-rpart w j) (apart w i+apart w j))=0:=by
  have E(j:Fin N):(logChi p (dif w i j)).im= -Real.pi+phK p (rpart w i-rpart w j) (apart w i+apart w j):=by
    rw [stateDif S i j,←neg_sub (rpart w i) (rpart w j)];exact phase_im (halfOk S i j) _
  have H:=congrArg Complex.im (congrFun S.2 (low i))
  change (w (low i)+t*∑j,logChi p (dif w i j)).im=(goal t (low i)).im at H
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.im_sum,E,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  simp [goal,canonical,low,Homotopy.center,period,Complex.mul_im,Complex.mul_re] at H
  change (w (Sum.inl i)).im-Real.pi+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,phK p (rpart w i-rpart w j) (apart w i+apart w j))=0
  linear_combination H
theorem residual_reflect {N:ℕ}{p:Region}{t:ℝ}{w:Point N}(h:space p w)(u:Cartan N):
    mField p t (reflect w) u-goal t u=bar (mField p t w (exch N u)-goal t (exch N u)):=by
  rw [mField,reflect,force_reflect h u,goal]
  simp only [mField,goal,canonical_swap,Homotopy.center,period,bar,map_add,map_sub,map_mul,map_intCast,Complex.conj_ofReal,map_ofNat,Complex.conj_I]
  push_cast;ring
theorem raw_re {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):(logChi p (sa (-s) q)).re= -radK p s q:=rad_re h s
theorem raw_im {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):(logChi p (sa (-s) q)).im= -Real.pi+phK p s q:=phase_im h s
#print axioms unique_logs
#print axioms stateRadial
#print axioms statePhase
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
