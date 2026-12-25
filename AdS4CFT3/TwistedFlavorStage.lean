import AdS4CFT3.TwistedFlavorStrip
/-! # Real chart for the genuinely split ABJM Bethe vacuum
Both translated logarithms have the same (nonzero) conjugation branch jump.
This forces the paired real chart at every homotopy zero. The two interaction
kernels below are deduced by taking the real and imaginary parts of the
actual logarithmic equations, with both shifted angles inside their walls. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Set Chamber Chamber.Homotopy
def mField {N:ℕ}(m t:ℝ)(w:Point N)(u:Cartan N):ℂ:=w u+t*forceRow m w u
def mState {N:ℕ}(m t:ℝ)(w:Point N):Prop:=space m w ∧ mField m t w=goal t
theorem initialState (N:ℕ){m:ℝ}(hp:0≤m)(hm:m<Real.pi/2):mState m 0 (fun _:Cartan N=>Homotopy.center):=by
  constructor
  · intro i j;rw [win_bound hp];simp only [dif,sub_self,Complex.zero_im,abs_zero];unfold height;linarith
  · funext u;simp [mField,goal]
theorem scaledField {N:ℕ}(m:ℝ){t:ℝ}(ht:t≠0)(w:Point N)(u:Cartan N):mField m t w u=t*logBAE m (1/t) w u:=by
  rw [logBAE,mField];push_cast;field_simp [show (t:ℂ)≠0 by exact_mod_cast ht] <;>ring
theorem fieldInj {N:ℕ}(m t:ℝ):Set.InjOn (mField (N:=N) m t) {w|space m w}:=by
  intro a ha b hb eq;by_cases z:t=0
  · subst t;simpa [mField,funext_iff] using eq
  · apply unique_logs m (div_ne_zero one_ne_zero z) ha hb
    funext u;have e:=congrFun eq u;rw [scaledField m z,scaledField m z] at e
    exact mul_left_cancel₀ (by exact_mod_cast z:(t:ℂ)≠0) e
private theorem shifted_flip (m:ℝ)(z:ℂ):
    flip (z+imShift m)=flip z+imShift m ∧ flip (z-imShift m)=flip z-imShift m:=by
  unfold Chamber.flip bar imShift;simp only [map_add,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I];constructor <;>ring
theorem flip_win {m:ℝ}{z:ℂ}(h:win m z):win m (flip z):=by
  exact ⟨(shifted_flip m z).1 ▸ (flip_strip h.1),(shifted_flip m z).2 ▸ (flip_strip h.2)⟩
theorem pair_flip {m:ℝ}{z:ℂ}(h:win m z):pairLog m (flip z)=bar (pairLog m z)-period:=by
  unfold pairLog;rw [←(shifted_flip m z).1,←(shifted_flip m z).2,L_flip h.1,L_flip h.2]
  simp only [bar,map_div₀,map_add,map_ofNat];ring
private theorem force_reflect {N:ℕ}{m:ℝ}{w:Point N}(h:space m w)(u:Cartan N):
    forceRow m (reflect w) u=bar (forceRow m w (exch N u))-(N:ℂ)*period:=by
  have E(i j:Fin N):pairLog m (dif (reflect w) i j)=bar (pairLog m (dif w j i))-period:=by
    rw [dif_reflect,pair_flip (h j i)]
  cases u with
  | inl i=>change (∑j,pairLog m (dif (reflect w) i j))=bar (∑j,pairLog m (dif w j i))-(N:ℂ)*period;simp only [E,bar,map_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  | inr j=>change (∑i,pairLog m (dif (reflect w) i j))=bar (∑i,pairLog m (dif w j i))-(N:ℂ)*period;simp only [E,bar,map_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
private theorem canonical_swap {N:ℕ}(u:Cartan N):canonical (exch N u)=1-(N:ℤ)-canonical u:=by
  cases u with
  | inl i=>exact eq_sub_of_add_eq' (canonical_complementary N i)
  | inr i=>exact eq_sub_of_add_eq (canonical_complementary N i)
theorem statePaired {N:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w):w=reflect w:=by
  have E(u:Cartan N):mField m t (reflect w) u=goal t u:=by
    have e:=congrFun S.2 (exch N u)
    have q:=congrArg (starRingEnd ℂ) e
    simp only [mField,goal,map_add,map_sub,map_mul,map_intCast,Complex.conj_ofReal] at q
    rw [mField,reflect,force_reflect S.1 u,goal]
    rw [canonical_swap] at q
    simp only [period,Homotopy.center,bar] at q ⊢;push_cast at q;simp only [map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal] at q
    linear_combination q
  have R:space m (reflect w):=by intro i j;rw [dif_reflect];exact flip_win (S.1 j i)
  exact fieldInj m t S.1 R (S.2.trans (funext E).symm)
theorem stateHigh {N:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w)(i:Fin N):
    w (high i)=bar (w (low i))+period:=congrFun (statePaired S) (high i)
theorem stateAngles {N:ℕ}{m t:ℝ}(hm:0≤m){w:Point N}(S:mState m t w)(i:Fin N):
    apart w i∈Ioo (-(height m)) (height m):=by
  have h:=abs_lt.mp ((win_bound hm _).mp (S.1 i i))
  unfold dif at h;rw [stateHigh S i] at h;simp [bar,period,Complex.mul_im] at h
  unfold apart;constructor <;>linarith [h.1,h.2]
theorem shifted_angles {m a b:ℝ}(hm:0≤m)(x:a∈Ioo (-height m) (height m))(y:b∈Ioo (-height m) (height m)):
    angle (a+b-m) ∧ angle (a+b+m):=by
  unfold height at x y;constructor <;>constructor <;>linarith [x.1,x.2,y.1,y.2]
theorem stateDif {N:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w)(i j:Fin N):dif w i j=sa (rpart w j-rpart w i) (apart w i+apart w j):=by
  unfold dif;rw [stateHigh S j];apply Complex.ext <;>simp [rpart,apart,sa,bar,period,Complex.mul_re,Complex.mul_im] <;>ring
def forceA (m s a:ℝ):ℝ:=(A s (a-m)+A s (a+m))/2
def forceB (m s a:ℝ):ℝ:=(B s (a-m)+B s (a+m))/2
theorem forceA_even (m s a:ℝ):forceA m (-s) a=forceA m s a:=by simp [forceA,A_even]
theorem forceA_odd (m s a:ℝ):forceA m s (-a)= -forceA m s a:=by
  unfold forceA;rw [show -a-m= -(a+m) by ring,show -a+m= -(a-m) by ring,A_odd,A_odd];ring
theorem forceB_odd {m a:ℝ}(am:angle (a-m))(ap:angle (a+m))(s:ℝ):forceB m (-s) a= -forceB m s a:=by
  unfold forceB;rw [B_odd am,B_odd ap];ring
private theorem pair_sa (m s a:ℝ):pairLog m (sa s a)=(Chamber.L (sa s (a-m))+Chamber.L (sa s (a+m)))/2:=by
  have p:sa s a+imShift m=sa s (a-m):=by unfold sa imShift;push_cast;ring
  have q:sa s a-imShift m=sa s (a+m):=by unfold sa imShift;push_cast;ring
  simp only [pairLog,p,q]
private theorem forceA_re {m a:ℝ}(am:angle (a-m))(ap:angle (a+m))(s:ℝ):
    (pairLog m (sa (-s) a)).re= -forceA m s a:=by
  rw [pair_sa,Complex.div_ofNat_re,Complex.add_re];unfold forceA
  rw [←A_even s (a-m),←A_even s (a+m),A_from_log am,A_from_log ap];ring
private theorem forceB_im {m a:ℝ}(am:angle (a-m))(ap:angle (a+m))(s:ℝ):
    (pairLog m (sa (-s) a)).im= -Real.pi+forceB m s a:=by
  rw [pair_sa,Complex.div_ofNat_im,Complex.add_im,←neg_neg (forceB m s a),←forceB_odd am ap];unfold forceB B;ring
theorem stateRadial {N:ℕ}{m t:ℝ}(hm:0≤m){w:Point N}(S:mState m t w)(i:Fin N):
    rpart w i=t*(∑j,forceA m (rpart w i-rpart w j) (apart w i+apart w j)):=by
  have E(j:Fin N):(pairLog m (dif w i j)).re= -forceA m (rpart w i-rpart w j) (apart w i+apart w j):=by
    obtain ⟨am,ap⟩:=shifted_angles hm (stateAngles hm S i) (stateAngles hm S j)
    rw [stateDif S i j,←neg_sub (rpart w i) (rpart w j)];exact forceA_re am ap _
  have H:=congrArg Complex.re (congrFun S.2 (low i))
  change (w (low i)+t*∑j,pairLog m (dif w i j)).re=(goal t (low i)).re at H
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,E,sum_neg_distrib] at H
  have q:(goal t (low i)).re=0:=by simp [goal,Homotopy.center,period,Complex.mul_re,Complex.mul_im]
  rw [q] at H;change (w (low i)).re=_;linear_combination H
theorem statePhase {N:ℕ}{m t:ℝ}(hm:0≤m){w:Point N}(S:mState m t w)(i:Fin N):
    apart w i+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,forceB m (rpart w i-rpart w j) (apart w i+apart w j))=0:=by
  have E(j:Fin N):(pairLog m (dif w i j)).im= -Real.pi+forceB m (rpart w i-rpart w j) (apart w i+apart w j):=by
    obtain ⟨am,ap⟩:=shifted_angles hm (stateAngles hm S i) (stateAngles hm S j)
    rw [stateDif S i j,←neg_sub (rpart w i) (rpart w j)];exact forceB_im am ap _
  have H:=congrArg Complex.im (congrFun S.2 (low i))
  change (w (low i)+t*∑j,pairLog m (dif w i j)).im=(goal t (low i)).im at H
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.im_sum,E,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  simp [goal,canonical,low,Homotopy.center,period,Complex.mul_im,Complex.mul_re] at H
  change (w (Sum.inl i)).im-Real.pi+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,forceB m (rpart w i-rpart w j) (apart w i+apart w j))=0
  linear_combination H
#print axioms statePaired
#print axioms stateRadial
#print axioms statePhase
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

