import AdS4CFT3.TwistedIndependentContinuation
/-! # Baryonic flavor at fixed physical topological fugacity
Two opposite imaginary target constants encode a third independent chemical
potential without silently moving the topological fugacity. The anti-linear
symmetry remains exact. Its real equations are unchanged; its angle equations
are centered at δ/2 rather than zero. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Set Chamber Chamber.Homotopy Independent
def twist {N:ℕ}(δ:ℝ)(u:Cartan N):ℂ:=match u with
  | .inl _=>Strip.imShift (δ/2)
  | .inr _=> -Strip.imShift (δ/2)
def State {N:ℕ}(p:Region)(t δ:ℝ)(w:Point N):Prop:=space p w ∧ mResidual p (t,w)=twist δ
theorem zeroState {N:ℕ}{p:Region}{t:ℝ}{w:Point N}:State p t 0 w↔mState p t w:=by
  have E:(twist (N:=N) 0)=0:=by funext u;cases u <;>simp [twist,Strip.imShift]
  simp only [State,mState,mResidual,E,sub_eq_zero]
theorem eqField {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w)(u:Cartan N):mField p t w u=goal t u+twist δ u:=by
  have e:=congrFun S.2 u;change mField p t w u-goal t u=twist δ u at e;linear_combination e
theorem reflection {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w):w=reflect w:=by
  have rev(u:Cartan N):bar (twist δ (exch N u))=twist δ u:=by
    have c:bar (Strip.imShift (δ/2))= -Strip.imShift (δ/2):=by unfold bar Strip.imShift;rw [map_mul,Complex.conj_ofReal,Complex.conj_I];ring
    cases u with
    | inl i=>change bar (-Strip.imShift (δ/2))=Strip.imShift (δ/2);rw [show bar (-Strip.imShift (δ/2))= -bar (Strip.imShift (δ/2)) from map_neg _ _,c,neg_neg]
    | inr i=>exact c
  have Y:space p (reflect w):=by intro i j;rw [dif_reflect];exact flip_window (S.1 j i)
  apply fieldInj p t S.1 Y;funext u
  have g:=residual_reflect (t:=t) S.1 u
  have e:=congrFun S.2 (exch N u);change mField p t w (exch N u)-goal t (exch N u)=twist δ (exch N u) at e
  rw [e,rev] at g;linear_combination (eqField S u)-g
theorem highEq {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w)(i:Fin N):w (high i)=bar (w (low i))+period:=congrFun (reflection S) (high i)
theorem angles {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w)(i:Fin N):apart w i∈Set.Ioo (lower p/2) (upper p/2):=by
  have h:=S.1 i i;change lower p< -(w (high i)-w (low i)).im ∧ -(w (high i)-w (low i)).im<upper p at h
  rw [highEq S i] at h;simp [bar,period,Complex.mul_im] at h;unfold apart;constructor <;>linarith [h.1,h.2]
theorem halfOk {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w)(i j:Fin N):allowed p (apart w i+apart w j):=by
  have l:=angles S i;have u:=angles S j;exact ⟨by linarith [l.1,u.1],by linarith [l.2,u.2]⟩
theorem pairedDif {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w)(i j:Fin N):dif w i j=sa (rpart w j-rpart w i) (apart w i+apart w j):=by
  unfold dif;rw [highEq S j];apply Complex.ext <;>simp [rpart,apart,sa,bar,period,Complex.mul_re,Complex.mul_im] <;>ring
theorem radialEq {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w)(i:Fin N):
    rpart w i=t*(∑j,radK p (rpart w i-rpart w j) (apart w i+apart w j)):=by
  have E(j:Fin N):(logChi p (dif w i j)).re= -radK p (rpart w i-rpart w j) (apart w i+apart w j):=by
    rw [pairedDif S i j,←neg_sub (rpart w i) (rpart w j)];exact raw_re (halfOk S i j) _
  have H:=congrArg Complex.re (eqField S (low i))
  change (w (low i)+t*∑j,logChi p (dif w i j)).re=(goal t (low i)+Strip.imShift (δ/2)).re at H
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,E,sum_neg_distrib] at H
  have q:(goal t (low i)).re=0:=by simp [goal,Homotopy.center,period,Complex.mul_re,Complex.mul_im]
  have r:(Strip.imShift (δ/2)).re=0:=by simp [Strip.imShift,Complex.mul_re]
  rw [q,r] at H;change (w (low i)).re=_;linear_combination H
theorem angleEq {N:ℕ}{p:Region}{t δ:ℝ}{w:Point N}(S:State p t δ w)(i:Fin N):
    apart w i-δ/2+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,phK p (rpart w i-rpart w j) (apart w i+apart w j))=0:=by
  have E(j:Fin N):(logChi p (dif w i j)).im= -Real.pi+phK p (rpart w i-rpart w j) (apart w i+apart w j):=by
    rw [pairedDif S i j,←neg_sub (rpart w i) (rpart w j)];exact raw_im (halfOk S i j) _
  have H:=congrArg Complex.im (eqField S (low i))
  change (w (low i)+t*∑j,logChi p (dif w i j)).im=(goal t (low i)+Strip.imShift (δ/2)).im at H
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.im_sum,E,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  simp [goal,canonical,low,Homotopy.center,period,Strip.imShift,Complex.mul_im,Complex.mul_re] at H
  change (w (Sum.inl i)).im-Real.pi-δ/2+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,phK p (rpart w i-rpart w j) (apart w i+apart w j))=0
  linear_combination H
#print axioms reflection
#print axioms angleEq
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
