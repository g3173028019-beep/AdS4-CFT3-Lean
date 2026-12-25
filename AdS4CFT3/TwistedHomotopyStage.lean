import AdS4CFT3.TwistedHomotopyKernels
/-! # Exact principal-log homotopy and the invariant real chamber
At time 0 its unique zero is w=πi in both gauge groups. At time 1 the
system is exactly the canonical labelled ABJM Bethe equation. At positive
time, the previously proven global injectivity survives rescaling; the
anti-linear branch symmetry forces every zero into the paired chart. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set
def center:ℂ:=(Real.pi:ℂ)*I
def row {N:ℕ}(w:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>∑j,L (dif w i j)
  | .inr j=>∑i,L (dif w i j)
def field {N:ℕ}(t:ℝ)(w:Point N)(u:Cartan N):ℂ:=w u+t*row w u
def goal {N:ℕ}(t:ℝ)(u:Cartan N):ℂ:=center+t*((canonical u:ℂ)*period-center)
def State {N:ℕ}(t:ℝ)(w:Point N):Prop:=chamber w ∧ field t w=goal t
def rpart {N:ℕ}(w:Point N)(i:Fin N):ℝ:=(w (low i)).re
def apart {N:ℕ}(w:Point N)(i:Fin N):ℝ:=(w (low i)).im-Real.pi
theorem log_row {N:ℕ}(k:ℝ)(w:Point N)(u:Cartan N):logged k w u=(k:ℂ)*w u+row w u:=by cases u <;>rfl
theorem initial (N:ℕ):State 0 (fun _:Cartan N=>center):=by
  constructor
  · intro i j;change InStrip (center-center);rw [sub_self];simpa [InStrip] using Real.pi_pos
  · funext u;simp [field,goal]
theorem final_label {N:ℕ}{w:Point N}(S:State 1 w):label 1 w canonical:=by
  intro u;have e:=congrFun S.2 u
  change logged 1 w u=(canonical u:ℂ)*period;rw [log_row]
  simpa [field,goal] using e
theorem scaled_field {N:ℕ}{t:ℝ}(ht:t≠0)(w:Point N)(u:Cartan N):field t w u=t*logged (1/t) w u:=by
  rw [log_row,field];push_cast;field_simp [show (t:ℂ)≠0 by exact_mod_cast ht] <;>ring
theorem stage_inj {N:ℕ}(t:ℝ):Set.InjOn (field (N:=N) t) {w|chamber w}:=by
  intro a ha b hb eq;by_cases z:t=0
  · subst t;simpa [field,funext_iff] using eq
  · apply branch_injective (k:=1/t) (div_ne_zero one_ne_zero z) ha hb
    funext u;have e:=congrFun eq u;rw [scaled_field z,scaled_field z] at e
    exact mul_left_cancel₀ (by exact_mod_cast z:(t:ℂ)≠0) e
private theorem row_reflect {N:ℕ}{w:Point N}(h:chamber w)(u:Cartan N):
    row (reflect w) u=bar (row w (exch N u))-(N:ℂ)*period:=by
  have E:=logged_reflect 0 h u
  simp only [Nat.cast_zero,log_row,Complex.ofReal_zero,zero_mul,zero_add,zero_sub,neg_mul] at E
  exact E
private theorem canonical_exch {N:ℕ}(u:Cartan N):canonical (exch N u)=1-(N:ℤ)-canonical u:=by
  cases u with
  | inl i=>have e:=canonical_complementary N i;change _=_ at e ⊢;exact eq_sub_of_add_eq' e
  | inr i=>have e:=canonical_complementary N i;exact eq_sub_of_add_eq e
theorem stage_paired {N:ℕ}{t:ℝ}{w:Point N}(S:State t w):w=reflect w:=by
  have eq(u:Cartan N):field t (reflect w) u=goal t u:=by
    have e:=congrFun S.2 (exch N u)
    have q:=congrArg (starRingEnd ℂ) e
    simp only [field,goal,map_add,map_sub,map_mul,map_intCast,Complex.conj_ofReal] at q
    rw [field,reflect,row_reflect S.1 u,goal]
    rw [canonical_exch] at q
    simp only [period,center,bar] at q ⊢;push_cast at q;simp only [map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal] at q
    linear_combination q
  exact stage_inj t S.1 (reflect_chamber S.1) (S.2.trans (funext eq).symm)
theorem high_im {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):
    w (high i)=bar (w (low i))+period:=congrFun (stage_paired S) (high i)
theorem angles {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):
    apart w i∈Ioo (-(Real.pi/4)) (Real.pi/4):=by
  have h:=S.1 i i
  change -(Real.pi/2)<(w (high i)-w (low i)).im ∧ (w (high i)-w (low i)).im<Real.pi/2 at h
  rw [high_im S i] at h;simp [bar,period,Complex.mul_im] at h
  unfold apart;constructor <;>linarith [h.1,h.2]
theorem halfangles {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j:Fin N):angle (apart w i+apart w j):=by
  obtain ⟨l,h⟩:=angles S i;obtain ⟨l',h'⟩:=angles S j;exact ⟨by linarith,by linarith⟩
theorem paired_dif {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i j:Fin N):dif w i j=sa (rpart w j-rpart w i) (apart w i+apart w j):=by
  unfold dif;rw [high_im S j];apply Complex.ext <;>simp [rpart,apart,sa,bar,period,Complex.mul_re,Complex.mul_im] <;>ring
theorem real_eq {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):
    rpart w i=t*(∑j,A (rpart w i-rpart w j) (apart w i+apart w j)):=by
  have E(i j:Fin N):(L (dif w i j)).re= -A (rpart w i-rpart w j) (apart w i+apart w j):=by
    rw [paired_dif S i j,←neg_sub (rpart w j) (rpart w i),A_even,A_from_log (halfangles S i j),neg_neg]
  have H:=congrArg Complex.re (congrFun S.2 (low i))
  change (w (low i)+t*∑j,L (dif w i j)).re=(goal t (low i)).re at H
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,E,sum_neg_distrib] at H
  have q:(goal t (low i)).re=0:=by simp [goal,center,period,Complex.mul_re,Complex.mul_im]
  rw [q] at H;change (w (low i)).re=_;linear_combination H
theorem imag_eq {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):
    apart w i+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,B (rpart w i-rpart w j) (apart w i+apart w j))=0:=by
  have E(i j:Fin N):(L (dif w i j)).im= -Real.pi+B (rpart w i-rpart w j) (apart w i+apart w j):=by
    rw [paired_dif S i j,←neg_sub (rpart w j) (rpart w i),B_odd (halfangles S i j)];unfold B;ring
  have H:=congrArg Complex.im (congrFun S.2 (low i))
  change (w (low i)+t*∑j,L (dif w i j)).im=(goal t (low i)).im at H
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.im_sum,E,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  simp [goal,canonical,low,center,period,Complex.mul_im,Complex.mul_re] at H
  change (w (Sum.inl i)).im-Real.pi+t*((2*(i:ℝ)+1-N)*Real.pi+∑j,B (rpart w i-rpart w j) (apart w i+apart w j))=0
  linear_combination H
#print axioms stage_paired
#print axioms imag_eq
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
