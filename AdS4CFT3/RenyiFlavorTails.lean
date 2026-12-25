import AdS4CFT3.RenyiFlavorSaddle
/-! # Gluing the two saturated phase tails and vacuum to the ABJM saddle -/
noncomputable section
namespace AdS4CFT3.Renyi.FlavorMatrix
open Real Set
variable (p:Trial)
lemma left_rule {x:ℝ}(hl: -1/p.b≤x)(hr:x≤ -1/p.a):Cert p x (leftY p x) (-p.b):=by
  have b:=p.pb;have a:=p.pb.trans p.ab;have d:=p.pd;have c:=p.pd.trans p.cd
  have sep:-p.b≤p.d:=by linarith
  have hD:=dpos p (le_refl (-p.b)) sep
  have n:0≤1+p.b*x:=by have z:=(div_le_iff₀ b).mp hl;linarith
  have y:0≤leftY p x:=div_nonneg n hD.le
  have eq:x*(-p.b)+leftY p x*D p (-p.b)=1:=by unfold leftY;field_simp [hD.ne'] <;> ring
  have de:x-leftY p x*(w p+2*(-p.b))=(1+p.a*x)/(p.a-p.b):=by
    have t:=ends p
    rw [show w p+2*(-p.b)= -((p.b+p.c)*(p.b+p.d)) by linarith [t.2.2.1]];unfold leftY;rw [t.1]
    field_simp [(sub_pos.mpr p.ab).ne',(add_pos b c).ne',(add_pos b d).ne'] <;> ring
  refine ⟨y,le_rfl,sep,by rw [eq];linarith,by rw [eq];ring,?_⟩
  intro u hu;rw [de];have z:=(le_div_iff₀ a).mp hr
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr p.ab).le) (sub_nonneg.mpr hu.1)
lemma right_rule {x:ℝ}(hl:1/p.c≤x)(hr:x≤1/p.d):Cert p x (rightY p x) p.d:=by
  have b:=p.pb;have a:=p.pb.trans p.ab;have d:=p.pd;have c:=p.pd.trans p.cd
  have sep:-p.b≤p.d:=by linarith
  have hD:=dpos p sep (le_refl p.d)
  have n:0≤1-p.d*x:=by have z:=(le_div_iff₀ d).mp hr;linarith
  have y:0≤rightY p x:=div_nonneg n hD.le
  have eq:x*p.d+rightY p x*D p p.d=1:=by unfold rightY;field_simp [hD.ne'] <;> ring
  have de:x-rightY p x*(w p+2*p.d)=(p.c*x-1)/(p.c-p.d):=by
    have t:=ends p
    rw [show w p+2*p.d=(p.a+p.d)*(p.b+p.d) by linarith [t.2.2.2.1]];unfold rightY;rw [t.2.1]
    field_simp [(sub_pos.mpr p.cd).ne',(add_pos a d).ne',(add_pos b d).ne'] <;> ring
  refine ⟨y,sep,le_rfl,by rw [eq];linarith,by rw [eq];ring,?_⟩
  intro u hu;rw [de];have z:=(div_le_iff₀ c).mp hl
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (sub_pos.mpr p.cd).le) (sub_nonpos.mpr hu.2)
lemma vac_left {x:ℝ}(h:x≤ -1/p.b):Cert p x 0 (-p.b):=by
  have b:=p.pb;have d:=p.pd
  have h':= (le_div_iff₀ b).mp h
  have hn:x≤0:=h.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) b.le)
  refine ⟨le_rfl,le_rfl,by linarith,by simp;linarith,by simp,?_⟩
  intro u hu;simp only [zero_mul,sub_zero];exact mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hu.1)
lemma vac_right {x:ℝ}(h:1/p.d≤x):Cert p x 0 p.d:=by
  have b:=p.pb;have d:=p.pd
  have h':= (div_le_iff₀ d).mp h
  have hn:0≤x:=(div_nonneg (by norm_num) d.le).trans h
  refine ⟨le_rfl,by linarith,le_rfl,by simp;linarith,by simp,?_⟩
  intro u hu;simp only [zero_mul,sub_zero];exact mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hu.2)
def density(x:ℝ):=if x< -1/p.b then 0 else if x< -1/p.a then leftY p x else if x≤1/p.c then midY p x else if x≤1/p.d then rightY p x else 0
def phase(x:ℝ):=if x< -1/p.a then -p.b else if x≤1/p.c then midV p x else p.d
lemma ordered:-1/p.b< -1/p.a ∧ -1/p.a<1/p.c ∧ 1/p.c<1/p.d:=by
  have b:=p.pb;have a:=p.pb.trans p.ab;have d:=p.pd;have c:=p.pd.trans p.cd
  constructor
  · rw [div_lt_div_iff₀ b a];linarith [p.ab]
  · exact ⟨lt_trans (div_neg_of_neg_of_pos (by norm_num) a) (one_div_pos.mpr c),(one_div_lt_one_div_of_lt d p.cd)⟩
theorem global_cert(x:ℝ):Cert p x (density p x) (phase p x):=by
  obtain ⟨o₁,o₂,o₃⟩:=ordered p
  unfold density phase
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    <;> first | exact vac_left p (by linarith) | exact left_rule p (by linarith) (by linarith) | exact central p (by linarith) (by linarith) |
       exact right_rule p (by linarith) (by linarith) | exact vac_right p (by linarith) | exfalso;linarith
theorem pointwise_minmax(x t u:ℝ)(ht:0≤t)(hu:u∈Icc (-p.b) p.d):
    obj p x (density p x) u≤obj p x (density p x) (phase p x) ∧
    obj p x (density p x) (phase p x)≤obj p x t (phase p x):=saddle_of p (global_cert p x) hu ht
end AdS4CFT3.Renyi.FlavorMatrix
