import AdS4CFT3.ThermalCausalLines

/-! Recovery of the causal support and commutator from the two edges
of the already constructed position-space Wightman strip. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

lemma stripCosh_components (u y:ℝ):stripCosh (stripZ u y)=
    Complex.ofReal (twocosh u*Real.cos (y/2))+Complex.ofReal (twoSinh u*Real.sin (y/2))*I:=by
  have E:stripZ u y/2=((u/2:ℝ):ℂ)+((y/2:ℝ):ℂ)*I:=by unfold stripZ;push_cast;ring
  rw[stripCosh,E,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_sin];unfold twocosh twoSinh;push_cast;ring
lemma strip_axes (u:ℝ):stripCosh (stripZ u Real.pi)=(twoSinh u:ℂ)*I ∧
    stripCosh (stripZ u (-Real.pi))=(twoSinh u:ℂ)*(-I):=by
  constructor <;> rw[stripCosh_components] <;> simp [neg_div] <;> ring

def halfPhase (x:ℝ):ℂ:=Complex.exp (((Real.pi*x/2:ℝ):ℂ)*I)
lemma axis_powers (d:ℝ){a:ℝ}(h:0<a):((a:ℂ)*I)^((-d:ℝ):ℂ)=Complex.ofReal (a^(-d))*halfPhase (-d) ∧
    ((a:ℂ)*(-I))^((-d:ℝ):ℂ)=Complex.ofReal (a^(-d))*halfPhase d:=by
  constructor
  · rw[Complex.ofReal_mul_cpow h.le,←Complex.ofReal_cpow h.le,Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I,halfPhase];congr 2;push_cast;ring
  · rw[Complex.ofReal_mul_cpow h.le,←Complex.ofReal_cpow h.le,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_neg_I,halfPhase];congr 2;push_cast;ring

lemma stripBlock_even (d u y:ℝ):stripBlock d (stripZ (-u) y)=stripBlock d (stripZ u (-y)):=by
  have Z:stripZ (-u) y= -(stripZ u (-y)):=by unfold stripZ;push_cast;ring
  rw[Z];simp[stripBlock,stripCosh,neg_div]
lemma stripBlock_edges {u:ℝ}(h:0<u)(d:ℝ):
    stripBlock d (stripZ u Real.pi)=Complex.ofReal ((twoSinh u)^(-d))*halfPhase (-d) ∧
    stripBlock d (stripZ u (-Real.pi))=Complex.ofReal ((twoSinh u)^(-d))*halfPhase d:=by
  unfold stripBlock;rw[(strip_axes u).1,(strip_axes u).2];exact axis_powers d (twoSinh_pos h)

lemma phase_jump (d:ℝ):I*(halfPhase (-d)^2-halfPhase d^2)=Complex.ofReal (2*Real.sin (Real.pi*d)):=by
  simp only[halfPhase,pow_two,←Complex.exp_add]
  have A:((Real.pi*(-d)/2:ℝ):ℂ)*I+((Real.pi*(-d)/2:ℝ):ℂ)*I= -((Real.pi*d:ℝ):ℂ)*I:=by push_cast;ring
  have B:((Real.pi*d/2:ℝ):ℂ)*I+((Real.pi*d/2:ℝ):ℂ)*I=((Real.pi*d:ℝ):ℂ)*I:=by push_cast;ring
  rw[A,B,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_sin];push_cast;linear_combination -(2*Complex.sin ((Real.pi:ℂ)*d))*Complex.I_sq

def positionJump (d r t:ℝ):ℂ:=I*(stripPrimary d r (stripZ t Real.pi)-stripPrimary d r (stripZ t (-Real.pi)))
lemma positive_sinh_product (t r:ℝ):twoSinh (t+r)*twoSinh (t-r)=2*(Real.cosh t-Real.cosh r):=by
  let a:=(t+r)/2;let b:=(t-r)/2
  have A:a+b=t:=by unfold a b;ring
  have B:a-b=r:=by unfold a b;ring
  rw[←A,←B,Real.cosh_add,Real.cosh_sub];unfold twoSinh a b;ring_nf

/-- The i times commutator has the power-law interior and no spacelike
support. The light cone itself is not assigned a pointwise value here. -/
theorem timelike_jump {r t:ℝ}(hr:0≤r)(ht:r<t)(d:ℝ):
    positionJump d r t=Complex.ofReal ((2*Real.sin (Real.pi*d))*(2*(Real.cosh t-Real.cosh r))^(-d)):=by
  have P:0<t+r:=by linarith
  have Q:0<t-r:=by linarith
  obtain ⟨A,B⟩:=stripBlock_edges P d;obtain ⟨C,D⟩:=stripBlock_edges Q d
  unfold positionJump stripPrimary;rw[(shifted_args t Real.pi r).1,(shifted_args t Real.pi r).2,(shifted_args t (-Real.pi) r).1,(shifted_args t (-Real.pi) r).2,A,B,C,D,←positive_sinh_product,Real.mul_rpow (twoSinh_pos P).le (twoSinh_pos Q).le,Complex.ofReal_mul,←phase_jump,Complex.ofReal_mul];ring

theorem spacelike_jump {r t:ℝ}(ht:0≤t)(hr:t<r)(d:ℝ):positionJump d r t=0:=by
  have P:0<t+r:=by linarith
  have Q:0<r-t:=by linarith
  obtain ⟨A,B⟩:=stripBlock_edges P d;obtain ⟨C,D⟩:=stripBlock_edges Q d
  unfold positionJump stripPrimary;rw[(shifted_args t Real.pi r).1,(shifted_args t Real.pi r).2,(shifted_args t (-Real.pi) r).1,(shifted_args t (-Real.pi) r).2,A,B,show t-r=-(r-t) by ring,stripBlock_even,stripBlock_even,neg_neg,C,D];ring

lemma fixed_edge_continuity {u:ℝ}(h:u≠0)(d:ℝ):
    ContinuousAt (fun σ:ℝ=>stripBlock d (stripZ u σ)) Real.pi ∧ ContinuousAt (fun σ:ℝ=>stripBlock d (stripZ u σ)) (-Real.pi):=by
  have N:twoSinh u≠0:=by intro E;unfold twoSinh at E;have T:= (mul_eq_zero.mp E).resolve_left (by norm_num:(2:ℝ)≠0);rw[Real.sinh_eq_zero] at T;exact h (by linarith)
  have M:Continuous (fun σ:ℝ=>stripCosh (stripZ u σ)):=by unfold stripCosh stripZ;fun_prop
  constructor
  · exact (continuousAt_cpow_const (b:=((-d:ℝ):ℂ)) (Complex.mem_slitPlane_iff.mpr (Or.inr (by rw[(strip_axes u).1];simpa [Complex.mul_im] using N)))).comp (x:=Real.pi) (f:=fun σ=>stripCosh (stripZ u σ)) M.continuousAt
  · exact (continuousAt_cpow_const (b:=((-d:ℝ):ℂ)) (Complex.mem_slitPlane_iff.mpr (Or.inr (by rw[(strip_axes u).2];simpa [Complex.mul_im] using N)))).comp (x:=-Real.pi) (f:=fun σ=>stripCosh (stripZ u σ)) M.continuousAt

/-- At non-null separation these values are bona fide position-space limits
of the same holomorphic Wightman strip from its interior. -/
theorem position_edge_limits {r t:ℝ}(h:t+r≠0)(k:t-r≠0)(d:ℝ):
    Tendsto (fun σ:ℝ=>stripPrimary d r (stripZ t σ)) (𝓝[<] Real.pi) (𝓝 (stripPrimary d r (stripZ t Real.pi))) ∧
    Tendsto (fun σ:ℝ=>stripPrimary d r (stripZ t σ)) (𝓝[>] (-Real.pi)) (𝓝 (stripPrimary d r (stripZ t (-Real.pi)))):=by
  have E(σ:ℝ):stripPrimary d r (stripZ t σ)=stripBlock d (stripZ (t+r) σ)*stripBlock d (stripZ (t-r) σ):=by rw[stripPrimary,(shifted_args t σ r).1,(shifted_args t σ r).2]
  simp only[E]
  obtain ⟨A,B⟩:=fixed_edge_continuity h d;obtain ⟨C,D⟩:=fixed_edge_continuity k d
  exact ⟨(A.mul C).tendsto.mono_left nhdsWithin_le_nhds,(B.mul D).tendsto.mono_left nhdsWithin_le_nhds⟩

#print axioms timelike_jump
#print axioms position_edge_limits
end
end AdS4CFT3.Scalar.Thermal
