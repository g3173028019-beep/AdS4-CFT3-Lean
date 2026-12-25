import AdS4CFT3.TwistedChamberCounting
/-! # The level-one root labels exhaust exactly N integer slots
Right-half scattering maps to the lower half-plane under the Cayley transform.
The continuous *unwrapped* pair phase therefore lies in (−2π,0). With
0<Im log x<2π and k=1, each row label is one of precisely 1−N,…,0. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open Complex Finset Set
def physicalChart {N:ℕ}(w:Point N):Prop:=∀u,(w u).im∈Ioo 0 (2*Real.pi)
theorem sharp_phase {a:ℂ}(ha:InStrip a):(L a).im∈Ioo (-(2*Real.pi)) 0:=by
  let z:=Complex.exp a;let u:=1-I*z;let v:=1+I*z
  have hz:0<z.re:=inside ha
  obtain ⟨nu,nv⟩:=right_regular hz
  have qi:u.arg<0:=Complex.arg_neg_iff.mpr (by dsimp [u];simp [Complex.mul_im];exact hz)
  have qj:0≤v.arg:=Complex.arg_nonneg_iff.mpr (by dsimp [v];simp [Complex.mul_im];exact hz.le)
  have p:-(2*Real.pi)<u.arg-v.arg:=by linarith [Complex.neg_pi_lt_arg u,Complex.arg_le_pi v]
  have sn:Real.sin (u.arg-v.arg)<0:=by
    have num:u.im*v.re-u.re*v.im= -2*z.re:=by simp [u,v,Complex.mul_im,Complex.mul_re];ring
    rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg nu,Complex.cos_arg nv,
      div_mul_div_comm,div_mul_div_comm,←sub_div,num]
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos (norm_pos_iff.mpr nu) (norm_pos_iff.mpr nv))
  have q: -Real.pi<u.arg-v.arg:=by
    by_contra! bad
    have e:=Real.sin_nonneg_of_mem_Icc (x:=u.arg-v.arg+2*Real.pi) ⟨by linarith,by linarith⟩
    rw [Real.sin_add_two_pi] at e;linarith
  change -(2*Real.pi)<(L a).im ∧ (L a).im<0
  have E:(L a).im=2*(u.arg-v.arg):=by simp [L,u,v,z,Complex.mul_im,Complex.log_im]
  rw [E];constructor <;>linarith
theorem level_one_band {N:ℕ}{w:Point N}{n:Cartan N→ℤ}(hw:chamber w)(c:physicalChart w)(hn:label 1 w n)(u:Cartan N):
    -(N:ℤ)<n u ∧ n u≤0:=by
  have range (f:Fin N→ℂ)(e:∀j,(f j).im∈Ioo (-(2*Real.pi)) 0):
      -(2*Real.pi)*(N:ℝ)≤(∑j,f j).im ∧ (∑j,f j).im≤0:=by
    rw [Complex.im_sum];constructor
    · have hh:=sum_le_sum (s:=univ) (fun j _=>(e j).1.le)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using hh
    · exact sum_nonpos fun j _=>(e j).2.le
  have bounds:(-(N:ℝ))*(2*Real.pi)<(logged 1 w u).im ∧ (logged 1 w u).im<2*Real.pi:=by
    have hc:=c u;cases u with
    | inl i=>
      have q:=range (fun j=>L (dif w i j)) (fun j=>sharp_phase (hw i j))
      simp only [logged,Complex.ofReal_one,one_mul,Complex.add_im];constructor <;>nlinarith [hc.1,hc.2,q.1,q.2]
    | inr j=>
      have q:=range (fun i=>L (dif w i j)) (fun i=>sharp_phase (hw i j))
      simp only [logged,Complex.ofReal_one,one_mul,Complex.add_im];constructor <;>nlinarith [hc.1,hc.2,q.1,q.2]
  have H:(((n u:ℤ):ℂ)*(2*(Real.pi:ℂ)*I)).im=(n u:ℝ)*(2*Real.pi):=by simp [Complex.mul_im,Complex.mul_re]
  have pos:0<2*Real.pi:=by positivity
  rw [show (1:ℝ)=((1:ℕ):ℝ) by norm_num,hn u,H] at bounds
  have lo:-(N:ℝ)<(n u:ℝ):=lt_of_mul_lt_mul_right bounds.1 pos.le
  have up:(n u:ℝ)<1:=lt_of_mul_lt_mul_right (show (n u:ℝ)*(2*Real.pi)<1*(2*Real.pi) by simpa using bounds.2) pos.le
  exact ⟨by exact_mod_cast lo,by have H':n u<1:=by exact_mod_cast up
                                 omega⟩
#print axioms level_one_band
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber
