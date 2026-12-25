import AdS4CFT3.MellinPole
import AdS4CFT3.MellinWeights

/-! # Spin-one and spin-two N=8 Mellin exchanges
Exact descendant sums are reduced to the scalar sum with two explicitly
evaluated moments. All division in the physical statements is restricted to
nonzero denominators; the original sums also converge at the removable
points s=0,-2 of the closed formula. -/
namespace AdS4CFT3.MellinSpin
open MellinScalarTower MellinPole MellinWeights Set Filter Real
open scoped Topology
noncomputable section
abbrev p (m:ℕ) :ℂ:=pole m
def Regular (s:ℂ) :=∀m,s≠p m
def vterm (s w:ℂ) (m:ℕ):=w/p m*term s m
def gterm (s w:ℂ) (m:ℕ):=3*N (p m) s w/(p m*(p m+2))*term s m
def V (s w:ℂ):=∑'m,vterm s w m
def G (s w:ℂ):=∑'m,gterm s w m

def A (s w:ℂ):=N s s w/(s*(s+2))
def B (s w:ℂ):=(s^2+w^2)/s
def C (s w:ℂ):=-(s^2+4*s+w^2)/(s+2)

theorem rational (q s w:ℂ) (hq:q≠0) (hq':q+2≠0) (hs:s≠0) (hs':s+2≠0) (h:s-q≠0) :
    w/q/(s-q)=w/s*(1/(s-q)+1/q) ∧
    N q s w/(q*(q+2))/(s-q)=A s w/(s-q)+B s w/q+C s w/(q+2) := by
  unfold N A B C MellinWeights.N
  constructor <;>field_simp [hq,hq',hs,hs',h] <;>ring

theorem cm₁ : HasSum (fun m:ℕ=>(weight m:ℂ)/p m) ((π:ℂ)/2) :=by exact_mod_cast moment₁
theorem cm₃ : HasSum (fun m:ℕ=>(weight m:ℂ)/(p m+2)) ((π:ℂ)/4) :=by simpa only [p,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat] using (Complex.hasSum_ofReal.mpr moment₃)
theorem pn (m:ℕ) : p m≠0:=by unfold p;exact_mod_cast (pole_pos m).ne'
theorem pn' (m:ℕ) : p m+2≠0:=by unfold p;exact_mod_cast (show pole m+2≠0 by have:=pole_pos m;linarith)

theorem vector_closed {s w:ℂ} (hs:s≠0) (hr:Regular s) : V s w=w/s*(F s+(π:ℂ)/2) := by
  apply HasSum.tsum_eq
  have hh:=((summable s).hasSum.add cm₁).mul_left (w/s)
  apply hh.congr_fun;intro m
  simp only [vterm,term]
  have hp:=pn m;have ht:=sub_ne_zero.mpr (hr m)
  field_simp [hp,ht,hs] <;>ring

theorem grav_closed {s w:ℂ} (hs:s≠0) (hs':s+2≠0) (hr:Regular s) :
    G s w=3*(A s w*F s+B s w*((π:ℂ)/2)+C s w*((π:ℂ)/4)) := by
  apply HasSum.tsum_eq
  have hh:=((((summable s).hasSum.mul_left (A s w)).add (cm₁.mul_left (B s w))).add (cm₃.mul_left (C s w))).mul_left 3
  apply hh.congr_fun;intro m
  simp only [gterm,term]
  have e:=(rational (p m) s w (pn m) (pn' m) hs hs' (sub_ne_zero.mpr (hr m))).2
  linear_combination 3*(weight m:ℂ)*e

theorem parity (s w:ℂ) : V s (-w)= -V s w ∧ G s (-w)=G s w := by
  constructor
  · unfold V;rw [←tsum_neg];apply tsum_congr;intro m;unfold vterm;ring
  · unfold G;apply tsum_congr;intro m;unfold gterm N;ring

theorem summable_all (s w:ℂ) : Summable (vterm s w) ∧ Summable (gterm s w) := by
  have ip (m:ℕ) : ‖(p m)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pole_pos m)]
    apply inv_le_one_of_one_le₀;unfold pole;have:=Nat.cast_nonneg (α:=ℝ) m;linarith
  have iq (m:ℕ) : ‖(p m+2)⁻¹‖≤1 := by
    rw [show p m+2=((pole m+2:ℝ):ℂ) by push_cast;rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by have:=pole_pos m;linarith)]
    apply inv_le_one_of_one_le₀;have:=pole_pos m;linarith
  have ib (m:ℕ) : ‖N (p m) s w/(p m*(p m+2))‖ ≤ 1+‖4*s‖+‖2*s^2+2*w^2‖ := by
    have eqn : N (p m) s w/(p m*(p m+2))=1+(-4*s)*(p m+2)⁻¹+(2*s^2+2*w^2)*(p m)⁻¹*(p m+2)⁻¹ :=by
      unfold N;field_simp [pn m,pn' m] <;>ring
    rw [eqn]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      rw [norm_one,norm_mul,neg_mul,norm_neg]
      simpa only [add_comm] using add_le_add_left (mul_le_of_le_one_right (norm_nonneg (4*s)) (iq m)) 1
    · rw [norm_mul,norm_mul];exact (mul_le_of_le_one_right (by positivity) (iq m)).trans (mul_le_of_le_one_right (norm_nonneg _) (ip m))
  constructor
  · apply Summable.of_norm_bounded ((summable s).norm.mul_left ‖w‖)
    intro m;unfold vterm;rw [div_eq_mul_inv,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (ip m)) (norm_nonneg _)
  · apply Summable.of_norm_bounded ((summable s).norm.mul_left (‖(3:ℂ)‖*(1+‖4*s‖+‖2*s^2+2*w^2‖)))
    intro m;unfold gterm;rw [mul_div_assoc,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ib m) (norm_nonneg _)) (norm_nonneg _)

#print axioms grav_closed
#print axioms summable_all
end
end AdS4CFT3.MellinSpin
