import AdS4CFT3.ProjectiveKKMetric
/-! Differentiation of genuine separated wavefunctions in moment/angle
coordinates. The exponents may be real locally; global single-valued
polynomial states will specialize them to half-sums and integer differences. -/
noncomputable section
namespace AdS4CFT3.ProjectiveLandauWaves
open ToricGram HopfMetric ProjectiveKKMetric Complex Filter
open scoped BigOperators Topology
abbrev Fun (n:ℕ):=Vec n→Vec n→ℂ
def Regular {n:ℕ} (t:Vec n):Prop:=(∀i,0<t i) ∧ 0<head t
def move {n:ℕ} (t:Vec n) (i:Fin n) (s:ℝ):Vec n:=fun j=>t j+if i=j then s else 0
@[simp] theorem move_zero {n:ℕ} (t:Vec n) (i:Fin n):move t i 0=t:=by funext j;simp [move]
theorem head_move {n:ℕ} (t:Vec n) (i:Fin n) (s:ℝ):head (move t i s)=head t-s:=by simp [move,head,Finset.sum_add_distrib];ring
theorem line {n:ℕ} (t:Vec n) (i j:Fin n):HasDerivAt (fun s:ℝ=>move t i s j) (if i=j then 1 else 0) 0:=by
  by_cases h:i=j <;> simp only [move,h,ite_true,ite_false,add_zero]
  · simpa using (hasDerivAt_id (0:ℝ)).const_add (t j)
  · exact hasDerivAt_const _ _
theorem regular_near {n:ℕ} {t:Vec n} (h:Regular t) (i:Fin n):∀ᶠ s:ℝ in 𝓝 0,Regular (move t i s):=by
  have C (j):∀ᶠ s:ℝ in 𝓝 0,0<move t i s j:=continuousAt_const.eventually_lt (line t i j).continuousAt (by simpa using h.1 j)
  have H:∀ᶠ s:ℝ in 𝓝 0,s<head t:=eventually_lt_nhds h.2
  filter_upwards [eventually_all.mpr C,H] with s hs hh;exact ⟨hs,by rw [head_move];linarith⟩
def logAmp {n:ℕ} (u:ℝ) (d t:Vec n):ℝ:=u*Real.log (head t)+∑j,d j*Real.log (t j)
def phase {n:ℕ} (m p:Vec n):ℝ:=∑j,m j*p j
def wave {n:ℕ} (u:ℝ) (d m:Vec n):Fun n:=fun t p=>(Real.exp (logAmp u d t):ℂ)*expz (phase m p)
theorem log_prime {n:ℕ} (u:ℝ) (d t:Vec n) (h:Regular t) (i:Fin n):
    HasDerivAt (fun s=>logAmp u d (move t i s)) (logGradient t d u i) 0:=by
  have hd:HasDerivAt (fun s:ℝ=>head (move t i s)) (-1) 0:=by simp_rw [head_move];simpa using (hasDerivAt_const (0:ℝ) (head t)).fun_sub (hasDerivAt_id _)
  have hD:HasDerivAt (fun s:ℝ=>∑j,d j*Real.log (move t i s j)) (d i/t i) 0:=by
    have e:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>((line t i j).log (by simpa using (h.1 j).ne')).const_mul (d j))
    convert e using 1
    simp only [move_zero,ite_div,one_div,zero_div,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true];ring
  convert ((hd.log (by simpa using h.2.ne')).const_mul u).fun_add hD using 1
  all_goals first | rfl | (simp [logGradient,div_eq_mul_inv];ring)
theorem wave_radial {n:ℕ} (u:ℝ) (d m t p:Vec n) (h:Regular t) (i:Fin n):
    HasDerivAt (fun s=>wave u d m (move t i s) p) ((logGradient t d u i:ℂ)*wave u d m t p) 0:=by
  have e:=(((log_prime u d t h i).exp).ofReal_comp).mul_const (expz (phase m p))
  convert e using 1
  all_goals first | rfl | (simp only [wave,move_zero,Complex.ofReal_mul];ring)
theorem phase_move {n:ℕ} (m p:Vec n) (i:Fin n) (s:ℝ):phase m (move p i s)=phase m p+s*m i:=by
  simp [phase,move,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]
theorem wave_angular {n:ℕ} (u:ℝ) (d m t p:Vec n) (i:Fin n):
    HasDerivAt (fun s=>wave u d m t (move p i s)) ((I*(m i:ℂ))*wave u d m t p) 0:=by
  have A:HasDerivAt (fun s:ℝ=>phase m (move p i s)) (m i) 0:=by simp_rw [phase_move];simpa using ((hasDerivAt_id (0:ℝ)).mul_const (m i)).const_add (phase m p)
  have E:HasDerivAt (fun s=>expz (phase m (move p i s))) ((m i:ℂ)*(I*expz (phase m p))) 0:=by
    simpa only [Function.comp_def,move_zero,Complex.real_smul] using (expz_deriv _).scomp 0 A
  convert E.const_mul (Real.exp (logAmp u d t):ℂ) using 1
  all_goals first | rfl | (dsimp only [wave];ring)
def dt {n:ℕ} (f:Fun n) (i:Fin n) (t p:Vec n):ℂ:=deriv (fun s=>f (move t i s) p) 0
def dp {n:ℕ} (f:Fun n) (i:Fin n) (t p:Vec n):ℂ:=deriv (fun s=>f t (move p i s)) 0
def cov {n:ℕ} (q:ℝ) (f:Fun n) (i:Fin n):Fun n:=fun t p=>dp f i t p-I*(q:ℂ)*(t i:ℂ)*f t p
theorem wave_cov {n:ℕ} (q u:ℝ) (d m t p:Vec n) (i:Fin n):
    cov q (wave u d m) i t p=I*(shifted t m q i:ℂ)*wave u d m t p:=by
  rw [cov,dp,(wave_angular u d m t p i).deriv];simp only [shifted,Complex.ofReal_sub,Complex.ofReal_mul];ring
theorem wave_cov2 {n:ℕ} (q u:ℝ) (d m t p:Vec n) (i j:Fin n):
    cov q (cov q (wave u d m) j) i t p= -((shifted t m q i:ℂ)*(shifted t m q j:ℂ))*wave u d m t p:=by
  rw [cov,dp];simp_rw [wave_cov]
  rw [((wave_angular u d m t p i).const_mul (I*(shifted t m q j:ℂ))).deriv]
  simp only [shifted,Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination ((m i:ℂ)-q*t i)*((m j:ℂ)-q*t j)*wave u d m t p*Complex.I_mul_I
end AdS4CFT3.ProjectiveLandauWaves
#print axioms AdS4CFT3.ProjectiveLandauWaves.wave_radial
#print axioms AdS4CFT3.ProjectiveLandauWaves.wave_cov2
