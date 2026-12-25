import AdS4CFT3.TwistedUnscaledResidual
import AdS4CFT3.TwistedBetheFinite
/-! # The original multiplicative rational Bethe equations
The gauge holonomies and bifundamental ratio below are actual complex
exponentials and rational functions, not a definition by exponentiating
the residual. Their equality with the regular principal-log expression
is proved at finite rank, as are the resulting interior limits. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Filter Set Finset
open scoped Topology
def trialU (s:Bool)(N i:ℕ):ℂ:=holonomy N symX (cartanPhase s) (origin N i)+(Real.pi:ℂ)
def trialX (s:Bool)(N i:ℕ):ℂ:=Complex.exp (I*trialU s N i)
def trialRatio (s:Bool)(N i j:ℕ):ℂ:=if s then trialX false N j/trialX true N i else trialX false N i/trialX true N j
def pairT (s:Bool)(N i j:ℕ):ℝ:=if s then signedRadius N i j else -signedRadius N i j
def betheProduct (s:Bool)(N i:ℕ):ℂ:=trialX s N i*∏j∈range N,FiniteBethe.hyper (trialRatio s N i j)
private theorem angle_exp (s:Bool)(N i j:ℕ):
    ((Real.pi:ℂ)/2*I)+(if s then I*trialU false N j-I*trialU true N i else I*trialU false N i-I*trialU true N j)=
    (pairT s N i j:ℂ)+(pairAngle N i j:ℂ)*I:=by
  cases s <;>apply Complex.ext <;>simp [pairAngle,pairT,signedRadius,trialU,holonomy,cartanPhase,symU,symV,
    Complex.mul_re,Complex.mul_im] <;>ring
theorem fugacity_pair (s:Bool)(N i j:ℕ):
    I*trialRatio s N i j=(Real.exp (pairT s N i j):ℂ)*phase (pairAngle N i j):=by
  have E:trialRatio s N i j=Complex.exp (if s then I*trialU false N j-I*trialU true N i else I*trialU false N i-I*trialU true N j):=by
    cases s <;>simp [trialRatio,trialX,Complex.exp_sub]
  calc
    _=Complex.exp ((Real.pi:ℂ)/2*I)*trialRatio s N i j:=by rw [Complex.exp_pi_div_two_mul_I]
    _=_:=by rw [E,←Complex.exp_add,angle_exp,Complex.exp_add,Complex.ofReal_exp,unit_cis]
private theorem phase_pi (s:ℝ):phase (s+Real.pi)= -phase s:=by
  unfold phase;rw [Real.cos_add_pi,Real.sin_add_pi];push_cast;ring
theorem physical_nodes (s:Bool)(N i j:ℕ):
    node (pairAngle N i j) (pairT s N i j)=1-I*trialRatio s N i j ∧
    node (pairAngle N i j+Real.pi) (pairT s N i j)=1+I*trialRatio s N i j:=by
  rw [fugacity_pair];unfold node;rw [phase_pi];constructor <;>ring
theorem regular_pair (s:Bool){N i j:ℕ}(hi:i<N)(hi0:0 < i)(hj:j<N):
    1-I*trialRatio s N i j≠0 ∧ 1+I*trialRatio s N i j≠0:=by
  have HA:=angle_open hi hj hi0
  rw [←(physical_nodes s N i j).1,←(physical_nodes s N i j).2]
  exact ⟨Complex.slitPlane_ne_zero (nSlit_public ⟨HA.1,by linarith [HA.2,Real.pi_pos]⟩ _),
    Complex.slitPlane_ne_zero (nSlit_public ⟨by linarith [HA.1,Real.pi_pos],by linarith [HA.2]⟩ _)⟩
private theorem exp_matter (s:Bool){N i j:ℕ}(hi:i<N)(hi0:0 < i)(hj:j<N):
    Complex.exp (-matterLog (pairAngle N i j) (pairT s N i j))=FiniteBethe.hyper (trialRatio s N i j):=by
  obtain ⟨h1,h2⟩:=regular_pair s hi hi0 hj
  let a:=1-I*trialRatio s N i j;let b:=1+I*trialRatio s N i j
  have E: -matterLog (pairAngle N i j) (pairT s N i j)=(Complex.log a-Complex.log b)+(Complex.log a-Complex.log b):=by
    unfold matterLog;rw [(physical_nodes s N i j).1,(physical_nodes s N i j).2];dsimp only [a,b];ring
  rw [E,Complex.exp_add,Complex.exp_sub,Complex.exp_log h1,Complex.exp_log h2]
  change a/b*(a/b)=a^2/b^2;ring
theorem product_of_log (s:Bool){N i:ℕ}(hi:i<N)(hi0:0 < i):
    betheProduct s N i=Complex.exp (I*shiftedLogged s N i):=by
  let M:=fun j=>matterLog (pairAngle N i j) (pairT s N i j)
  let n:=branchCount s N i
  have e:I*shiftedLogged s N i=I*trialU s N i+(∑j∈range N,-M j)+((n:ℂ)*(2*(Real.pi:ℂ)*I)):=by
    rw [Finset.sum_neg_distrib];unfold shiftedLogged loggedBAE trialU;dsimp only [M,n,pairT];push_cast
    linear_combination (∑j∈range N,matterLog (pairAngle N i j) (if s then signedRadius N i j else -signedRadius N i j))*Complex.I_sq
  have nb:Complex.exp ((n:ℂ)*(2*(Real.pi:ℂ)*I))=1:=by exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (n:ℤ)
  unfold betheProduct trialX;rw [e,Complex.exp_add,nb,mul_one,Complex.exp_add,Complex.exp_sum];congr 1
  apply Finset.prod_congr rfl;intro j hj;exact (exp_matter s hi hi0 (mem_range.mp hj)).symm
theorem multiplicative_residual {t:ℝ}(ht:t∈Set.Ioo 0 1)(s:Bool):
    Tendsto (fun N=>betheProduct s N (bin N t)) atTop (𝓝 1):=by
  have E:=(Complex.continuous_exp.tendsto 0).comp (show Tendsto (fun N=>I*shiftedLogged s N (bin N t)) atTop (𝓝 0) by simpa using (shifted_residual ht s).const_mul I)
  simp only [Complex.exp_zero,Function.comp_def] at E
  exact E.congr' ((interior_bin ht).mono fun N H=>(product_of_log s H.2 H.1).symm)
#print axioms product_of_log
#print axioms multiplicative_residual
end AdS4CFT3.Twisted.RadialBethe
