import AdS4CFT3.TwistedWeylCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # The Weyl-orbit entropy is at most O(N), not O(N log N)
A factorial lower bound follows directly from the exponential series. Thus
an exponentially large number of isolated, separated, inequivalent Bethe
vacua cannot itself change the leading N^{3/2} free energy, conditional on
the named standard affine Bézout input. Absolute weights and complex phase
cancellation are sharply distinguished. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Finset Filter Complex
open scoped Topology
def entropicCost (k:ℕ):ℝ:=2*(1+Real.log (2+(k:ℝ)))
theorem exp_count {N k v:ℕ}(hN:0<N)(h:v*N.factorial^2≤(2*N+k)^(2*N)):
    (v:ℝ)≤Real.exp (entropicCost k*N):=by
  have hn:1≤(N:ℝ):=by exact_mod_cast (Nat.succ_le_iff.mpr hN)
  have hf:0<(N.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  have e:((v:ℝ)*(N.factorial:ℝ)^2)≤(2*(N:ℝ)+(k:ℝ))^(2*N):=by exact_mod_cast h
  have c:2*(N:ℝ)+(k:ℝ)≤(2+(k:ℝ))*N:=by nlinarith [mul_nonneg (Nat.cast_nonneg k:(0:ℝ)≤k) (sub_nonneg.mpr hn)]
  calc
    (v:ℝ)≤(2*(N:ℝ)+(k:ℝ))^(2*N)/(N.factorial:ℝ)^2:=(le_div_iff₀ (sq_pos_of_pos hf)).mpr e
    _≤((2+(k:ℝ))*N)^(2*N)/(N.factorial:ℝ)^2:=by gcongr
    _=((2+(k:ℝ))^N*((N:ℝ)^N/(N.factorial:ℝ)))^2:=by rw [Nat.mul_comm 2 N,pow_mul,mul_pow];ring
    _≤((2+(k:ℝ))^N*Real.exp N)^2:=by gcongr;exact Real.pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg _) _
    _=Real.exp (entropicCost k*N):=by
      have hp:0<2+(k:ℝ):=by positivity
      rw [show (2+(k:ℝ))^N=Real.exp (N*Real.log (2+(k:ℝ))) by rw [Real.exp_nat_mul,Real.exp_log hp],
        ←Real.exp_add,←Real.exp_nat_mul];congr 1;unfold entropicCost;push_cast;ring
theorem physical_count {N k:ℕ}(hN:0<N)(hk:0<k)(B:AffineBezoutInput N){α:Type*}[Fintype α]
    (z:α→Point N)(reg:∀a,regular (z a))(sep:∀a,separated (z a))
    (isol:∀a,IsolatedAt (solutionSet N k) (z a))(different:∀a b,∀g h:Weyl N,act g (z a)=act h (z b)→a=b):
    (Fintype.card α:ℝ)≤Real.exp (entropicCost k*N):=exp_count hN (weyl_isolated_bound hk B z reg sep isol different)
theorem subextensive_count {k:ℕ}{v:ℕ→ℕ}(h:∀ᶠ N in atTop,v N*N.factorial^2≤(2*N+k)^(2*N)):
    Tendsto (fun N=>Real.log (v N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have hz:= (tendsto_const_nhds (x:=entropicCost k)).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun N=>div_nonneg (Real.log_natCast_nonneg _) (by positivity)) _ hz
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N H hN
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hs:0<Real.sqrt N:=Real.sqrt_pos.2 hn
  have hc:0≤entropicCost k:=by unfold entropicCost;have l:=Real.log_nonneg (show 1≤2+(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k]);linarith
  have hl:Real.log (v N)≤entropicCost k*N:=by
    by_cases v0:v N=0
    · rw [v0,Nat.cast_zero,Real.log_zero];positivity
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero v0)).mpr (exp_count hN H)
  calc
    _≤(entropicCost k*N)/(N*Real.sqrt N):=by gcongr
    _=_:=by dsimp only [Function.comp_def];field_simp
theorem absolute_window {α:Type*}[Fintype α](w:α→ℂ)(winner:α)
    (best:∀a,‖w a‖≤‖w winner‖)(nz:0<‖w winner‖){A:ℝ}(count:(Fintype.card α:ℝ)≤Real.exp A):
    0≤Real.log (∑a,‖w a‖)-Real.log ‖w winner‖ ∧
    Real.log (∑a,‖w a‖)-Real.log ‖w winner‖≤A:=by
  have lo:‖w winner‖≤∑a,‖w a‖:=Finset.single_le_sum (fun a _=>norm_nonneg (w a)) (Finset.mem_univ winner)
  have hi:(∑a,‖w a‖)≤Real.exp A*‖w winner‖:=by
    calc
      _≤∑_a:α,‖w winner‖:=Finset.sum_le_sum fun a _=>best a
      _=(Fintype.card α:ℝ)*‖w winner‖:=by simp
      _≤_:=mul_le_mul_of_nonneg_right count nz.le
  refine ⟨sub_nonneg.mpr (Real.log_le_log nz lo),?_⟩
  have E:=Real.log_le_log (nz.trans_le lo) hi;rw [Real.log_mul (Real.exp_ne_zero _) nz.ne',Real.log_exp] at E;linarith
theorem complex_upper {α:Type*}[Fintype α](w:α→ℂ)(M A:ℝ)(bound:∀a,‖w a‖≤Real.exp M)
    (count:(Fintype.card α:ℝ)≤Real.exp A):(‖∑a,w a‖)≤Real.exp (A+M):=by
  calc
    _≤∑a,‖w a‖:=norm_sum_le _ _
    _≤∑_a:α,Real.exp M:=Finset.sum_le_sum fun a _=>bound a
    _=(Fintype.card α:ℝ)*Real.exp M:=by simp
    _≤Real.exp A*Real.exp M:=mul_le_mul_of_nonneg_right count (Real.exp_pos _).le
    _=_:=by rw [Real.exp_add]
#print axioms physical_count
#print axioms subextensive_count
#print axioms absolute_window
end AdS4CFT3.Twisted.AlgebraicBethe
