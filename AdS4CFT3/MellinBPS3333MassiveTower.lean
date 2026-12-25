import AdS4CFT3.MellinAllBPSFirstMixedAmplitudes
import Mathlib.Analysis.PSeries
/-!
# Actual infinite massive KK exchange in the 3333 correlator

The p=4 tower is not truncated by either cubic vertex. Its coefficient
at every radial pole is the zeroth residue times the ordinary
hypergeometric coefficient (1/2)_m²/((7/2)_m m!). A summable
majorant proves actual, not merely formal, s-channel summation below
the massive threshold. The p=2 massless multiplet in the same
correlator is separately truncated after m=0.
-/
namespace AdS4CFT3.MellinBPS3333MassiveTower
open Real Finset
open MellinAllBPSPairedResidue (paired common shifted)
open MellinAllBPSFirstMixedAmplitudes (tensor first second first_source second_source)
noncomputable section

def ratio (m:ℕ):ℝ:=((m:ℝ)+1/2)^2/(((m:ℝ)+1)*(m+7/2))
def mass:ℕ→ℝ | 0=>1 | m+1=>mass m*ratio m

theorem pos (m:ℕ):0<mass m:=by
  induction m with
  | zero=>norm_num [mass]
  | succ n h=>rw [mass];apply mul_pos h;unfold ratio;positivity

theorem source (N:ℝ) (m:ℕ):common N 3 3 2 m=common N 3 3 2 0*mass m:=by
  induction m with
  | zero=>simp [mass]
  | succ n ih=>
    have R:=MellinAllBPSExchangeResidue.propagate (paired 3 3) 4 n
    norm_num [MellinAllBPSExchangeSupport.gap,paired] at R
    have Q:common N 3 3 2 (n+1)=common N 3 3 2 n*ratio n:=by
      unfold common ratio
      norm_num only [Nat.reduceMul]
      rw [R]
      ring
    rw [Q,ih,mass,mul_assoc]

theorem stress_stop (N t u σ τ:ℝ) {m:ℕ} (hm:0<m):tensor N 3 3 1 m t u σ τ=0:=by
  unfold tensor
  apply Finset.sum_eq_zero;intro i hi;apply Finset.sum_eq_zero;intro j hj
  have Z:MellinAllBPSExchangeResidue.residue N (paired 3 3) 2 m i j t u=0:=by
    apply MellinAllBPSExchangeResidue.early_zero _ (by decide)
    left;norm_num [MellinAllBPSExchangeSupport.dead,paired];omega
  rw [show 2*1=2 by decide,Z,mul_zero]

theorem one_step (m:ℕ):ratio m≤(((m:ℝ)+1)/((m:ℝ)+2))^2:=by
  unfold ratio
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 3,sq_nonneg (m:ℝ)]

theorem envelope (m:ℕ):mass m≤1/((m:ℝ)+1)^2:=by
  induction m with
  | zero=>norm_num [mass]
  | succ n ih=>
    have P:=mul_le_mul ih (one_step n) (by unfold ratio;positivity) (by positivity)
    rw [mass]
    calc _≤1/((n:ℝ)+1)^2*(((n:ℝ)+1)/((n:ℝ)+2))^2:=P
         _=_:=by push_cast;field_simp <;> ring

theorem mass_L1:Summable mass:=by
  have S:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
    simpa using (summable_nat_add_iff (f:=fun n:ℕ=>1/(n:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.2 (by decide:1<2))
  exact S.of_nonneg_of_le (fun n=>(pos n).le) envelope

def resolvent (s:ℝ):ℝ:=∑'m:ℕ,mass m/(s-2-2*m)

theorem analytic_tower {s:ℝ} (hs:s<2):Summable (fun m:ℕ=>mass m/(s-2-2*m)):=by
  have B:=mass_L1.mul_left (1/(2-s))
  apply Summable.of_norm_bounded B
  intro m
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pos m),abs_of_neg (by linarith [Nat.cast_nonneg (α:=ℝ) m])]
  have e:-(s-2-2*(m:ℝ))=2-s+2*m:=by ring
  rw [e,mul_comm,←div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (pos _).le (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) m])

theorem sign_below {s:ℝ} (hs:s<2):resolvent s<0:=by
  have neg (m:ℕ):mass m/(s-2-2*m)<0:=
    div_neg_of_pos_of_neg (pos _) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have Z:Summable (fun _:ℕ=>(0:ℝ)):=summable_zero
  have A:=(analytic_tower hs).tsum_lt_tsum (i:=0) (fun m=>(neg m).le) (neg 0) Z
  simpa [resolvent] using A

def channel (N s t u σ τ:ℝ) (h:ℕ):ℝ:=
  ∑'m:ℕ,tensor N 3 3 h m t u σ τ/(s-h-2*m)

theorem all_masses {N:ℝ} (hN:0<N) (s t u σ τ:ℝ):
    channel N s t u σ τ 1+channel N s t u σ τ 2=
      (-9/(8*sqrt 2*π*N^(3/2:ℝ)))*first (shifted 3 3 t) (shifted 3 3 u) σ τ/(s-1)+
      (16/(75*sqrt 2*π^2*N^(3/2:ℝ)))*second (shifted 3 3 t) (shifted 3 3 u) σ τ*resolvent s:=by
  have C:=MellinAllBPSFirstMixedAmplitudes.relative_constants hN
  have a:channel N s t u σ τ 1=common N 3 3 1 0*first (shifted 3 3 t) (shifted 3 3 u) σ τ/(s-1):=by
    unfold channel
    rw [tsum_eq_single 0 (fun m hm=>by rw [stress_stop _ _ _ _ _ (Nat.pos_of_ne_zero hm)];simp),
      first_source (by decide)];norm_num
  have b:channel N s t u σ τ 2=common N 3 3 2 0*second (shifted 3 3 t) (shifted 3 3 u) σ τ*resolvent s:=by
    unfold channel resolvent
    rw [←tsum_mul_left]
    apply tsum_congr;intro m
    rw [second_source (by decide),source];norm_num;ring
  rw [a,b,C.1,C.2.1]

#print axioms source
#print axioms analytic_tower
#print axioms all_masses
end
end AdS4CFT3.MellinBPS3333MassiveTower
