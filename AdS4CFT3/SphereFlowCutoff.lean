import AdS4CFT3.SphereBallRadial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Full-window one-loop sphere free energy: exact finite angular cutoff.
The half log determinant uses the actual scalar spherical spectrum, divided
by its angular-momentum-independent absolute factor. The subtraction is
specified, including its finite polynomial pieces; no divergent sums are
assigned ordinary values. ν varies the mass/quantization window. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

def logMode (s:ℝ)(k:ℕ):ℝ:=log (Gamma ((k:ℝ)+3/2+s)/Gamma ((k:ℝ)+3/2-s))
def halfLevel (k:ℕ):ℝ:=(k:ℝ)+3/2
def blockCount (m:ℕ):ℝ:=(m:ℝ)*(m+1)*(2*m+1)/6

/-- The normalization removes only a common spectral scale; the same quotient
was evaluated from proper CFT angular integration and the genuine bulk response. -/
theorem logMode_from_covariance {s:ℝ}(hs:0<s)(hS:s<1)(k:ℕ):
    logMode s k=log (sphereCoefficient (3/2-s)/conformalCov (3/2-s) k):=by
  have D:1/2<3/2-s:=by linarith
  have E:3/2-s<3/2:=by linarith
  have P:=conformalCov_positive D E k
  have T:=sphere_covariance_gamma D E k
  have ga:0<Gamma ((k:ℝ)+3/2-s):=Gamma_pos_of_pos (by linarith[Nat.cast_nonneg (α:=ℝ) k])
  have gb:0<Gamma ((k:ℝ)+3/2+s):=Gamma_pos_of_pos (by linarith[Nat.cast_nonneg (α:=ℝ) k])
  rw[show (k:ℝ)+(3/2-s)=(k:ℝ)+3/2-s by ring,show (k:ℝ)+3-(3/2-s)=(k:ℝ)+3/2+s by ring] at T
  unfold logMode;congr 1;apply (div_eq_div_iff ga.ne' P.ne').2
  rw[T];field_simp[gb.ne'] <;> ring

private theorem lowerQ (n:ℕ):3/2≤halfLevel n:=by unfold halfLevel;linarith[Nat.cast_nonneg (α:=ℝ) n]

private theorem bounds {s:ℝ}(H:s∈Ioo (-1:ℝ) 1)(n:ℕ):0<halfLevel n+s ∧ 0<halfLevel n-s:=by
  have q:=lowerQ n;constructor <;> linarith[H.1,H.2]

theorem logMode_step {s:ℝ}(H:s∈Ioo (-1:ℝ) 1)(k:ℕ):
    logMode s (k+1)-logMode s k=log (halfLevel k+s)-log (halfLevel k-s):=by
  obtain ⟨P,M⟩:=bounds H k
  unfold logMode;push_cast
  rw[show (k:ℝ)+1+3/2+s=(halfLevel k+s)+1 by unfold halfLevel;ring,show (k:ℝ)+1+3/2-s=(halfLevel k-s)+1 by unfold halfLevel;ring,show (k:ℝ)+3/2+s=halfLevel k+s by rfl,show (k:ℝ)+3/2-s=halfLevel k-s by rfl]
  rw[Gamma_add_one P.ne',Gamma_add_one M.ne',log_div (mul_ne_zero P.ne' (Gamma_pos_of_pos P).ne') (mul_ne_zero M.ne' (Gamma_pos_of_pos M).ne'),log_div (Gamma_pos_of_pos P).ne' (Gamma_pos_of_pos M).ne',log_mul P.ne' (Gamma_pos_of_pos P).ne',log_mul M.ne' (Gamma_pos_of_pos M).ne'];ring

theorem blockCount_add (m:ℕ):blockCount (m+1)=blockCount m+((m:ℝ)+1)^2:=by unfold blockCount;push_cast;ring
theorem blockCount_halfLevel (m:ℕ):blockCount (m+1)=halfLevel m*((halfLevel m)^2-1/4)/3:=by unfold blockCount halfLevel;push_cast;ring

def localPoly (q s:ℝ):ℝ:=((q^2-1/4)*s+s^3/3)/3
def remSlope (q s:ℝ):ℝ:=s^2*(1/4-s^2)/(3*(q^2-s^2))

/-- The first finite sum is the bare ½ log determinant. The second term is
its exact upper-edge Abel term. The remaining polynomial subtracts the two
large-half-integer divergences with the symmetric half-integer prescription. -/
def detCutoff (m:ℕ)(s:ℝ):ℝ:=1/2*(∑k∈Finset.range m,((k:ℝ)+1)^2*logMode s k)-
  1/2*blockCount m*logMode s m+s^3/9+∑k∈Finset.range m,localPoly (halfLevel k) s

private def stepCost (q s:ℝ):ℝ:= -(q*(q^2-1/4)/3)/2*(log (q+s)-log (q-s))+localPoly q s

theorem detCutoff_step {s:ℝ}(H:s∈Ioo (-1:ℝ) 1)(m:ℕ):
    detCutoff (m+1) s=detCutoff m s+stepCost (halfLevel m) s:=by
  have L:=logMode_step H m
  rw[detCutoff,detCutoff,Finset.sum_range_succ,Finset.sum_range_succ];unfold stepCost
  rw[←L,←blockCount_halfLevel,blockCount_add];ring

private theorem step_deriv {s q:ℝ}(P:0<q+s)(M:0<q-s):
    HasDerivAt (stepCost q) (remSlope q s) s:=by
  have pl:HasDerivAt (fun t:ℝ=>q+t) 1 s:=by simpa using (hasDerivAt_id s).const_add q
  have mn:HasDerivAt (fun t:ℝ=>q-t) (-1) s:=by convert (hasDerivAt_const s q).sub (hasDerivAt_id s) using 1 <;> first | rfl | norm_num
  have p:HasDerivAt (localPoly q) (((q^2-1/4)+3*s^2/3)/3) s:=by
    apply ((((hasDerivAt_id s).const_mul (q^2-1/4)).add ((hasDerivAt_pow 3 s).div_const 3)).div_const 3).congr_deriv;norm_num
  have J:=((((pl.log P.ne').sub (mn.log M.ne')).const_mul (-(q*(q^2-1/4)/3)/2)).add p)
  have Z:q^2-s^2≠0:=by rw[sq_sub_sq];exact mul_ne_zero P.ne' M.ne'
  apply J.congr_deriv;unfold remSlope;field_simp[P.ne',M.ne',Z];ring

/-- Differentiation of the *finite* physical determinant after exact summation
by parts, before exchanging any derivative or limit with an infinite series. -/
theorem detCutoff_deriv {s:ℝ}(H:s∈Ioo (-1:ℝ) 1)(m:ℕ):
    HasDerivAt (detCutoff m) (s^2/3+∑k∈Finset.range m,remSlope (halfLevel k) s) s:=by
  induction m with
  | zero=>rw[show detCutoff 0 = fun x:ℝ=>x^3/9 by funext t;simp[detCutoff,blockCount]];simp only[Finset.range_zero,Finset.sum_empty,add_zero]
          convert (hasDerivAt_pow 3 s).div_const (9:ℝ) using 1 <;> norm_num <;> ring
  | succ n ih=>obtain ⟨P,M⟩:=bounds H n
               have E:detCutoff (n+1) =ᶠ[𝓝 s] fun t=>detCutoff n t+stepCost (halfLevel n) t:=by filter_upwards[isOpen_Ioo.mem_nhds H] with t ht using detCutoff_step ht n
               rw[Finset.sum_range_succ];convert (ih.add (step_deriv P M)).congr_of_eventuallyEq E using 1 <;> ring

theorem detCutoff_zero (m:ℕ):detCutoff m 0=0:=by
  have L (k:ℕ):logMode 0 k=0:=by unfold logMode;simp only[add_zero,sub_zero,div_self (Gamma_pos_of_pos (show 0<(k:ℝ)+3/2 by positivity)).ne',log_one]
  simp[detCutoff,L,localPoly]

#print axioms detCutoff_deriv
#print axioms logMode_from_covariance
end
end AdS4CFT3.Scalar.SphereFlow
