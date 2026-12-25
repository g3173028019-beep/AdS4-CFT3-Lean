import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondJet
/-!
# Arbitrary differentiated extremal light equation

For the nth actual radial derivative T the coefficient of p'
is n (n≥2). Its exact integrating factor is w p^n. We use the
same two integration-by-parts identities at arbitrary integer n,
rather than rebuilding the second-derivative argument separately
for third and fourth derivatives.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

structure ForcedJet (n:ℕ) (s:ℂ) (T Td G Gd Gdd:ℝ→ℂ):Prop where
  tD:∀x∈Ioo (0:ℝ) 1,HasDerivAt T (Td x) x
  gD:∀x∈Ioo (0:ℝ) 1,HasDerivAt G (Gd x) x
  gdD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Gd (Gdd x) x
  equation:∀x∈Ioo (0:ℝ) 1,extP x*Td x+((n:ℂ)*extPD x+2*s)*T x=G x

def forcedWeighted (n:ℕ) (s:ℂ) (T:ℝ→ℂ) (x:ℝ):ℂ:=w 3 s x*(extP x)^n*T x
def forcedResidual (n:ℕ) (s:ℂ) (T G:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*((extP x)^n*G x)-2*s*forcedWeighted n s T x
def forcedL (n:ℕ) (G Gd:ℝ→ℂ) (x:ℝ):ℂ:=
  (n:ℂ)*(extP x)^(n-1)*extPD x*G x+(extP x)^n*Gd x
def forcedLd (n:ℕ) (G Gd Gdd:ℝ→ℂ) (x:ℝ):ℂ:=
  ((n:ℂ)*((n:ℂ)-1)*(extP x)^(n-2)*(extPD x)^2+
    (n:ℂ)*(extP x)^(n-1)*extPDD x)*G x+
    2*(n:ℂ)*(extP x)^(n-1)*extPD x*Gd x+(extP x)^n*Gdd x
def forcedResidual2 (n:ℕ) (s:ℂ) (T G Gd:ℝ→ℂ) (x:ℝ):ℂ:=
  w 3 s x*(extP x*forcedL n G Gd x)-2*s*forcedResidual n s T G x
def forcedL2 (n:ℕ) (G Gd Gdd:ℝ→ℂ) (x:ℝ):ℂ:=
  extPD x*forcedL n G Gd x+extP x*forcedLd n G Gd Gdd x

lemma forced_pow_step {n:ℕ} (n0:1≤n) (x:ℝ):
    (extP x)^n=(extP x)^(n-1)*extP x:=by
  rw [←pow_succ,show n-1+1=n by omega]

lemma forced_weightedD {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:1≤n) (A:ForcedJet n s T Td G Gd Gdd)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (forcedWeighted n s T) (w 3 s x*(extP x)^(n-1)*G x) x:=by
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have P:=extPD_actual x
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  apply (((W.fun_mul (P.fun_pow n)).fun_mul (A.tD x X))).congr_deriv
  rw [Complex.ofReal_inv]
  change (w 3 s x*(2*s*(extP x)⁻¹)*(extP x)^n+
    w 3 s x*((n:ℂ)*(extP x)^(n-1)*extPD x))*T x+
    w 3 s x*(extP x)^n*Td x=_
  rw [forced_pow_step n0]
  field_simp [p0]
  linear_combination (norm:=ring) w 3 s x*A.equation x X

lemma forced_residualD {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:1≤n) (A:ForcedJet n s T Td G Gd Gdd)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (forcedResidual n s T G) (w 3 s x*forcedL n G Gd x) x:=by
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have P:=extPD_actual x
  have F:=A.gD x X
  have R:=forced_weightedD n0 A X
  apply ((W.fun_mul ((P.fun_pow n).fun_mul F)).fun_sub (R.const_mul (2*s))).congr_deriv
  unfold forcedL
  rw [Complex.ofReal_inv]
  change w 3 s x*(2*s*(extP x)⁻¹)*((extP x)^n*G x)+
    w 3 s x*((n:ℂ)*(extP x)^(n-1)*extPD x*G x+(extP x)^n*Gd x)-
      2*s*(w 3 s x*(extP x)^(n-1)*G x)=_
  rw [forced_pow_step n0]
  field_simp [show extP x≠0 from ext_p_nonzero ⟨X.1,X.2.le⟩] <;>ring

lemma forced_LD {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (A:ForcedJet n s T Td G Gd Gdd)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (forcedL n G Gd) (forcedLd n G Gd Gdd x) x:=by
  have P:=extPD_actual x
  have PD:=ext_pDD x
  have F:=A.gD x X
  have FD:=A.gdD x X
  apply ((((((P.fun_pow (n-1)).const_mul (n:ℂ)).fun_mul PD).fun_mul F)).fun_add
    ((P.fun_pow n).fun_mul FD)).congr_deriv
  unfold forcedLd
  rw [show n-1-1=n-2 by omega,Nat.cast_sub (by omega:1≤n)]
  push_cast
  ring

lemma forced_residual2D {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (A:ForcedJet n s T Td G Gd Gdd)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (forcedResidual2 n s T G Gd) (w 3 s x*forcedL2 n G Gd Gdd x) x:=by
  have W:=ext_weightD (⟨X.1,X.2.le⟩:x∈Ioc 0 1) s
  have P:=extPD_actual x
  have L:=forced_LD n0 A X
  have R:=forced_residualD (by omega:1≤n) A X
  apply ((W.fun_mul (P.fun_mul L)).fun_sub (R.const_mul (2*s))).congr_deriv
  unfold forcedL2
  rw [Complex.ofReal_inv]
  change w 3 s x*(2*s*(extP x)⁻¹)*(extP x*forcedL n G Gd x)+
    w 3 s x*(extPD x*forcedL n G Gd x+extP x*forcedLd n G Gd Gdd x)-
      2*s*(w 3 s x*forcedL n G Gd x)=_
  have p0:extP x≠0:=ext_p_nonzero (⟨X.1,X.2.le⟩:x∈Ioc 0 1)
  field_simp [p0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
