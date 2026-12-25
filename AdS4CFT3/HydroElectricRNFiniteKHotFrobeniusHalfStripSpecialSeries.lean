import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripGlobalQNM
/-!
# Exact algebraically special incoming solution

At the true special frequency s=−b for either physical root in
the half-strip, the horizon-normalized Frobenius polynomial is
exactly 1−c x/(K+c). The root equation forces every coefficient
above degree one to vanish. This is needed to distinguish the
genuine polar spectrum from its degenerate Darboux source zero.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

def specialTipSlope (K c:ℝ):ℂ := -(c:ℂ)/((K:ℂ)+(c:ℂ))

lemma special_tip_slope_equation {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):
    ((hotKappa a:ℂ)-2*(b K c:ℂ))*specialTipSlope K c=(hotV₀ a K c:ℂ):=by
  have D:((K:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (denom_gap ha.le hot.le K0 Rt).ne'
  have B:(2:ℂ)*(c:ℂ)*(b K c:ℂ)=(K:ℂ)^2:=by exact_mod_cast b_identity (K:=K) (root_nonzero ha K0 Rt)
  have E:(c:ℂ)^2-3*(1+(a:ℂ))*(c:ℂ)-4*(a:ℂ)*(K:ℂ)=0:=by
    unfold rootEq c0 at Rt
    exact_mod_cast Rt
  unfold specialTipSlope hotKappa hotV₀
  push_cast
  field_simp [D]
  linear_combination (norm:=ring) E+B

lemma special_tip_second_numerator {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):
    frobA a K c 2*specialTipSlope K c+frobB a c 2=0:=by
  have D:((K:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (denom_gap ha.le hot.le K0 Rt).ne'
  have E:(c:ℂ)^2-3*(1+(a:ℂ))*(c:ℂ)-4*(a:ℂ)*(K:ℂ)=0:=by
    unfold rootEq c0 at Rt
    exact_mod_cast Rt
  unfold specialTipSlope frobA frobB hotV₀ hotV₁ hotF₂ hotF₃
  push_cast
  field_simp [D]
  linear_combination 2*E

lemma special_tip_third_numerator {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):
    frobB a c 3*specialTipSlope K c+frobC a 3=0:=by
  have D:((K:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (denom_gap ha.le hot.le K0 Rt).ne'
  have E:(c:ℂ)^2-3*(1+(a:ℂ))*(c:ℂ)-4*(a:ℂ)*(K:ℂ)=0:=by
    unfold rootEq c0 at Rt
    exact_mod_cast Rt
  unfold specialTipSlope frobB frobC hotV₁ hotV₂ hotF₃ hotF₄
  push_cast
  field_simp [D]
  linear_combination -E

theorem incoming_special_coefficients {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (S:-(b K c:ℂ)∈incomingHalfStrip a):
    let s:=-(b K c:ℂ)
    frobCoeff a K c s 1 0=1∧frobCoeff a K c s 1 1=specialTipSlope K c∧
      ∀n≥2,frobCoeff a K c s 1 n=0:=by
  let s:=-(b K c:ℂ)
  have R:frobDen a s 1≠0:=incoming_denominator_ne hot S (by norm_num)
  have D:((hotKappa a:ℂ)+2*s)≠0:=by simpa [frobDen] using R
  have F:frobCoeff a K c s 1 1=specialTipSlope K c:=by
    rw [frobCoeff_first,mul_one]
    apply (div_eq_iff D).mpr
    have E:=special_tip_slope_equation ha hot K0 Rt
    dsimp [s]
    linear_combination -E
  have A:frobState a K c s 1 1=(specialTipSlope K c,1,0):=by
    apply Prod.ext F
    rfl
  have B:frobState a K c s 1 2=(0, specialTipSlope K c,1):=by
    change ((frobA a K c 2*(frobState a K c s 1 1).1+
      frobB a c 2*(frobState a K c s 1 1).2.1+
      frobC a 2*(frobState a K c s 1 1).2.2)/frobDen a s 2,
      (frobState a K c s 1 1).1,(frobState a K c s 1 1).2.1)=_
    rw [A]
    simp only [mul_one,mul_zero,add_zero,special_tip_second_numerator ha hot K0 Rt,zero_div]
  have C:frobState a K c s 1 3=(0,0,specialTipSlope K c):=by
    change ((frobA a K c 3*(frobState a K c s 1 2).1+
      frobB a c 3*(frobState a K c s 1 2).2.1+
      frobC a 3*(frobState a K c s 1 2).2.2)/frobDen a s 3,
      (frobState a K c s 1 2).1,(frobState a K c s 1 2).2.1)=_
    rw [B]
    simp only [mul_one,mul_zero,zero_add,special_tip_third_numerator ha hot K0 Rt,zero_div]
  have G:frobC a 4=0:=by unfold frobC hotV₂ hotF₄;push_cast;ring
  have T:frobState a K c s 1 4=(0,0,0):=by
    change ((frobA a K c 4*(frobState a K c s 1 3).1+
      frobB a c 4*(frobState a K c s 1 3).2.1+
      frobC a 4*(frobState a K c s 1 3).2.2)/frobDen a s 4,
      (frobState a K c s 1 3).1,(frobState a K c s 1 3).2.1)=_
    rw [C,G]
    simp
  have M:∀n:ℕ,frobState a K c s 1 (n+4)=(0,0,0):=by
    intro n
    induction n with
    | zero => exact T
    | succ n ih =>
      rw [show n+1+4=(n+4)+1 by omega,frobState,ih]
      simp
  refine ⟨frobCoeff_zero a K c s 1,F,?_⟩
  intro n N
  rcases n with _|n
  · omega
  rcases n with _|n
  · omega
  rcases n with _|n
  · exact congrArg Prod.fst B
  rcases n with _|n
  · exact congrArg Prod.fst C
  have J:=congrArg Prod.fst (M n)
  exact J

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
