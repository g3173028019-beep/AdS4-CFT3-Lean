import AdS4CFT3.MellinFlatHigherMoments
/-! # Physical higher-derivative 11d cuts with a D⁶R⁴ tree insertion
The protected tree ratio A_D⁶R⁴/A_R=ζ(stu)²/(15·2¹⁵) is an external
physical input (Alday–Chester–Raj, 2107.10274 §2.3). Its one-loop cut with
Einstein exchange is of the *same* flat-space order as R⁴|R⁴.
Neither the complete finite-radius amplitude nor contact terms are inferred. -/
namespace AdS4CFT3.MellinFlatHigherCuts
open Real MeasureTheory Set Filter MellinFlatPoleMaster MellinFlatUnitarity MellinFlatHigherMoments
noncomputable section
inductive Kind | einstein | r4 | d6 deriving DecidableEq
def six (ζ s x:ℝ):ℝ:=ζ*(s*off s x)^2/491520
def left (k:Kind)(η ζ s x:ℝ):ℝ:=match k with | .einstein=>1 | .r4=>tree η s x | .d6=>six ζ s x
def num (k:Kind):ℕ:=match k with | .einstein=>6 | .r4=>8 | .d6=>10
def scalar (k:Kind)(η ζ s:ℝ):ℝ:=match k with
  | .einstein=>ζ*s/491520 | .r4=>η*ζ*s^4/(4*384*491520) | .d6=>ζ^2*s^7/(16*491520^2)
def phase (k:Kind)(s ρ η ζ θ φ:ℝ):ℝ:=
  let x:=leg s (cos θ)
  let y:=leg s (-angle θ φ ρ)
  sin θ^8*|sin φ|^7/(s*off s x*off s y)*left k η ζ s x*six ζ s y
def integral (k:Kind)(s ρ η ζ:ℝ):ℝ:=∫θ,(∫φ,phase k s ρ η ζ θ φ ∂ray (2*π)) ∂ray π
theorem pointwise {s θ ρ φ:ℝ}(hs:0<s)(hθ:θ∈Ioo 0 π)(hρ:ρ∈Ioo 0 π)(hφ:φ∈Ioo 0 (2*π))(hp:φ≠π)(η ζ:ℝ)(k:Kind):
  phase k s ρ η ζ θ φ=scalar k η ζ s*sin θ^(num k)*(|sin φ|^7*(1-angle θ φ ρ^2)):=by
  obtain ⟨a,b⟩:=noncoll hθ hρ hφ hp
  have prod:0<(1-angle θ φ ρ)*(1+angle θ φ ρ):=mul_pos (by linarith) (by linarith)
  have cy:1-angle θ φ ρ^2≠0:=by nlinarith only [prod]
  have ss:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ex:off s (leg s (cos θ))= -s^2*sin θ^2/4:=by rw [off_leg]; congr 2; linarith [sin_sq_add_cos_sq θ]
  have ey:off s (leg s (-angle θ φ ρ))= -s^2*(1-angle θ φ ρ^2)/4:=by rw [off_leg];ring
  cases k <;>simp only [phase,left,scalar,num,six,tree,ex,ey]
  all_goals generalize eu:1-angle θ φ ρ^2=Y at cy ⊢
  all_goals field_simp [hs.ne',ss.ne',cy] <;>ring
theorem reduce {s ρ:ℝ}(hs:0<s)(hρ:ρ∈Ioo 0 π)(η ζ:ℝ)(k:Kind):
    integral k s ρ η ζ=scalar k η ζ s*outer (num k) ρ:=by
  unfold integral outer;rw [←integral_const_mul];apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) π) measurableSet_Ioo] with θ hθ
  rw [←mul_assoc,MellinFlatHigherMoments.inner,←integral_const_mul];apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) (2*π)) measurableSet_Ioo,
    ae_restrict_of_ae (s:=Ioo (0:ℝ) (2*π)) (volume.ae_ne π)] with φ hφ hp
  exact pointwise hs hθ hρ hφ hp η ζ k
theorem measured {s ρ:ℝ}(hs:0<s)(hρ:ρ∈Ioo 0 π)(η ζ:ℝ):
    integral .einstein s ρ η ζ=ζ*s*π*(65-2*cos ρ^2)/61931520 ∧
    integral .r4 s ρ η ζ=η*ζ*s^4*π/1677721600 ∧
    integral .d6 s ρ η ζ=ζ^2*s^7*π*(97+2*cos ρ^2)/927712935936000:=by
  obtain ⟨a,b,c⟩:=angles ρ
  simp only [reduce hs hρ,scalar,num,a,b,c];constructor <;>(try constructor) <;>ring
/-- Real cut divided by −i; the 2−δ factor is present even when comparing
different interactions at the same Planck order. -/
def cut (k:Kind)(s t ρ η ζ:ℝ):ℝ:=
  (if k=.d6 then 1 else 2)*s^7*sqrt s*t*(-s-t)/393216*integral k s ρ η ζ
theorem same_order {s ρ:ℝ}(hs:0<s)(hρ:ρ∈Ioo 0 π)(t ζ:ℝ):
    cut .einstein s t ρ 1 ζ=ζ*(65-2*cos ρ^2)/105*MellinFlatUnitarity.cut s t ρ 1 true:=by
  rw [cut,(measured hs hρ 1 ζ).1,(MellinFlatUnitarity.coefficients hs hρ 1 t).2]
  simp only [Kind.noConfusion,if_false,one_pow,mul_one];norm_num;ring
theorem both_sectors {s ρ:ℝ}(hs:0<s)(hρ:ρ∈Ioo 0 π)(t η ζ:ℝ):
    MellinFlatUnitarity.cut s t ρ η true+cut .einstein s t ρ η ζ=
      (η^2+ζ*(65-2*cos ρ^2)/105)*MellinFlatUnitarity.cut s t ρ 1 true:=by
  have m:=measured hs hρ η ζ
  rw [cut,m.1,(MellinFlatUnitarity.coefficients hs hρ η t).2,(MellinFlatUnitarity.coefficients hs hρ 1 t).2]
  norm_num;ring
/-- The fixed-angle Gram condition only uses cos²ρ, so the orientation used
to name t versus u cannot affect this observable. -/
theorem crossed_symbol {s t u ρ:ℝ}(hs:s≠0)(momentum:s+t+u=0)(angle:s^2*cos ρ^2=(t-u)^2):
    65-2*cos ρ^2=63+8*t*u/s^2 ∧ 97+2*cos ρ^2=99-8*t*u/s^2:=by
  have a:u= -s-t:=by linarith
  subst u;constructor <;>field_simp [hs] <;>nlinarith only [angle]
#print axioms measured
#print axioms both_sectors
#print axioms crossed_symbol
end
end AdS4CFT3.MellinFlatHigherCuts
