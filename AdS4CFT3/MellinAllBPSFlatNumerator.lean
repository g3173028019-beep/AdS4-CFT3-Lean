import AdS4CFT3.MellinAllBPSComplexShell
/-!
# Homogeneous two-energy symbol of the original AdS₄ exchange

The constant and linear terms of the exact energy polynomial are
kept until after radial scaling. Setting both shifted Mellin
energies equal to their large values at a fixed pole would not
supply the limit of a complete exchange; the full tower is
treated separately.
-/
namespace AdS4CFT3.MellinAllBPSFlatNumerator
open Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights)
open MellinAllBPSExchangeResidue (kt ku total)
open MellinAllBPSComplexShell (lifted)
noncomputable section

def K₂ (p i j κt κu t u:ℂ):ℂ:=
  2*i*(2*i+κu)*t^2+2*j*(2*j+κt)*u^2+
    ((2*p-κt-κu)*(4+2*p+κt+κu)/4-2*j*(2+κu)-2*i*(2+κt)-8*i*j)*t*u

def homogeneous (k:Weights) (p i j:ℕ) (t u:ℂ):ℂ:=K₂ p i j (kt k) (ku k) t u

/-- Rees homogenization by the inverse energy e. At e=1 the original
physical energy scale is restored, and at e=0 only its degree-two
symbol survives. The reference energy offsets may be chosen separately
in the two complementary channels. -/
def scaled (k:Weights) (p i j:ℕ) (t u t₀ u₀ e:ℂ):ℂ:=
  let Tm:=t+e*(t₀-(kt k:ℂ)/4-(total k:ℂ)/4)
  let Tp:=t+e*(t₀+(kt k:ℂ)/4-(total k:ℂ)/4)
  let Um:=u+e*(u₀-(ku k:ℂ)/4-(total k:ℂ)/4)
  let Up:=u+e*(u₀+(ku k:ℂ)/4-(total k:ℂ)/4)
  let I:ℂ:=i;let J:ℂ:=j;let P:ℂ:=p;let T:ℂ:=kt k;let U:ℂ:=ku k
  2*I*(2*I+U)*Tm*Tp+2*J*(2*J+T)*Um*Up-
    2*J*(2+U)*Tp*Um-2*I*(2+T)*Up*Tm+
    (2*P-T-U)*(4+2*P+T+U)*(Um*Tm+e^2*I*J)/4+
    e*(U+T-2*P)*(U+T+2*P+4)*(I*Tm+J*Um)/4+
    e*2*I*J*(Tp*(2+U)+Up*(2+T))-8*I*J*Tp*Up

theorem top (k:Weights) (p i j:ℕ) (t u t₀ u₀:ℂ):
    scaled k p i j t u t₀ u₀ 0=homogeneous k p i j t u:=by
  unfold scaled homogeneous K₂;simp only [zero_mul,mul_zero,zero_pow (by decide:2≠0),add_zero,sub_zero];ring

private theorem linear (e t c d:ℂ) (E:e≠0):e*(t/e+c-d)=t+e*(c-d):=by
  field_simp [E] <;> ring

private theorem pairwise (e a b c d:ℂ) (E:e≠0) (A:e*a=c) (B:e*b=d):
    e^2*(a*b)=c*d:=by rw [←A,←B];ring

theorem original (k:Weights) (p i j:ℕ) (t u t₀ u₀:ℂ) {e:ℂ} (E:e≠0):
    e^2*lifted k p i j (t/e+t₀) (u/e+u₀)=scaled k p i j t u t₀ u₀ e:=by
  let A:=t/e+t₀-(kt k:ℂ)/4-(total k:ℂ)/4
  let B:=t/e+t₀+(kt k:ℂ)/4-(total k:ℂ)/4
  let C:=u/e+u₀-(ku k:ℂ)/4-(total k:ℂ)/4
  let D:=u/e+u₀+(ku k:ℂ)/4-(total k:ℂ)/4
  have a:t+e*(t₀-(kt k:ℂ)/4-(total k:ℂ)/4)=e*A:=by dsimp [A];field_simp [E] <;> ring
  have b:t+e*(t₀+(kt k:ℂ)/4-(total k:ℂ)/4)=e*B:=by dsimp [B];field_simp [E] <;> ring
  have c:u+e*(u₀-(ku k:ℂ)/4-(total k:ℂ)/4)=e*C:=by dsimp [C];field_simp [E] <;> ring
  have d:u+e*(u₀+(ku k:ℂ)/4-(total k:ℂ)/4)=e*D:=by dsimp [D];field_simp [E] <;> ring
  unfold scaled;dsimp only;rw [a,b,c,d]
  change e^2*MellinAllBPSComplexShell.quadratic _ _ _ A B C D _ _=_
  unfold MellinAllBPSComplexShell.quadratic
  generalize (p:ℂ)=P;generalize (i:ℂ)=I;generalize (j:ℂ)=J
  generalize (kt k:ℂ)=T;generalize (ku k:ℂ)=U
  ring

theorem symbol_limit (k:Weights) (p i j:ℕ) (t u t₀ u₀:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)^2*lifted k p i j (t/e+t₀) (u/e+u₀))
      (𝓝[≠] 0) (𝓝 (homogeneous k p i j t u)):=by
  have H:Continuous (fun e:ℝ=>scaled k p i j t u t₀ u₀ e):=by
    unfold scaled;fun_prop
  have J:=(H.continuousAt (x:=0)).continuousWithinAt (s:={0}ᶜ) |>.tendsto
  rw [Complex.ofReal_zero,top] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (original k p i j t u t₀ u₀ (by exact_mod_cast (show e≠0 from he))).symm

#print axioms symbol_limit
end
end AdS4CFT3.MellinAllBPSFlatNumerator
