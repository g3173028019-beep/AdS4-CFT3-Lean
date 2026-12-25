import AdS4CFT3.MellinBPSFlatOnePolarSpectrum
/-!
# Entire original channel after summing radial modes, KK levels and tensor labels

For E≥2 the i+j=E outside edge is empty even though it occurred in
the original constrained three-index support. The remaining simplex
has degree E−1. Its three lowering terms collapse onto one copy of
the *published* E−2 polarization polynomial. Neither selecting a
polarization specialization nor dividing by one of X,Y,Z is used.
-/
namespace AdS4CFT3.MellinBPSFlatSpinSummedChannel
open Finset
open MellinAllBPSExchangeSupport (Weights)
open MellinAllBPSExchangeResidue (total kt ku ks)
open MellinAllBPSChannelKinematics (degree)
open MellinAllBPSPhysicalFlatPlane (direct)
open MellinBPSFlatPhysicalReindex (width object)
open MellinBPSFlatOnePolarSpectrum (strength averaged)
open MellinBPSPublishedFlatPolar (trace cycle reduced)
open MellinBPSFlatPolarLowering (simplex trace_eq)
open MellinBPSUniversalFlatChannelSymbol (mon polynomial factor printed)
noncomputable section

theorem rotate (n:ℕ) (G:ℕ→ℕ→ℕ→ℂ):
    trace n G=∑i∈range (n+1),∑j∈range (n-i+1),G (n-i-j) i j:=by
  calc
    _=trace n (fun i j z=>G j z i):=cycle n G
    _=trace n (fun i j z=>G z i j):=cycle n (fun i j z=>G j z i)
    _=_:=trace_eq n _

theorem clip {e:ℕ} (h:0<e) (f:ℕ→ℕ→ℂ) (cut:∀i j,i+j=e→f i j=0):
    (∑i∈range (e+1),∑j∈range (e-i+1),f i j)=
      ∑i∈range e,∑j∈range ((e-1)-i+1),f i j:=by
  rw [sum_range_succ];simp only [Nat.sub_self,zero_add,range_one,sum_singleton,
    cut e 0 (by omega),add_zero]
  apply sum_congr rfl;intro i hi
  have I:=mem_range.mp hi
  rw [sum_range_succ,cut i (e-i) (by omega),add_zero,
    show (e-1)-i+1=e-i by omega]

theorem polar_sum {k:Weights} (w:width k) (ev:(total k)%2=0) (h:2≤degree k)
    (N:ℝ) {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ):
    direct N k s t u X Y Z=strength N k s*
      polynomial (ks k/2) (ku k/2) (kt k/2) (degree k-2) s t u X Y Z:=by
  let e:=degree k
  let f:=fun i j=>∑z∈range (degree k-i-j),object N k i j (i+j+z) s t u X Y Z
  let M:=mon (ks k/2) (ku k/2) (kt k/2) X Y Z
  let G:=fun (x i j:ℕ)=> -X*(t*u*((x:ℂ)*(x+(ks k/2:ℕ)))*M x i j+
      s*t*((i:ℂ)*(i+(ku k/2:ℕ)))*M x i j+s*u*((j:ℂ)*(j+(kt k/2:ℕ)))*M x i j)
  have first:direct N k s t u X Y Z=∑i∈range (e+1),∑j∈range (e-i+1),f i j:=
    MellinBPSFlatPhysicalReindex.original w ev (by omega) N plane X Y Z
  have cut i j (H:i+j=e):f i j=0:=by
    dsimp only [f];rw [show degree k-i-j=0 by change e-i-j=0;omega];simp
  have val i j (H:i+j<e):f i j=strength N k s*G (e-1-i-j) i j:=by
    have V:=averaged w ev h N i j H plane X Y Z
    change f i j=_ at V
    rw [V,show e-1-i-j=degree k-i-j-1 by unfold e;omega]
    dsimp only [G,M];ring
  have D:e-1+1=e:=by change degree k-1+1=degree k;omega
  have C:e-1=(degree k-2)+1:=by unfold e;omega
  rw [first,clip (by change 0<degree k;omega) f cut]
  calc
    _=strength N k s*trace (e-1) G:=by
      rw [rotate,D,mul_sum];apply sum_congr rfl;intro i hi;rw [mul_sum]
      apply sum_congr rfl;intro j hj;have I:=mem_range.mp hi;have J:=mem_range.mp hj
      exact val _ _ (by omega)
    _=_:=by rw [C];rfl

theorem actual {k:Weights} (w:width k) (ev:(total k)%2=0) (h:2≤degree k)
    (N:ℝ) {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ):
    direct N k s t u X Y Z= -strength N k s/((degree k-2).factorial:ℂ)*
      X*(t*u*X+s*t*Y+s*u*Z)*reduced k (degree k-2) X Y Z:=by
  rw [polar_sum w ev h N plane,factor,printed]
  have F:((degree k-2).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (degree k-2)
  field_simp [F] <;> ring

#print axioms actual
end
end AdS4CFT3.MellinBPSFlatSpinSummedChannel
