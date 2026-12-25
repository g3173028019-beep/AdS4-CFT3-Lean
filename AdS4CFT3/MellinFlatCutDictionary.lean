import AdS4CFT3.MellinFlatMatching
import AdS4CFT3.MellinFlatSheets
import AdS4CFT3.MellinFlatUnitarity
/-! # Independent CFT Mellin and bulk unitarity calculations have the same cut

Start with the normalized highest Mellin symbol on the Euclidean ray and use
Penedones' p=2 map. In u=-s the mixed reduced limit is proportional to
+η u⁵√u; the R⁴|R⁴ limit to −η² u⁸√u, multiplying t(t−u). Both cuts are
reported in a single convention: upper *s* minus lower *s* equals −i times
the real density in the 11d unitarity formula. An arbitrary complex
polynomial (or continuous contact term) cancels from the jump. -/
namespace AdS4CFT3.MellinFlatCutDictionary
open Real Complex Filter Set MellinFlatMatching MellinFlatSheets
open scoped Topology Polynomial
noncomputable section
def spin (d:Bool):ℕ:=if d then 8 else 5
def norm (d:Bool)(η:ℝ):ℝ:=if d then -η^2*(fluxSquare*CS) else η*(fluxMixed*CM)
def pref (d:Bool)(η t:ℝ)(u:ℂ):ℂ:=(norm d η:ℂ)*t*(t-u)
def amplitude (d:Bool)(η t:ℝ)(Q:ℂ→ℂ)(u:ℂ):ℂ:=pref d η t u*branch (spin d) u+Q u
def edge (d:Bool)(s t η:ℝ):ℂ:=pref d η t (-(s:ℂ))*(-(s:ℂ))^(spin d)*(Real.sqrt s:ℂ)*I
theorem sides {s:ℝ}(hs:0<s)(d:Bool)(η t:ℝ)(Q:ℂ→ℂ)(hq:ContinuousAt Q (-(s:ℂ))):
    Tendsto (amplitude d η t Q) (𝓝[{z:ℂ|0≤z.im}] (-(s:ℂ))) (𝓝 (edge d s t η+Q (-(s:ℂ)))) ∧
    Tendsto (amplitude d η t Q) (𝓝[{z:ℂ|z.im<0}] (-(s:ℂ))) (𝓝 (-edge d s t η+Q (-(s:ℂ)))):=by
  have cp:ContinuousAt (pref d η t) (-(s:ℂ)):=by unfold pref;fun_prop
  have pw {S:Set ℂ}:Tendsto (fun z:ℂ=>z^(spin d)) (𝓝[S] (-(s:ℂ))) (𝓝 ((-(s:ℂ))^(spin d))):=(show Continuous (fun z:ℂ=>z^(spin d)) by fun_prop).continuousAt.continuousWithinAt.tendsto
  constructor
  · have h:=(cp.continuousWithinAt.tendsto.mul (pw.mul (upper hs))).add hq.continuousWithinAt.tendsto
    convert! h using 1;congr 1;unfold edge;ring
  · have h:=(cp.continuousWithinAt.tendsto.mul (pw.mul (lower hs))).add hq.continuousWithinAt.tendsto
    convert! h using 1;congr 1;unfold edge;ring
theorem join {s ρ:ℝ}(hs:0<s)(hρ:ρ∈Ioo 0 Real.pi)(d:Bool)(η t:ℝ)(Q:ℂ→ℂ)(hq:ContinuousAt Q (-(s:ℂ))):
    ∃lowerS upperS:ℂ,
      Tendsto (amplitude d η t Q) (𝓝[{u:ℂ|0≤u.im}] (-(s:ℂ))) (𝓝 lowerS) ∧
      Tendsto (amplitude d η t Q) (𝓝[{u:ℂ|u.im<0}] (-(s:ℂ))) (𝓝 upperS) ∧
      upperS-lowerS= -I*(MellinFlatUnitarity.cut s t ρ η d:ℂ):=by
  obtain ⟨a,b⟩:=sides hs d η t Q hq
  refine ⟨_,_,a,b,?_⟩
  obtain ⟨l,r⟩:=MellinFlatUnitarity.coefficients hs hρ η t
  cases d
  · rw [l];unfold edge pref norm spin;rw [weights.1];push_cast;norm_num;ring
  · rw [r];unfold edge pref norm spin;rw [weights.2];push_cast;norm_num;ring
/-- The absolute Mellin high-energy coefficients, including π and fractional powers. -/
theorem closed:
    CM=655360*(2:ℝ)^(1/6:ℝ)/((3:ℝ)^(5/3:ℝ)*Real.pi^(19/6:ℝ)) ∧
    CS=63078400/((2:ℝ)^(1/6:ℝ)*(3:ℝ)^(4/3:ℝ)*Real.pi^(23/6:ℝ)):=by
  have b5:B^5=(3:ℝ)^(5/3:ℝ):=by convert! rp (z:=3) (by norm_num) 5 3 using 1 <;>norm_num
  have b4:B^4=(3:ℝ)^(4/3:ℝ):=by convert! rp (z:=3) (by norm_num) 4 3 using 1 <;>norm_num
  have d19:D^19=Real.pi^(19/6:ℝ):=by convert! rp (z:=Real.pi) Real.pi_pos.le 19 6 using 1 <;>norm_num
  have d23:D^23=Real.pi^(23/6:ℝ):=by convert! rp (z:=Real.pi) Real.pi_pos.le 23 6 using 1 <;>norm_num
  rw [CM,CS,b5,b4,d19,d23];exact ⟨rfl,rfl⟩
#print axioms join
#print axioms closed
end
end AdS4CFT3.MellinFlatCutDictionary
