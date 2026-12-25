import AdS4CFT3.MellinEvenKKLow
/-! # First-shell observables for every 22pp tree in closed form

Only the quadratic and quartic coefficients of the physical Y₁₁ Mellin
polarization matter. The diagonal observable weights are strictly positive
at every charge, so the two finite-radius measurements can be inverted.
No physical value of either coefficient is postulated. -/
namespace AdS4CFT3.MellinEvenKKData
open Finset MellinD6MixedWard MellinEvenKKThreshold MellinEvenKKSupport
open MellinEvenKKOrthogonal MellinEvenKKReduced MellinEvenKKLow
noncomputable section
def total (b j:ℕ)(c₀ c₂ c₄:ℂ):ℂ:=∑i∈range 5,
  ws (((b:ℂ)+1)/2) c₀ c₂ c₄ i*(projected b (j+2) i:ℂ)
theorem comb (t:ℚ)(ht:0<t):
    (7+12*(t/2)+6*(t/2)^2)*A t-(6+4*(t/2))*(3*(t+2)/2*A t)+
      3*(t+2)*(t+3)^2/(2*t+5)*A t=B t:=by
  unfold B;field_simp (disch:=positivity);ring
theorem raw (b:ℕ)(c₀ c₂ c₄:ℂ):
    total b 0 c₀ c₂ c₄=(baseline b:ℂ)*((A ((b:ℚ)+1):ℂ)*c₂+(B ((b:ℚ)+1):ℂ)*c₄) ∧
    total b 2 c₀ c₂ c₄=(baseline b:ℂ)*(C ((b:ℚ)+1):ℂ)*c₄:=by
  have z {m i:ℕ}(h:i<m):(projected b m i:ℂ)=0:=by rw [MellinEvenKKOrthogonal.orthogonal b m i h];simp
  have s (m n:ℕ):(projected b m n:ℂ)=(baseline b:ℂ)*(R b m n:ℂ):=by rw [normalized];push_cast;rfl
  have b0:(0:ℚ)≤b:=Nat.cast_nonneg b
  have h:0<(b:ℚ)+1:=by positivity
  have l:=congrArg (fun x:ℚ=>(x:ℂ)) (comb ((b:ℚ)+1) h);push_cast at l
  constructor
  · norm_num only [total,Finset.sum_range_succ,Finset.sum_range_zero,ws,Nat.reduceAdd,z (m:=2) (i:=0) (by decide),z (m:=2) (i:=1) (by decide),s 2 2,s 2 3,s 2 4,two₂ _ b0,two₃ _ b0,two₄ _ b0]
    push_cast;linear_combination ((baseline b:ℂ)*c₄)*l
  · norm_num only [total,Finset.sum_range_succ,Finset.sum_range_zero,ws,Nat.reduceAdd,z (m:=4) (i:=0) (by decide),z (m:=4) (i:=1) (by decide),z (m:=4) (i:=2) (by decide),z (m:=4) (i:=3) (by decide),s 4 4,four₄ _ b0];ring
def t (n:ℕ):ℚ:=(n:ℚ)+2
theorem low (n:ℕ){M:Amp}(D:Local (tag n M))(W:Input n M)
    (reg:Continuous (fun v=>MellinRCurrent.R (sh n M v))):
    measurement n 0 M=(baseline (n+1):ℂ)*((A (t n):ℂ)*D.PY.coeff 2+(B (t n):ℂ)*D.PY.coeff 4) ∧
    measurement n 2 M=(baseline (n+1):ℂ)*(C (t n):ℂ)*D.PY.coeff 4:=by
  have E (j:ℕ):measurement n j M=total (n+1) j (D.PY.coeff 0) (D.PY.coeff 2) (D.PY.coeff 4):=by
    rw [measured n j D W reg];simp [total,weights,MellinEvenKKBarnes.d]
  rw [E,E];have h:=raw (n+1) (D.PY.coeff 0) (D.PY.coeff 2) (D.PY.coeff 4)
  exact (show ((n+1:ℕ):ℚ)+1=t n by unfold t;push_cast;ring) ▸ h
theorem invert (n:ℕ){M:Amp}(D:Local (tag n M))(W:Input n M)
    (reg:Continuous (fun v=>MellinRCurrent.R (sh n M v))):
    D.PY.coeff 4=measurement n 2 M/((baseline (n+1):ℂ)*(C (t n):ℂ)) ∧
    D.PY.coeff 2=(measurement n 0 M/(baseline (n+1):ℂ)-(B (t n):ℂ)*D.PY.coeff 4)/(A (t n):ℂ):=by
  have pos:=positive (n+1)
  rw [show ((n+1:ℕ):ℚ)+1=t n by unfold t;push_cast;ring] at pos
  have u:(A (t n):ℂ)≠0:=by exact_mod_cast pos.1.ne'
  have z:(C (t n):ℂ)≠0:=by exact_mod_cast pos.2.ne'
  have b:(baseline (n+1):ℂ)≠0:=by exact_mod_cast (baseline_pos (n+1)).ne'
  rw [(low n D W reg).1,(low n D W reg).2];constructor <;>field_simp [b,u,z] <;>ring
#print axioms low
#print axioms invert
end
end AdS4CFT3.MellinEvenKKData
