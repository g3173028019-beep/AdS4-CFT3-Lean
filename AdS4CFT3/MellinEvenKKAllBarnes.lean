import AdS4CFT3.MellinEvenKKAllShell
/-! # Actual all-twist Barnes measurements of the mixed D⁶R⁴ vertex

At twist τ=2m+2, recenter t using the actual external KK charge p.
The two transverse Gamma pairs and the conformal power reduce to the
same d=τ/4 kernel regardless of p. The analytic integral then gives
an all-twist raw high-spin cutoff and two explicit low measurements.
No interpretation as unmixed CFT eigenvalues is automatic at τ>p. -/
namespace AdS4CFT3.MellinEvenKKAllBarnes
open Finset MeasureTheory BarnesFirst MellinQuadrature MellinEvenKKBarnes MellinEvenKKWard
open MellinD6MixedWard MellinEvenKKSupport MellinEvenKKTomography MellinEvenKKAllShell MellinEvenKKData
noncomputable section
theorem chart (k m:ℕ)(w:ℂ):
    p (k+1)/4+1/2-(center k (p m)+2*w)/2=(d m:ℂ)-w ∧
    p (k+1)/4+1/2-(center k (p m)-2*w)/2=(d m:ℂ)+w ∧
    (center k (p m)+2*w)/2-p (k+1)/4-1/2=w-(d m:ℂ):=by
  constructor
  · simp only [center,d,p];push_cast;ring
  constructor <;>simp only [center,d,p] <;>push_cast <;>ring
def pointAt (k m:ℕ)(M:Amp)(q:ℕ)(r:ℝ):ℂ:=K m r*raw k M (p m) (v r)*MellinQuadrature.binomC (v r-(d m:ℂ)) q
def measuredAt (k m j:ℕ)(M:Amp):ℂ:=proj m (j+2) (pointAt k m M)
def Q (k m:ℕ){M:Amp}(F:FlatLocal k M):ℕ→ℂ:=ws (d m:ℂ) (q₀ F.g F.a (p m)) (q₂ F.g F.a (p m)) (q₄ F.g F.a (p m))
theorem decomp {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m j:ℕ)(r:ℝ):
    pointAt k m M j r=∑i∈range 5,Q k m F i*basis m i j r:=by
  rw [pointAt,all_energy F C,MellinEvenKKSupport.expand (d m) _ _ _ (v r),mul_sum,sum_mul]
  apply sum_congr rfl;intro i hi
  simp only [Q,basis,show BarnesProfile.z (d m) r=(d m:ℂ)+v r from rfl];ring
theorem measured {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m j:ℕ):
    measuredAt k m j M=total m j (q₀ F.g F.a (p m)) (q₂ F.g F.a (p m)) (q₄ F.g F.a (p m)):=by
  have H (l:ℕ):B (pointAt k m M l)=∑i∈range 5,Q k m F i*B (basis m i l):=by
    rw [show pointAt k m M l=_ from funext (decomp F C m l)]
    exact weighted_integral _ _ _ (fun i _=>(contour m i l).1)
  simp only [total,measuredAt,←MellinEvenKKBarnes.measured,proj,H,mul_sum,Q]
  rw [sum_comm];apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro l hl;unfold d;push_cast;ring
theorem cutoff {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m j:ℕ)(hj:2<j):measuredAt k m j M=0:=by
  rw [measured F C,total];apply sum_eq_zero;intro i hi
  rw [MellinEvenKKOrthogonal.orthogonal _ _ _ (by have :=mem_range.mp hi;omega)];simp
def scale (m:ℕ):ℂ:=(MellinEvenKKReduced.baseline m:ℂ)
def aa (m:ℕ):ℂ:=(MellinEvenKKLow.A ((m:ℚ)+1):ℂ)
def bb (m:ℕ):ℂ:=(MellinEvenKKLow.B ((m:ℚ)+1):ℂ)
def gg (m:ℕ):ℂ:=(MellinEvenKKLow.C ((m:ℚ)+1):ℂ)
theorem low {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m:ℕ):
    measuredAt k m 0 M=scale m*(aa m*q₂ F.g F.a (p m)+bb m*q₄ F.g F.a (p m)) ∧
    measuredAt k m 2 M=scale m*gg m*q₄ F.g F.a (p m):=by
  rw [measured F C,measured F C];exact MellinEvenKKData.raw m _ _ _
def rec₄ (k m:ℕ)(M:Amp):=measuredAt k m 2 M/(scale m*gg m)
def rec₂ (k m:ℕ)(M:Amp):=(measuredAt k m 0 M/scale m-bb m*rec₄ k m M)/aa m
theorem recover {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m:ℕ):
    rec₄ k m M=q₄ F.g F.a (p m) ∧ rec₂ k m M=q₂ F.g F.a (p m):=by
  have S:scale m≠0:=by unfold scale;exact_mod_cast (MellinEvenKKReduced.baseline_pos m).ne'
  have A:aa m≠0:=by unfold aa;exact_mod_cast (MellinEvenKKLow.positive m).1.ne'
  have G:gg m≠0:=by unfold gg;exact_mod_cast (MellinEvenKKLow.positive m).2.ne'
  have z:=low F C m
  have f:rec₄ k m M=q₄ F.g F.a (MellinEvenKKWard.p m):=by rw [rec₄,z.2];field_simp [S,G]
  exact ⟨f,by rw [rec₂,z.1,f];field_simp [S,A] <;>ring⟩
/-- Below the common twist threshold the Mellin double pole is absent,
not an additional spin candidate. Above it the cutoff applies. -/
theorem necessary {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(m j:ℕ)
    (nonzero:MellinEvenKKPole.weight (k+1) m*measuredAt k m j M≠0):k+1≤m ∧ j≤2:=by
  constructor
  · exact (MellinEvenKKPole.supported (k+1) m).mp (left_ne_zero_of_mul nonzero)
  · by_contra! e;exact nonzero (by rw [cutoff F C m j e,mul_zero])
#print axioms necessary
#print axioms recover
end
end AdS4CFT3.MellinEvenKKAllBarnes
