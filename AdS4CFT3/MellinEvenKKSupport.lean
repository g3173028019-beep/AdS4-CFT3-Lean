import AdS4CFT3.MellinEvenKKBarnes
import AdS4CFT3.MellinEvenKKLocality
/-! # The actual D⁶R⁴ first-threshold spin cutoff for the entire even KK tower

For every p=4,6,8,... we apply the absolute four-Gamma measure and the
normalized descendant lightcone projector (conformal spin j+2) to the full
Bose/Ward-constrained local contact. Only j=0,2 can contribute among
even superprimary spins; the two physical low-spin values are not assumed. -/
namespace AdS4CFT3.MellinEvenKKSupport
open Real MeasureTheory Finset BarnesProfile BarnesFirst MellinMackMoments MellinQuadrature
open MellinD6MixedWard MellinEvenKKThreshold MellinEvenKKLocality MellinEvenKKBarnes
noncomputable section
def ws (d a b c:ℂ):ℕ→ℂ
 | 0=>a+b*d^2+c*d^4
 | 1=> -(1+2*d)*b-(1+4*d+6*d^2+4*d^3)*c
 | 2=>b+(7+12*d+6*d^2)*c
 | 3=> -(6+4*d)*c
 | 4=>c
 | _=>0
theorem expand (d a b c v:ℂ):a+b*v^2+c*v^4=∑i∈range 5,ws d a b c i*rise (d+v) i:=by
  norm_num [sum_range_succ,ws,rise];ring
def point (n:ℕ)(M:Amp)(j:ℕ)(r:ℝ):ℂ:=K (n+1) r*MellinRCurrent.R (sh n M (v r))*
    binomC (v r-(d (n+1):ℂ)) j
def weights (n:ℕ){M:Amp}(D:Local (tag n M)):=ws (d (n+1)) (D.PY.coeff 0) (D.PY.coeff 2) (D.PY.coeff 4)
theorem decomp (n:ℕ){M:Amp}(D:Local (tag n M))(W:Input n M)
    (C:Continuous (fun v=>MellinRCurrent.R (sh n M v)))(j:ℕ)(r:ℝ):
    point n M j r=∑i∈range 5,weights n D i*basis (n+1) i j r:=by
  rw [point,continuous_selection n D W C,expand (d (n+1)) _ _ _ (v r),mul_sum,sum_mul]
  apply sum_congr rfl;intro i hi
  simp only [basis,weights,show z (d (n+1)) r=(d (n+1):ℂ)+v r from rfl];ring
theorem weighted_integral {ι:Type*}(S:Finset ι)(w:ι→ℂ)(f:ι→ℝ→ℂ)(I:∀i∈S,Integrable (f i)):
    B (fun r=>∑i∈S,w i*f i r)=∑i∈S,w i*B (f i):=by
  unfold B
  rw [integral_finsetSum S (fun i hi=>(I i hi).const_mul (w i)),mul_sum]
  apply sum_congr rfl;intro i hi;rw [integral_const_mul];ring
def measurement (n j:ℕ)(M:Amp):ℂ:=proj (n+1) (j+2) (point n M)
theorem measured (n j:ℕ){M:Amp}(D:Local (tag n M))(W:Input n M)
    (C:Continuous (fun v=>MellinRCurrent.R (sh n M v))):
    measurement n j M=∑i∈range 5,weights n D i*(MellinEvenKKOrthogonal.projected (n+1) (j+2) i:ℂ):=by
  have H (l:ℕ):B (point n M l)=∑i∈range 5,weights n D i*B (basis (n+1) i l):=by
    rw [show point n M l=_ from funext (decomp n D W C l)]
    exact weighted_integral _ _ _ (fun i _=>(contour (n+1) i l).1)
  simp only [measurement,←MellinEvenKKBarnes.measured,proj,H,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro l hl;ring
theorem high (n j:ℕ)(hj:2<j){M:Amp}(D:Local (tag n M))(W:Input n M)
    (C:Continuous (fun v=>MellinRCurrent.R (sh n M v))):measurement n j M=0:=by
  rw [measured n j D W C];apply sum_eq_zero;intro i hi
  rw [MellinEvenKKOrthogonal.orthogonal _ _ _ (by have :=mem_range.mp hi;omega)];simp
#print axioms measured
#print axioms high
end
end AdS4CFT3.MellinEvenKKSupport
