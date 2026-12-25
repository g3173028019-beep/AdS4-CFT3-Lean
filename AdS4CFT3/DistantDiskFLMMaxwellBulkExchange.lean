import AdS4CFT3.DistantDiskFLMMaxwellSeparatedLimit
import AdS4CFT3.DistantDiskFLMCurrentTail

/-!
# Actual bulk spin-one exchange reproduces the CFT₃ current tail

The free Maxwell normal-field propagator has been differentiated
and its separated limit established at arbitrary finite probe
depths. Convert both indices to orthonormal bulk components.
The two probe-response factors cancel the two propagator
normalizations in a gauge-invariant field-strength channel.
Using the standard leading replica vector OPE/modular input,
the equal-time contraction gives exactly 64/105, independent of
the depths and of g₄. This is not an interacting gauge entropy theorem
including arbitrary edge-mode prescriptions at finite G.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DistantDiskFLM.MaxwellImage

def localPref (L z a : ℝ) := z^2*a^2/L^4
def orthonormal (L g2 : ℝ) (l : V) (z a x : ℝ) (i j : Fin 3) :=
  localPref L z a*fieldKernel g2 (direction l x) z a i j
def probeNorm (L g2 z a : ℝ) := localPref L z a*(2*g2/π^2)
def physicalExchange (L g2 r R z a : ℝ) (l : V) (x : ℝ) :=
  coefficient 2*(r*R)^4*(∑i:Fin 3,∑j:Fin 3,(orthonormal L g2 l z a x i j/probeNorm L g2 z a)^2)
def normalizedInversion (l : V) (i j : Fin 3) := δ i j-2*l i*l j

theorem inversion_norm {l : V} (L : normSq l=1) :
    (∑i:Fin 3,∑j:Fin 3,normalizedInversion l i j^2)=3 := by
  have E : (∑i:Fin 3,∑j:Fin 3,normalizedInversion l i j^2)=3-4*normSq l+4*(normSq l)^2 := by
    simp [Fin.sum_univ_three,normalizedInversion,δ,normSq]; ring
  rw [E,L]; norm_num

theorem one_normalization {L g2 z a : ℝ} (lp : 0<L) (g : 0<g2) (Z : 0<z) (A : 0<a)
    {l : V} (N : normSq l=1) (i j : Fin 3) :
    Tendsto (fun x:ℝ=>(orthonormal L g2 l z a x i j/probeNorm L g2 z a)/x^4) (𝓝[>] (0:ℝ))
      (𝓝 (normalizedInversion l i j)) := by
  have P : localPref L z a≠0 := by unfold localPref; positivity
  have D:=((separated_bulk_field g2 N z a i j).const_mul (localPref L z a)).div_const (probeNorm L g2 z a)
  have E : localPref L z a*(2*g2/π^2*(δ i j-2*l i*l j))/probeNorm L g2 z a=
      normalizedInversion l i j := by
    unfold probeNorm normalizedInversion; field_simp [P,g.ne',pi_ne_zero] <;> ring
  rw [E] at D; apply D.congr; intro x
  unfold orthonormal; ring

theorem scaled_bulk_exchange {L g2 z a r R : ℝ} (lp : 0<L) (g : 0<g2) (Z : 0<z) (A : 0<a)
    {l : V} (N : normSq l=1) :
    Tendsto (fun x:ℝ=>physicalExchange L g2 r R z a l x/x^8) (𝓝[>] (0:ℝ))
      (𝓝 (64/105*(r*R)^4)) := by
  let q:=fun i j:Fin 3=>fun x:ℝ=>(orthonormal L g2 l z a x i j/probeNorm L g2 z a)/x^4
  have F (i j : Fin 3) : Tendsto (q i j) (𝓝[>] (0:ℝ)) (𝓝 (normalizedInversion l i j)) :=
    one_normalization lp g Z A N i j
  have I (i : Fin 3) : Tendsto (fun x=>∑j:Fin 3,(q i j x)^2) (𝓝[>] (0:ℝ))
      (𝓝 (∑j:Fin 3,normalizedInversion l i j^2)) :=
    tendsto_finsetSum _ (fun j _=>(F i j).pow 2)
  have J : Tendsto (fun x=>∑i:Fin 3,∑j:Fin 3,(q i j x)^2) (𝓝[>] (0:ℝ))
      (𝓝 (∑i:Fin 3,∑j:Fin 3,normalizedInversion l i j^2)) :=
    tendsto_finsetSum _ (fun i _=>I i)
  have H:=J.const_mul (coefficient 2*(r*R)^4)
  rw [inversion_norm N,m2_minus_two.2,show (64/315*(r*R)^4)*3=64/105*(r*R)^4 by ring] at H
  apply H.congr; intro x
  unfold physicalExchange q
  rw [m2_minus_two.2]
  simp only [div_eq_mul_inv,mul_pow,←Finset.sum_mul]; ring

#print axioms inversion_norm
#print axioms scaled_bulk_exchange
end AdS4CFT3.DistantDiskFLM.MaxwellImage
