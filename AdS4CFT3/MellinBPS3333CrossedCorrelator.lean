import AdS4CFT3.MellinBPS3333MassiveTower
/-!
# Full identical charge-three tree correlator, with all Bose images

The three homogeneous polarizations are X=t₁₂t₃₄, Y=t₁₃t₂₄,
Z=t₁₄t₂₃. Using them prevents spurious singularities when any
polarization vanishes. The physical Mandelstam plane is s+t+u=6
for external half-BPS dimension 3/2. Consequently no argument that
requires *all three* real channels below 2 would be sufficient. The
massive tower here is absolutely convergent away from its poles
in each complex channel, with no simultaneous subthreshold assumption.
-/
namespace AdS4CFT3.MellinBPS3333CrossedCorrelator
open Real Filter
open scoped Topology
open MellinBPS3333MassiveTower (mass mass_L1)
noncomputable section

def pole (m:ℕ):ℂ:=2+2*(m:ℂ)
def resolvent (s:ℂ):ℂ:=∑'m:ℕ,(mass m:ℂ)/(s-pole m)

theorem absolute (s:ℂ):Summable (fun m:ℕ=>(mass m:ℂ)/(s-pole m)):=by
  apply Summable.of_norm_bounded_eventually_nat mass_L1
  obtain ⟨n,hn⟩:=exists_nat_gt ‖s‖
  filter_upwards [eventually_ge_atTop n] with m hm
  have L:1≤‖s-pole m‖:=by
    rw [norm_sub_rev]
    have A:((pole m)-s).re≤‖(pole m)-s‖:=Complex.re_le_norm _
    have B:s.re≤‖s‖:=Complex.re_le_norm _
    have C:(n:ℝ)≤m:=by exact_mod_cast hm
    simp [pole,Complex.sub_re] at A
    linarith
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (MellinBPS3333MassiveTower.pos m)]
  exact div_le_self (MellinBPS3333MassiveTower.pos m).le L

theorem real_axis (s:ℝ):resolvent s=(MellinBPS3333MassiveTower.resolvent s:ℂ):=by
  unfold resolvent MellinBPS3333MassiveTower.resolvent
  rw [Complex.ofReal_tsum]
  apply tsum_congr;intro m
  unfold pole;push_cast;ring

def B (h i j:ℕ) (T U:ℂ):ℂ:=
  let P:ℂ:=4*(h:ℂ)*(h+1)
  4*(i:ℂ)^2*T^2+4*(j:ℂ)^2*U^2+
    (P-4*((i:ℂ)+j)-8*i*j)*T*U+(4*i*j-P*i)*T+(4*i*j-P*j)*U+P*i*j

theorem B_real (h i j:ℕ) (T U:ℝ):
    B h i j T U=(MellinAllBPSPairedResidue.boson h i j T U:ℂ):=by
  unfold B MellinAllBPSPairedResidue.boson;push_cast;ring

theorem B_swap (h i j:ℕ) (T U:ℂ):B h i j T U=B h j i U T:=by unfold B;ring

def stress (T U X Y Z:ℂ):ℂ:=B 1 0 0 T U*X^3-2*B 1 1 0 T U*X^2*Y-2*B 1 0 1 T U*X^2*Z
def massive (T U X Y Z:ℂ):ℂ:=
  B 2 0 0 T U*X^3-6*B 2 1 0 T U*X^2*Y-6*B 2 0 1 T U*X^2*Z+
    6*B 2 2 0 T U*X*Y^2+24*B 2 1 1 T U*X*Y*Z+6*B 2 0 2 T U*X*Z^2

theorem bosonic_swap (T U X Y Z:ℂ):
    stress T U X Y Z=stress U T X Z Y ∧ massive T U X Y Z=massive U T X Z Y:=by
  constructor
  · unfold stress;rw [B_swap 1 0 0 T U,B_swap 1 1 0 T U,B_swap 1 0 1 T U];ring
  · unfold massive;rw [B_swap 2 0 0 T U,B_swap 2 1 0 T U,B_swap 2 0 1 T U,
      B_swap 2 2 0 T U,B_swap 2 1 1 T U,B_swap 2 0 2 T U];ring

def C1 (N:ℝ):ℂ:=((-9)/(8*sqrt 2*π*N^(3/2:ℝ)):ℝ)
def C2 (N:ℝ):ℂ:=(16/(75*sqrt 2*π^2*N^(3/2:ℝ)):ℝ)
def direct (N:ℝ) (s t u X Y Z:ℂ):ℂ:=
  C1 N*stress (t-3) (u-3) X Y Z/(s-1)+C2 N*massive (t-3) (u-3) X Y Z*resolvent s

theorem stabilizer (N:ℝ) (s t u X Y Z:ℂ):
    direct N s t u X Y Z=direct N s u t X Z Y:=by
  unfold direct
  rw [(bosonic_swap (t-3) (u-3) X Y Z).1,(bosonic_swap (t-3) (u-3) X Y Z).2]

def full (N:ℝ) (s t u X Y Z:ℂ):ℂ:=
  direct N s t u X Y Z+direct N t s u Z Y X+direct N u t s Y X Z

theorem crossing (N:ℝ) (s t u X Y Z:ℂ):
    full N s t u X Y Z=full N t s u Z Y X ∧ full N s t u X Y Z=full N u t s Y X Z:=by
  constructor
  · unfold full;rw [stabilizer N u t s Y X Z];ring
  · unfold full;rw [stabilizer N t s u Z Y X];ring

/-- Physical reality and absolute normalization in the affine chart,
using the independently reduced source towers before crossing. -/
theorem actual {N:ℝ} (hN:0<N) (s t u σ τ:ℝ):
    direct N s t u 1 σ τ=
    ((MellinBPS3333MassiveTower.channel N s t u σ τ 1+
      MellinBPS3333MassiveTower.channel N s t u σ τ 2:ℝ):ℂ):=by
  rw [MellinBPS3333MassiveTower.all_masses hN]
  have t':(((t:ℂ)-3))=((t-3:ℝ):ℂ):=by push_cast;rfl
  have u':(((u:ℂ)-3))=((u-3:ℝ):ℂ):=by push_cast;rfl
  unfold direct C1 C2 stress massive
  rw [real_axis,t',u']
  simp only [B_real,MellinAllBPSFirstMixedAmplitudes.first,MellinAllBPSFirstMixedAmplitudes.second,
    MellinAllBPSPairedResidue.shifted]
  norm_num only [Nat.cast_ofNat,show ((3:ℝ)+3)/2=3 by norm_num]
  push_cast;ring

/-- Degree three is fixed by the charge of *every* external leg. -/
theorem scale (N:ℝ) (s t u X Y Z z:ℂ):
    full N s t u (z*X) (z*Y) (z*Z)=z^3*full N s t u X Y Z:=by
  unfold full direct stress massive;ring

#print axioms absolute
#print axioms crossing
#print axioms actual
end
end AdS4CFT3.MellinBPS3333CrossedCorrelator
