import AdS4CFT3.MellinEvenKKOPE
import AdS4CFT3.MellinD6TwistFourTree
/-! # Full all-energy elastic 2222 D⁶R⁴ tree in the measured polarization

The published inputs are CPY arXiv:1804.00949v3 (3.19),(3.20),(B.3),(B.4)
and the three ABJM coefficients in ACR arXiv:2107.10274 (2.31), with common
6^(2/3)/(π^(10/3) k^(4/3)) removed. We do not assume any spin spectrum.
At every complex s and angular v the exact finite-radius Y₁₁ polynomial
follows, including both lower-degree curvature terms. -/
namespace AdS4CFT3.MellinEvenKKElastic
open MellinWard MellinR4Vertex MellinEvenKKOPE MellinEvenKKPolyBarnes
open MellinEvenKKBarnes MellinEvenKKWard MellinEvenKKAllBarnes Polynomial
noncomputable section
structure Coeff where
  a:ℂ
  b:ℂ
  c:ℂ
  e:ℂ
  f:ℂ
  g:ℂ
def base (A:Coeff)(s t u:ℂ):Quad ℂ:=
  let y:=fun x=>A.a+A.b*x+A.c*x^2
  let z:=fun x=>A.e+A.f*x+A.g*x^2
  ⟨y s,z t,z u,y u,z s,y t⟩
def c₄ (P Q:ℂ):Coeff:=⟨
  P^2/4+6*Q/7-22*P/5+96/5,
  Q+2*P-736/35,
  -P/2+228/35,
  -104*Q/7-40*P/7+4672/35,
  2*Q-18*P/7-496/7,
  832/35⟩
def c₆ (P Q:ℂ):Coeff:=⟨
  P^3/4-102*P^2/11-10*P*Q/11+1152*P/11+608*Q/77-4096/11,
  2*P^2+P*Q-544*P/11-16*Q+21760/77,
  -P^2/2+180*P/11+40*Q/11-8192/77,
  -64*P^2/11-208*P*Q/11+14912*P/77-8000*Q/77-1536/7,
  -50*P^2/11+2*P*Q-11904*P/77+592*Q/11+44416/77,
  56*P-40*Q/11-16320/77⟩
def c₇ (P Q:ℂ):Coeff:=⟨
  13*P^3/4+P^2*Q/4-1326*P^2/11-2074*P*Q/143+14976*P/11+36*Q^2/13+15344*Q/143-53248/11,
  26*P^2+15*P*Q-7136*P/11+Q^2-2592*Q/11+40960/11,
  -13*P^2/2-P*Q/2+31172*P/143+8500*Q/143-204032/143,
  -11568*P^2/143-37288*P*Q/143+394816*P/143-296*Q^2/13-97664*Q/143-820736/143,
  -8460*P^2/143+278*P*Q/13-22256*P/11+2*Q^2+58368*Q/143+1271936/143,
  105056*P/143+2720*Q/143-40704/13⟩
def V (s v:ℂ):ℂ:=
  let t:=2-s/2+2*v;let u:=2-s/2-2*v;let P:=s^2+t^2+u^2;let Q:=s*t*u;
  (-1352960:ℂ)/9*MellinRCurrent.R (base (c₄ P Q) s t u)-
    220528*MellinRCurrent.R (base (c₆ P Q) s t u)+16016*MellinRCurrent.R (base (c₇ P Q) s t u)
def q₀ (s:ℂ):= -4*(9009*s^7-90090*s^6-776664*s^5+11493664*s^4-39224192*s^3+97650176*s^2-108709888*s+51118080)/81
def q₂ (s:ℂ):=256*(3003*s^5+10395*s^4-404166*s^3-275744*s^2-1173376*s-72320)/27
def q₄ (s:ℂ):= -7168*(143*s^3+2486*s^2+5680*s+5152)/3
set_option maxHeartbeats 2500000 in
theorem all_energy (s v:ℂ):V s v=q₀ s+q₂ s*v^2+q₄ s*v^4:=by
  simp only [V,base,c₄,c₆,c₇,MellinRCurrent.R,q₀,q₂,q₄];ring
theorem slices (u:ℂ):V 2 (u-1/2)=MellinD6Tree.V u ∧ V 4 u=MellinD6TwistFourTree.V u:=by
  rw [all_energy,all_energy,MellinD6Tree.projection,MellinD6TwistFourTree.projection]
  constructor <;>unfold q₀ q₂ q₄ <;>ring
def pol (s:ℂ):ℂ[X]:=C (q₀ s)+C (q₂ s)*X^2+C (q₄ s)*X^4
theorem val (s v:ℂ):(pol s).eval v=V s v:=by simp [pol,all_energy]
theorem deg (s:ℂ):(pol s).natDegree≤4:=by unfold pol;compute_degree
def logAt (m i:ℕ):ℂ:= -(MellinEvenKKPole.weight 0 m)/4*projection m (2*i+2) (pol (p m))
theorem cutoff (E:Expansion 0 logAt)(n i:ℕ)(hi:1 < i):E.a n i=0:=by
  apply subtraction E _ n i hi
  intro m j hj;rw [logAt,annihilate _ _ _ ((deg _).trans_lt (by omega)),mul_zero]
#print axioms all_energy
#print axioms cutoff
end
end AdS4CFT3.MellinEvenKKElastic
