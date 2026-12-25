import AdS4CFT3.MellinAllBPSMeromorphicExchange
import AdS4CFT3.MellinAllBPSChannelKinematics
/-!
# Pole readout of the full three-channel correlator on the physical Mandelstam plane

Here u=Σ/2−s−t is varied *with* s. No independent variation of
three constrained Mellin energies is used in the Laurent limit.
Crossed poles are explicitly excluded at the chosen point. Every
polarization is summed at the true invariant degree of the original
four weights. Supergravity's no-independent-contact presentation is
the published protected tree input; this does not assert a full
nonperturbative equivalence of ABJM and M theory.
-/
namespace AdS4CFT3.MellinAllBPSComplexShell
open Finset Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights pair low)
open MellinAllBPSExchangeResidue (K total kt ku ends scale)
open MellinAllBPSChannelKinematics (degree color)
open MellinAllBPSMeromorphicExchange (legs live holomorphic any_energy mass)
open MellinAllBPSPhysicalTower (tower pole)
noncomputable section

def quadratic (p i j Tm Tp Um Up κt κu:ℂ):ℂ:=
  2*i*(2*i+κu)*Tm*Tp+2*j*(2*j+κt)*Um*Up-
  2*j*(2+κu)*Tp*Um-2*i*(2+κt)*Up*Tm+
  (2*p-κt-κu)*(4+2*p+κt+κu)*(Um*Tm+i*j)/4+
  (κu+κt-2*p)*(κu+κt+2*p+4)*(i*Tm+j*Um)/4+
  2*i*j*(Tp*(2+κu)+Up*(2+κt))-8*i*j*Tp*Up

def lifted (k:Weights) (p i j:ℕ) (t u:ℂ):ℂ:=
  quadratic p i j (t-(kt k:ℂ)/4-(total k:ℂ)/4) (t+(kt k:ℂ)/4-(total k:ℂ)/4)
    (u-(ku k:ℂ)/4-(total k:ℂ)/4) (u+(ku k:ℂ)/4-(total k:ℂ)/4) (kt k) (ku k)

theorem restriction (k:Weights) (p i j:ℕ) (t u:ℝ):lifted k p i j t u=(K k p i j t u:ℂ):=by
  unfold lifted quadratic K MellinAllBPSExchangeResidue.quadratic MellinAllBPSExchangeResidue.tm
    MellinAllBPSExchangeResidue.tp MellinAllBPSExchangeResidue.um MellinAllBPSExchangeResidue.up
  push_cast;rfl

abbrev Label:=ℕ×ℕ×ℕ
def labels (k:Weights):Finset Label:=
  ((range (degree k+1)).product ((range (degree k+1)).product (legs k))).filter
    (fun a=>a.1+a.2.1≤degree k)

theorem physical {k:Weights} {a:Label} (ha:a∈labels k):
    MellinAllBPSExchangeSupport.transmits k a.2.2:=by
  have H:=mem_filter.mp ha
  exact (live k _).mp (mem_product.mp (mem_product.mp H.1).2).2

def vertex (N:ℝ) (k:Weights) (a:Label) (X Y Z t u:ℂ):ℂ:=
  let i:=a.1;let j:=a.2.1;let p:=a.2.2
  X^(degree k-i-j)*Y^i*Z^j*
    (scale N k*color k (degree k) p i j*((-1:ℝ)^(i+j+(p-low k)/2)/
      ((i.factorial:ℝ)*j.factorial*ends k p)):ℝ)*lifted k p i j t u

theorem vertex_cont (N:ℝ) (k:Weights) (a:Label) (X Y Z:ℂ) {T U:ℂ→ℂ} {z:ℂ}
    (hT:ContinuousAt T z) (hU:ContinuousAt U z):
    ContinuousAt (fun w=>vertex N k a X Y Z (T w) (U w)) z:=by
  unfold vertex lifted quadratic;fun_prop

def pane (N:ℝ) (k:Weights) (s t u X Y Z:ℂ):ℂ:=
  ∑a∈labels k,vertex N k a X Y Z t u*tower k a.2.2 s

def regular (k:Weights) (z:ℂ):Prop:=∀p∈legs k,∀m,z≠pole p m

theorem analytic_value (N:ℝ) (k:Weights) (X Y Z:ℂ) {S T U:ℂ→ℂ} {z:ℂ}
    (hS:ContinuousAt S z) (hT:ContinuousAt T z) (hU:ContinuousAt U z)
    (r:regular k (S z)):ContinuousAt (fun w=>pane N k (S w) (T w) (U w) X Y Z) z:=by
  unfold pane;apply tendsto_finsetSum;intro a ha
  have A:=physical ha
  have B:=holomorphic A (S z) (r _ ((live k _).mpr A))
  exact ((vertex_cont N k a X Y Z hT hU).mul (B.continuousAt.comp hS)).tendsto

def partner (k:Weights) (t s:ℂ):ℂ:=(total k:ℂ)/2-s-t
def full (N:ℝ) (k:Weights) (s t X Y Z:ℂ):ℂ:=
  let u:=partner k t s
  pane N k s t u X Y Z+pane N (pair k .t) t u s Z X Y+pane N (pair k .u) u t s Y X Z

def shell (N:ℝ) (k:Weights) (L:ℕ) (t X Y Z:ℂ):ℂ:=
  ∑a∈labels k,vertex N k a X Y Z t (partner k t (pole L 0))*(mass k a.2.2 L:ℂ)

theorem direct (N:ℝ) (k:Weights) (L:ℕ) (t X Y Z:ℂ):
    Tendsto (fun s=>(s-pole L 0)*pane N k s t (partner k t s) X Y Z)
      (𝓝[≠] pole L 0) (𝓝 (shell N k L t X Y Z)):=by
  have V (a:Label):ContinuousAt (fun s=>vertex N k a X Y Z t (partner k t s)) (pole L 0):=
    vertex_cont _ _ _ _ _ _ continuousAt_const (by unfold partner;fun_prop)
  have H (a:Label) (ha:a∈labels k):Tendsto
      (fun s=>vertex N k a X Y Z t (partner k t s)*((s-pole L 0)*tower k a.2.2 s))
      (𝓝[≠] pole L 0)
      (𝓝 (vertex N k a X Y Z t (partner k t (pole L 0))*(mass k a.2.2 L:ℂ))):=
    ((V a).continuousWithinAt (s:={pole L 0}ᶜ)).tendsto.mul (any_energy (physical ha) L)
  unfold pane shell;simp only [Finset.mul_sum]
  apply (tendsto_finsetSum (labels k) H).congr'
  exact .of_forall (fun s=>sum_congr rfl (fun a _=>by ring))

/-- The crossed analytic remainder makes no contribution to the
Laurent coefficient; multiple s-channel descendants at this energy
still add in the shell readout. -/
theorem full_residue (N:ℝ) (k:Weights) (L:ℕ) (t X Y Z:ℂ)
    (rt:regular (pair k .t) t) (ru:regular (pair k .u) (partner k t (pole L 0))):
    Tendsto (fun s=>(s-pole L 0)*full N k s t X Y Z) (𝓝[≠] pole L 0)
      (𝓝 (shell N k L t X Y Z)):=by
  let w:=pole L 0
  let rem (s:ℂ):=pane N (pair k .t) t (partner k t s) s Z X Y+
    pane N (pair k .u) (partner k t s) t s Y X Z
  have U:ContinuousAt (partner k t) w:=by unfold partner;fun_prop
  have T:ContinuousAt rem w:=(analytic_value N (pair k .t) Z X Y continuousAt_const U continuousAt_id rt).add
    (analytic_value N (pair k .u) Y X Z U continuousAt_const continuousAt_id ru)
  have D:ContinuousAt (fun s:ℂ=>(s-w)*rem s) w:=(continuousAt_id.sub continuousAt_const).mul T
  have zero:Tendsto (fun s:ℂ=>(s-w)*rem s) (𝓝[≠] w) (𝓝 0):=by
    simpa only [sub_self,zero_mul] using (D.continuousWithinAt (s:={w}ᶜ)).tendsto
  have V:=(direct N k L t X Y Z).add zero
  rw [add_zero] at V;apply V.congr'
  exact .of_forall (fun s=>by dsimp [rem,w,full];ring)

#print axioms restriction
#print axioms direct
#print axioms full_residue
end
end AdS4CFT3.MellinAllBPSComplexShell
