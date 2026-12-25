import AdS4CFT3.D4FluxUnitaryFundamentalPieri
import AdS4CFT3.D4FluxTwoNodeFourierFactorization

/-! # Gauge-invariant meson multiplicity in the finite-rank ordinary index

A forward bifundamental scalar carries the full trace on one gauge
node and the conjugate trace on the other. The backward scalar
interchanges these traces. Integrating their product against both
ordered-root numerators projects to precisely one color contraction
for every n≥1, even when the gauge ranks exceed the flavor weights.
With both scalar doublets restored this gives (r+r⁻¹)(s+s⁻¹), not
n² times that character. This step concerns the neutral mixed
two-scalar term; monopole sectors are counted separately. -/
noncomputable section
namespace AdS4CFT3.D4FluxUnitaryMesonColorTrace
open MeasureTheory
open scoped ComplexConjugate
open D4FluxResidualWeylAlternant (Cartan Charge alt sgn permute amp staircase wave)
open D4FluxUnitaryFundamentalPieri (fundamental top fundamental_wave meson)
open D4FluxIndexHaarProjection (Holonomy character edge at_edge probability)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxUnitaryBlockDenominator (block fourier two_nodes ratio)
open D4FluxTwoNodeFourierFactorization (Label vacuumAmp packet)
def node {n:ℕ} (b:Bool) (x:Holonomy (Color n)):Cartan n:=fun i=>x (b,i)
def forward {n:ℕ} (x:Holonomy (Color n)):ℂ:=∑i:Fin n,∑j:Fin n,character (edge (true,j) (false,i) 1) x
def backward {n:ℕ} (x:Holonomy (Color n)):ℂ:=∑i:Fin n,∑j:Fin n,character (edge (true,j) (false,i) (-1)) x
theorem pair {n:ℕ} (x:Holonomy (Color n)):
    forward x=conj (fundamental (node false x))*fundamental (node true x) := by
  simp only [forward,at_edge,ratio,fundamental,map_sum,Finset.sum_mul,Finset.mul_sum,node]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem reverse {n:ℕ} (x:Holonomy (Color n)):backward x=conj (forward x) := by
  simp only [backward,forward,map_sum,at_edge,AddCircle.fourier_neg]
theorem colored {n:ℕ} (x:Holonomy (Color n)):
    density x*(forward x*backward x)=
       (block (node false x)*(fundamental (node false x)*conj (fundamental (node false x))))*
       (block (node true x)*(fundamental (node true x)*conj (fundamental (node true x)))) := by
  have D:density x=block (node false x)*block (node true x):=two_nodes x
  rw [D,reverse,pair,map_mul,Complex.conj_conj];ring
def mesonCharge {n:ℕ} (u:Label (n+1)):Charge (n+1):=permute (top n) u.1-permute (top n) u.2
theorem particles {n:ℕ} (x:Cartan (n+1)):
    block x*(fundamental x*conj (fundamental x))=packet mesonCharge vacuumAmp x := by
  calc
    _=alt (top n) x*conj (alt (top n) x):=by rw [←fundamental_wave,D4FluxUnitaryBlockDenominator.fourier,map_mul];ring
    _=_:=amp _ _ x
theorem mixed (n:ℕ):
    (∫x:Holonomy (Color (n+1)),density x*(forward x*backward x) ∂probability (Color (n+1)))=((n+1).factorial:ℂ)^2 := by
  simp_rw [colored,particles]
  change (∫x:Holonomy (Color (n+1)),packet mesonCharge vacuumAmp (fun i=>x (false,i))*packet mesonCharge vacuumAmp (fun i=>x (true,i)) ∂probability (Color (n+1)))=_
  rw [D4FluxTwoNodeFourierFactorization.factor]
  simp_rw [←particles,meson,pow_two]
def oriented {n:ℕ} (r s:ℂ) (x:Holonomy (Color n)):ℂ:=
  ((r+r⁻¹)*forward x)*((s+s⁻¹)*backward x)
theorem singlet (n:ℕ) (r s:ℂ):
    (((n+1).factorial:ℂ)^2)⁻¹*
      (∫x:Holonomy (Color (n+1)),density x*oriented r s x ∂probability (Color (n+1)))=(r+r⁻¹)*(s+s⁻¹) := by
  have E (x:Holonomy (Color (n+1))):density x*oriented r s x=
     ((r+r⁻¹)*(s+s⁻¹))*(density x*(forward x*backward x)):=by unfold oriented;ring
  simp_rw [E];rw [integral_const_mul,mixed]
  have h:((n+1).factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
end AdS4CFT3.D4FluxUnitaryMesonColorTrace
#print axioms AdS4CFT3.D4FluxUnitaryMesonColorTrace.singlet
