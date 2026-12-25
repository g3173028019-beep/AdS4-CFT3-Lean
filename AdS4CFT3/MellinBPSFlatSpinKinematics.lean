import AdS4CFT3.MellinBPSFlatChargeVertexLevels
import AdS4CFT3.MellinBPSFlatSpinMass
import AdS4CFT3.MellinAllBPSFlatNumerator
/-!
# Average of the actual constrained kinetic numerator over exchanged KK levels

For fixed polarization i,j the only term depending on the exchanged
supermultiplet is one quadratic Casimir. Its constant and its signed
spectral mean were computed without reference to a flat Ward zero.
The third relative momentum is retained explicitly in this statement.
-/
namespace AdS4CFT3.MellinBPSFlatSpinKinematics
open Finset
open MellinAllBPSExchangeSupport (Weights low)
open MellinAllBPSExchangeResidue (total kt ku)
open MellinAllBPSFlatNumerator (K₂ homogeneous)
open MellinBPSFlatSpinTelescoper (F W mass casimir)
noncomputable section

theorem actual {k:Weights} (ev:(total k)%2=0) (i j z:ℕ) {s t u:ℂ} (plane:s+t+u=0):
    homogeneous k (low k+2*(i+j+z)) i j t u=
    4*(-(i:ℂ)*(i+(ku k/2:ℕ))*s*t-(j:ℂ)*(j+(kt k/2:ℕ))*s*u+
      (z:ℂ)*((low k:ℂ)+2*((i:ℂ)+j)+1+z)*t*u):=by
  obtain ⟨L,_,U,T⟩:=MellinBPSFlatChargeVertexLevels.polar_rank ev
  have l:(low k:ℂ)=(ku k/2:ℕ)+(kt k/2:ℕ):=by exact_mod_cast L
  have a:(ku k:ℂ)=2*((ku k/2:ℕ):ℂ):=by exact_mod_cast U
  have b:(kt k:ℂ)=2*((kt k/2:ℕ):ℂ):=by exact_mod_cast T
  unfold homogeneous K₂
  push_cast
  rw [a,b,l,show s= -t-u by linear_combination plane]
  ring

theorem absolute {k:Weights} (ev:(total k)%2=0) (i j N M:ℕ) (nm:N≤M)
    {s t u:ℂ} (plane:s+t+u=0):
    let v:=low k+2*(i+j)
    (∑z∈range (N+1),(W v N M z:ℂ)*homogeneous k (low k+2*(i+j+z)) i j t u)=
    4*(-(i:ℂ)*(i+(ku k/2:ℕ))*s*t-(j:ℂ)*(j+(kt k/2:ℕ))*s*u-(N:ℂ)*M*t*u)*
       (1/(F N*F M*F (v+1+N+M)):ℚ):=by
  let v:=low k+2*(i+j)
  let c:= -(i:ℂ)*(i+(ku k/2:ℕ))*s*t-(j:ℂ)*(j+(kt k/2:ℕ))*s*u
  have A:(∑z∈range (N+1),(W v N M z:ℂ))=(mass v N M:ℂ):=by unfold mass;push_cast;rfl
  have B:(∑z∈range (N+1),((z:ℂ)*(v+1+z))*(W v N M z:ℂ))=
    -((N:ℂ)*M)*(mass v N M:ℂ):=by exact_mod_cast casimir v N M nm
  have V:(v:ℂ)=low k+2*((i:ℂ)+j):=by unfold v;push_cast;rfl
  dsimp only
  calc
    _=4*c*(∑z∈range (N+1),(W v N M z:ℂ))+
      (4*t*u)*(∑z∈range (N+1),((z:ℂ)*(v+1+z))*(W v N M z:ℂ)):=by
        rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro z hz
        rw [actual ev _ _ _ plane,V];unfold c;ring
    _=_:=by rw [A,B,MellinBPSFlatSpinMass.closed v N M nm];unfold c;ring

#print axioms actual
#print axioms absolute
end
end AdS4CFT3.MellinBPSFlatSpinKinematics
