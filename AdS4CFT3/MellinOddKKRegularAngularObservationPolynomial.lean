import AdS4CFT3.MellinOddKKRegularAngularLivePolynomial
/-!
# Actual regular shell angular observation: exact numerator and degree

At fixed D and observed displacement x the true finite-support
angular numerator, including all surviving Newton marks and
original beta weights, is a polynomial in M of degree ≤5D.
Its explicit denominator has degree ≤2D and is strictly positive
for physical z>1/2 and even M≥2D. This is a structural identity,
without interpolation or any new numerical samples.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFactoredLiveMark (angular)
open MellinOddKKPrunedShellNormalizedReadout (observed)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def obsPoly (z:ℚ) (D x:ℕ):ℚ[X]:=
  ∑u∈range (min x (2*D)+1),livePoly z D x (2*D-x+u)

def obsDenominator (z:ℚ) (D x:ℕ):ℚ[X]:=
  affineRisingPoly 2 (2*z-2*D+x) (2*D)

theorem live_index_bound {D x u:ℕ} (hu:u∈range (min x (2*D)+1)):
    2*D-x+u≤2*D:=by
  have h:=mem_range.mp hu
  have h1:=min_le_left x (2*D)
  have h2:=min_le_right x (2*D)
  omega

theorem obsPoly_exact (z:ℚ) (m D x:ℕ) (H:D≤m):
    let M:=2*m
    angular (z+D) (z-1/2) z (M-2*D) M M D x=
      (obsPoly z D x).eval (M:ℚ):=by
  let M:=2*m
  have E:2*D≤M:=by unfold M;omega
  change angular (z+D) (z-1/2) z (M-2*D) M M D x=_
  unfold angular obsPoly
  rw [min_eq_right E]
  change _ = (evalRingHom (M:ℚ)) _
  rw [map_sum]
  apply sum_congr rfl
  intro u hu
  exact even_live_exact z m D _ x H (live_index_bound hu)

theorem obsDenominator_eval (z M:ℚ) (D x:ℕ):
    (obsDenominator z D x).eval M=poch (2*(z+M-D)+x) (2*D):=by
  unfold obsDenominator
  rw [affineRisingPoly_eval,
    show 2*M+(2*z-2*(D:ℚ)+x)=2*(z+M-D)+x by ring]

theorem observed_exact (z:ℚ) (m D x:ℕ) (H:D≤m):
    let M:=2*m
    observed z M D x=(obsPoly z D x).eval (M:ℚ)/
      (obsDenominator z D x).eval (M:ℚ):=by
  let M:=2*m
  have E:2*D≤M:=by unfold M;omega
  change observed z M D x=(obsPoly z D x).eval (M:ℚ)/(obsDenominator z D x).eval (M:ℚ)
  unfold observed
  dsimp only
  rw [obsPoly_exact z m D x H,obsDenominator_eval,Nat.cast_sub E,
    show M-(M-2*D)=2*D by omega]
  push_cast
  rw [show 2*(z+(D:ℚ)+((M:ℚ)-2*D))+x=2*(z+M-D)+x by ring]
  simp [M]

theorem obsPoly_degree (z:ℚ) (D x:ℕ):
    (obsPoly z D x).natDegree≤5*D:=by
  unfold obsPoly
  apply natDegree_sum_le_of_forall_le
  intro u hu
  exact (livePoly_degree z D x _).trans (by have:=live_index_bound hu;omega)

theorem obsDenominator_degree (z:ℚ) (D x:ℕ):
    (obsDenominator z D x).natDegree≤2*D:=
  affineRisingPoly_degree 2 _ _

theorem obsDenominator_positive {z M:ℚ} (hz:1/2<z) (D x:ℕ)
    (HM:2*(D:ℚ)≤M):0<(obsDenominator z D x).eval M:=by
  rw [obsDenominator_eval]
  have D0:0≤(D:ℚ):=by positivity
  have X0:0≤(x:ℚ):=by positivity
  exact positive (by linarith) _

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
