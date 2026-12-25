import AdS4CFT3.TwistedABJMIndependentSplitWallSelector
import AdS4CFT3.TwistedABJMPhysicalSplitDisk
/-! # Both diagonal chiral sources reduce to smooth signed row statistics
The exact physical radial Bethe row replaces the diagonal force by
Chern--Simons momentum minus the off-diagonal four-chiral signed force.
The selector from the *actual* two chord clearances turns each signed
part into one smooth weight. Consequently the separated magnetic wall
corrections require neither rowwise absolute-force convergence nor
any guessed exponential scale on the near-wall eigenvalues. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Finset Filter
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal

def signedRadialDisk (α β q s:ℝ):ℝ:=
    diskLog (lowLeft α q) s+diskLog (lowRight α q) s-
      diskLog (highLeft β q) s-diskLog (highRight β q) s

def signedOffRow {n:ℕ}(α β:ℝ)(r x:Fin n→ℝ)(i:Fin n):ℝ:=
  ∑j∈univ.erase i,signedRadialDisk α β (x i+x j) |r i-r j|
def diagonalSource (b:Bool)(α β q:ℝ):ℝ:=
  if b then diagonalFirstSplit α q else diagonalSecondSplit β q
def signedSelector (b:Bool)(α β q:ℝ):ℝ:=
  if b then (clearanceSelector α β q+1)/2 else (clearanceSelector α β q-1)/2

def linearSignedRow {n:ℕ}(b:Bool)(α β k:ℝ)(r x:Fin n→ℝ)(i:Fin n):ℝ:=
    signedSelector b α β (2*x i)*(-k*r i+signedOffRow α β r x i)
def diagonalMoment {n:ℕ}(b:Bool)(α β:ℝ)(x:Fin n→ℝ):ℝ:=
    (∑i,diagonalSource b α β (2*x i))/canonicalScale n
def linearDiagonalMoment {n:ℕ}(b:Bool)(α β k:ℝ)(r x:Fin n→ℝ):ℝ:=
    (∑i,linearSignedRow b α β k r x i)/canonicalScale n

theorem split_signed_selector_cont (b:Bool)(α β:ℝ):Continuous (signedSelector b α β):=by
  cases b
  · exact ((clearance_selector_continuous α β).sub continuous_const).div_const 2
  · exact ((clearance_selector_continuous α β).add continuous_const).div_const 2

theorem physical_linear_diagonal_bound {α β:ℝ}(A:0<α)(B:0<β)(S:α+β<π):
    ∃K:ℝ,0≤K ∧ ∀ (b:Bool)(q H:ℝ),q∈openChamber α β →
      H= -(diagonalForce α β q) →
      |diagonalSource b α β q-signedSelector b α β q*H|≤K:=by
  obtain ⟨K,K0,L⟩:=uniformly_bounded_independent_diagonal_walls A B S
  refine ⟨K+1,by linarith,?_⟩
  intro b q H Q E
  have ⟨C,D⟩:=L q Q
  have ⟨U,V⟩:=original_signed_wall_selector_error A B S Q
  rw [show (clearanceSelector α β q+1)*diagonalForce α β q/(-2)=
    (clearanceSelector α β q+1)/2*H by rw [E];ring] at U
  rw [show (clearanceSelector α β q-1)*diagonalForce α β q/(-2)=
    (clearanceSelector α β q-1)/2*H by rw [E];ring] at V
  cases b
  · exact (abs_sub_le (diagonalSecondSplit β q) (max (diagonalForce α β q) 0)
      ((clearanceSelector α β q-1)/2*H)).trans (add_le_add D V)
  · exact (abs_sub_le (diagonalFirstSplit α q) (max (-(diagonalForce α β q)) 0)
      ((clearanceSelector α β q+1)/2*H)).trans (add_le_add C U)

theorem genuine_diagonal_two_weighted_row_limits {α β k:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (r x:∀n:ℕ,Fin n→ℝ)
    (X:∀n i,2*x n i∈openChamber α β)
    (E:∀n i,diagonalForce α β (2*x n i)=k*r n i-signedOffRow α β (r n) (x n) i)
    (b:Bool):
    Tendsto (fun n=>diagonalMoment b α β (x n)-linearDiagonalMoment b α β k (r n) (x n))
      atTop (𝓝 0):=by
  obtain ⟨K,K0,L⟩:=physical_linear_diagonal_bound A B S
  have T:=bounded_per_site_over_canonical_scale
    (fun n i=>diagonalSource b α β (2*x n i)-linearSignedRow b α β k (r n) (x n) i) K0
    (fun n i=>L b (2*x n i) (-k*r n i+signedOffRow α β (r n) (x n) i) (X n i)
      (by rw [E];ring))
  simpa only [diagonalMoment,linearDiagonalMoment,Finset.sum_sub_distrib,sub_div] using T

theorem linear_diagonal_moment_decompose {n:ℕ}(b:Bool)(α β k:ℝ)(r x:Fin n→ℝ):
    linearDiagonalMoment b α β k r x=
      (∑i,signedSelector b α β (2*x i)*(-k*r i))/canonicalScale n+
      (∑i,∑j∈univ.erase i,signedSelector b α β (2*x i)*
        signedRadialDisk α β (x i+x j) |r i-r j|)/canonicalScale n:=by
  unfold linearDiagonalMoment linearSignedRow signedOffRow
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib,add_div]

theorem diagonal_moment_limit_from_signed_weak_laws {α β k:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (r x:∀n:ℕ,Fin n→ℝ)
    (X:∀n i,2*x n i∈openChamber α β)
    (E:∀n i,diagonalForce α β (2*x n i)=k*r n i-signedOffRow α β (r n) (x n) i)
    (b:Bool)(W P:ℝ)
    (work:Tendsto (fun n=>(∑i,signedSelector b α β (2*x n i)*(-k*r n i))/canonicalScale n) atTop (𝓝 W))
    (pair:Tendsto (fun n=>(∑i,∑j∈univ.erase i,signedSelector b α β (2*x n i)*
      signedRadialDisk α β (x n i+x n j) |r n i-r n j|)/canonicalScale n) atTop (𝓝 P)):
    Tendsto (fun n=>diagonalMoment b α β (x n)) atTop (𝓝 (W+P)):=by
  have L:=work.add pair
  have M:Tendsto (fun n=>linearDiagonalMoment b α β k (r n) (x n)) atTop (𝓝 (W+P)):=
    L.congr (fun n=>(linear_diagonal_moment_decompose b α β k (r n) (x n)).symm)
  have H:=(genuine_diagonal_two_weighted_row_limits A B S r x X E b).add M
  simpa only [sub_add_cancel,zero_add] using H

#print axioms physical_linear_diagonal_bound
#print axioms diagonal_moment_limit_from_signed_weak_laws
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

