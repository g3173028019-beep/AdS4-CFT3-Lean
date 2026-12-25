import AdS4CFT3.TwistedABJMStarHandleExtension
/-! Boundary normal coordinates and the rescaled microscopic numerator. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix
namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

theorem initial_normal_scales:
    D.nA 0≠0 ∧ D.nB 0≠0 ∧ 1+D.nA 0≠0 ∧ 1-D.nB 0≠0:=by
  refine ⟨by simpa only [nA_zero] using D.normalA,by simpa only [nB_zero] using D.normalB,?_,?_⟩
  · rw [show 1+D.nA 0=(D.a/D.y₀)^k by rw [D.nA_zero];ring]
    exact pow_ne_zero _ (div_ne_zero D.na D.ny)
  · rw [show 1-D.nB 0=(D.b/D.y₀)^k by rw [D.nB_zero];ring]
    exact pow_ne_zero _ (div_ne_zero D.nb D.ny)

theorem first_normal_score_along_chart:
    ContinuousAt (fun p:CollisionSpace=>normalScoreA D.a D.b p.1 (D.nA p.2)) (0,0):=by
  have N:ContinuousAt (fun p:CollisionSpace=>D.nA p.2) (0,0):=D.all_coordinates_analytic.2.2.1.continuousAt
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.nA p.2)) (0,0):=continuousAt_fst.prodMk N
  exact (first_score_continuous (a:=D.a) (b:=D.b) (u:=D.nA 0) D.na D.distinct
    D.initial_normal_scales.1 D.initial_normal_scales.2.2.1).comp_of_eq (g:=fun (q:ℂ × ℂ)=>normalScoreA D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.nA p.2)) H rfl

theorem second_normal_score_along_chart:
    ContinuousAt (fun p:CollisionSpace=>normalScoreB D.a D.b p.1 (D.nB p.2)) (0,0):=by
  have N:ContinuousAt (fun p:CollisionSpace=>D.nB p.2) (0,0):=D.all_coordinates_analytic.2.2.2.1.continuousAt
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.nB p.2)) (0,0):=continuousAt_fst.prodMk N
  exact (second_score_continuous (a:=D.a) (b:=D.b) (v:=D.nB 0) D.nb D.distinct
    D.initial_normal_scales.2.1 D.initial_normal_scales.2.2.2).comp_of_eq (g:=fun (q:ℂ × ℂ)=>normalScoreB D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.nB p.2)) H rfl

theorem first_spectator_score_along_chart:
    ContinuousAt (fun p:CollisionSpace=>actualScore D.a D.b p.1 (D.sA p)) (0,0):=by
  obtain ⟨_,_,_,_,_,_,N,_⟩:=D.all_coordinates_analytic
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.sA p)) (0,0):=continuousAt_fst.prodMk N.continuousAt
  exact (regular_score_continuous (a:=D.a) (b:=D.b) (r:=D.sA (0,0))
    (by simpa only [sA_zero] using D.specAa) (by simpa only [sA_zero] using D.specAb)).comp_of_eq (g:=fun (q:ℂ × ℂ)=>actualScore D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.sA p)) H rfl

theorem second_spectator_score_along_chart:
    ContinuousAt (fun p:CollisionSpace=>actualScore D.a D.b p.1 (D.sB p)) (0,0):=by
  obtain ⟨_,_,_,_,_,_,_,N⟩:=D.all_coordinates_analytic
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.sB p)) (0,0):=continuousAt_fst.prodMk N.continuousAt
  exact (regular_score_continuous (a:=D.a) (b:=D.b) (r:=D.sB (0,0))
    (by simpa only [sB_zero] using D.specBa) (by simpa only [sB_zero] using D.specBb)).comp_of_eq (g:=fun (q:ℂ × ℂ)=>actualScore D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.sB p)) H rfl

theorem first_normal_chiral_along_chart:
    ContinuousAt (fun p:CollisionSpace=>firstChiralScale D.a D.b p.1 (D.nA p.2)) (0,0):=by
  have N:ContinuousAt (fun p:CollisionSpace=>D.nA p.2) (0,0):=D.all_coordinates_analytic.2.2.1.continuousAt
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.nA p.2)) (0,0):=continuousAt_fst.prodMk N
  exact (first_chiral_continuous (a:=D.a) (b:=D.b) (u:=D.nA 0) D.na D.initial_normal_scales.1).comp_of_eq (g:=fun (q:ℂ × ℂ)=>firstChiralScale D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.nA p.2)) H rfl

theorem second_normal_chiral_along_chart:
    ContinuousAt (fun p:CollisionSpace=>secondChiralScale D.a D.b p.1 (D.nB p.2)) (0,0):=by
  have N:ContinuousAt (fun p:CollisionSpace=>D.nB p.2) (0,0):=D.all_coordinates_analytic.2.2.2.1.continuousAt
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.nB p.2)) (0,0):=continuousAt_fst.prodMk N
  exact (second_chiral_continuous (a:=D.a) (b:=D.b) (v:=D.nB 0) D.nb D.initial_normal_scales.2.1).comp_of_eq (g:=fun (q:ℂ × ℂ)=>secondChiralScale D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.nB p.2)) H rfl

theorem first_spectator_chiral_along_chart:
    ContinuousAt (fun p:CollisionSpace=>relativeChiral D.a D.b p.1 (D.sA p)) (0,0):=by
  obtain ⟨_,_,_,_,_,_,N,_⟩:=D.all_coordinates_analytic
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.sA p)) (0,0):=continuousAt_fst.prodMk N.continuousAt
  exact (regular_chiral_continuous (a:=D.a) (b:=D.b) (r:=D.sA (0,0))
    (by simpa only [sA_zero] using div_ne_zero (mul_ne_zero D.nz D.na) D.ny)).comp_of_eq (g:=fun (q:ℂ × ℂ)=>relativeChiral D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.sA p)) H rfl

theorem second_spectator_chiral_along_chart:
    ContinuousAt (fun p:CollisionSpace=>relativeChiral D.a D.b p.1 (D.sB p)) (0,0):=by
  obtain ⟨_,_,_,_,_,_,_,N⟩:=D.all_coordinates_analytic
  have H:ContinuousAt (fun p:CollisionSpace=>(p.1,D.sB p)) (0,0):=continuousAt_fst.prodMk N.continuousAt
  exact (regular_chiral_continuous (a:=D.a) (b:=D.b) (r:=D.sB (0,0))
    (by simpa only [sB_zero] using div_ne_zero (mul_ne_zero D.nz D.nb) D.ny)).comp_of_eq (g:=fun (q:ℂ × ℂ)=>relativeChiral D.a D.b q.1 q.2) (f:=fun (p:CollisionSpace)=>(p.1,D.sB p)) H rfl

theorem scaled_determinant_continuous:ContinuousAt D.rescaledDet (0,0):=by
  have T:ContinuousAt (fun p:CollisionSpace=>p.1) (0,0):=continuousAt_fst
  have A:=D.first_normal_score_along_chart.add (T.mul D.second_spectator_score_along_chart)
  have B:=(T.mul D.first_spectator_score_along_chart).add D.second_normal_score_along_chart
  have Q:ContinuousAt (fun p:CollisionSpace=>(k:ℂ)^2*p.1^2) (0,0):=continuousAt_const.mul (T.pow 2)
  unfold rescaledDet;exact continuousAt_const.mul (Q.sub (A.mul B))

theorem scaled_chiral_product_continuous:ContinuousAt D.rescaledChirals (0,0):=by
  unfold rescaledChirals
  exact ((D.first_normal_chiral_along_chart.mul D.first_spectator_chiral_along_chart).mul
    D.second_normal_chiral_along_chart).mul D.second_spectator_chiral_along_chart

theorem scaled_handle_numerator_continuous:
    ContinuousAt D.rescaledDet (0,0) ∧ ContinuousAt D.rescaledChirals (0,0):=
  ⟨D.scaled_determinant_continuous,D.scaled_chiral_product_continuous⟩

end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star
