import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularDyonicGraph
/-!
# Holomorphic physical extremal dyonic response away from threshold

A single function of complex frequency supplies the true
arbitrary-source electromagnetic and normal responses.
There are no additional poles on the positive-real half-plane
or at any nonzero point of its closed axis. Analysis of the
finite-K zero-frequency threshold is not used here.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure AnnularRegular (G:ℂ→ℂ):Prop where
  hol:DifferentiableOn ℂ G openRight
  closed:ContinuousOn G closedPuncturedRight
lemma AnnularRegular.const (z:ℂ):AnnularRegular (fun _=>z):=⟨differentiableOn_const z,continuousOn_const⟩
lemma AnnularRegular.id:AnnularRegular (fun s=>s):=⟨differentiableOn_id,continuousOn_id⟩
lemma AnnularRegular.add {G H:ℂ→ℂ} (g:AnnularRegular G) (h:AnnularRegular H):AnnularRegular (fun s=>G s+H s):=
  ⟨g.hol.add h.hol,g.closed.add h.closed⟩
lemma AnnularRegular.sub {G H:ℂ→ℂ} (g:AnnularRegular G) (h:AnnularRegular H):AnnularRegular (fun s=>G s-H s):=
  ⟨g.hol.sub h.hol,g.closed.sub h.closed⟩
lemma AnnularRegular.neg {G:ℂ→ℂ} (g:AnnularRegular G):AnnularRegular (fun s=> -G s):=⟨g.hol.neg,g.closed.neg⟩
lemma AnnularRegular.mul {G H:ℂ→ℂ} (g:AnnularRegular G) (h:AnnularRegular H):AnnularRegular (fun s=>G s*H s):=
  ⟨g.hol.mul h.hol,g.closed.mul h.closed⟩
lemma AnnularRegular.const_mul {G:ℂ→ℂ} (g:AnnularRegular G) (z:ℂ):AnnularRegular (fun s=>z*G s):=
  (AnnularRegular.const z).mul g
lemma AnnularRegular.mul_const {G:ℂ→ℂ} (g:AnnularRegular G) (z:ℂ):AnnularRegular (fun s=>G s*z):=
  g.mul (AnnularRegular.const z)
lemma AnnularRegular.div_const {G:ℂ→ℂ} (g:AnnularRegular G) (z:ℂ):AnnularRegular (fun s=>G s/z):=
  ⟨g.hol.div_const z,g.closed.div_const z⟩
lemma AnnularRegular.div {G H:ℂ→ℂ} (g:AnnularRegular G) (h:AnnularRegular H)
    (N:∀s∈closedPuncturedRight,H s≠0):AnnularRegular (fun s=>G s/H s):=
  ⟨g.hol.div h.hol (fun s S=>N s (openRight_punctured S)),g.closed.div h.closed N⟩

lemma annular_R_regular (F:ExtremePhysicalFamily):
    AnnularRegular (fun s=>(annularR F s).energyMetric)∧
    AnnularRegular (fun s=>(annularR F s).energyElectric)∧
    AnnularRegular (fun s=>(annularR F s).densityMetric)∧
    AnnularRegular (fun s=>(annularR F s).densityElectric):=by
  let c:ℂ:=(rootP 3 F.K:ℂ)
  let e:ℂ:=(rootM 3 F.K:ℂ)
  let P:=extPolarAnnularGreen F.Kpos (roots (by norm_num:0≤(3:ℝ)) F.Kpos.le).1
  let M:=extPolarAnnularGreen F.Kpos (roots (by norm_num:0≤(3:ℝ)) F.Kpos.le).2
  have p:AnnularRegular P:=by
    obtain ⟨a,b⟩:=ext_polar_annular_green_regular F.Kpos (roots (by norm_num:0≤(3:ℝ)) F.Kpos.le).1
    exact ⟨a,b⟩
  have m:AnnularRegular M:=by
    obtain ⟨a,b⟩:=ext_polar_annular_green_regular F.Kpos (roots (by norm_num:0≤(3:ℝ)) F.Kpos.le).2
    exact ⟨a,b⟩
  exact ⟨((p.const_mul c).sub (m.const_mul e)).const_mul ((F.K:ℂ)/(6*(c-e))),
    (p.sub m).const_mul (4*(F.K:ℂ)*(F.μ:ℂ)/(3*(c-e))),
    (AnnularRegular.const _).add ((m.sub p).const_mul (c*e/(8*(F.μ:ℂ)*(c-e)))),
    ((m.const_mul c).sub (p.const_mul e)).div_const (c-e)⟩

lemma annular_axial_regular (F:ExtremePhysicalFamily):
    AnnularRegular (annularYY F)∧AnnularRegular (annularYA F)∧AnnularRegular (annularAA F):=by
  let c:ℂ:=(rootP 3 F.K:ℂ)
  let e:ℂ:=(rootM 3 F.K:ℂ)
  let P:=extAxialAnnularGreen F.K (rootP 3 F.K)
  let M:=extAxialAnnularGreen F.K (rootM 3 F.K)
  have p:AnnularRegular P:=by
    obtain ⟨a,b⟩:=ext_axial_annular_green_regular F.Kpos.le (roots (by norm_num:0≤(3:ℝ)) F.Kpos.le).1
    exact ⟨a,b⟩
  have m:AnnularRegular M:=by
    obtain ⟨a,b⟩:=ext_axial_annular_green_regular F.Kpos.le (roots (by norm_num:0≤(3:ℝ)) F.Kpos.le).2
    exact ⟨a,b⟩
  exact ⟨((p.const_mul c).sub (m.const_mul e)).div_const _,
    ((p.sub m).const_mul _).div_const _,
    ((m.const_mul c).sub (p.const_mul e)).div_const _⟩

theorem annular_electric_curve_regular (F:ExtremePhysicalFamily):
    AnnularRegular (annularL F)∧AnnularRegular (annularU F)∧AnnularRegular (annularV F)∧
    AnnularRegular (annularZ F)∧AnnularRegular (annularW F)∧AnnularRegular (annularT F)∧
    AnnularRegular (annularM F)∧AnnularRegular (annularN F):=by
  obtain ⟨t,w,v,l⟩:=annular_R_regular F
  obtain ⟨m,g,u⟩:=annular_axial_regular F
  have s:=AnnularRegular.id
  have n:∀s∈closedPuncturedRight,-s≠0:=fun s S=>neg_ne_zero.mpr (by simpa using S.2)
  exact ⟨s.neg.mul l,u.div s.neg n,((s.const_mul (-I)).div_const _).mul (v.sub (AnnularRegular.const _)),
    (g.div_const 2).sub (AnnularRegular.const _),w.const_mul _,t,m,(g.const_mul 2).div s.neg n⟩

theorem annular_den_regular (F:ExtremePhysicalFamily) (c b:ℝ):AnnularRegular (annularDen F c b):=by
  obtain ⟨l,u,_,_,_,_,_,_⟩:=annular_electric_curve_regular F
  exact (AnnularRegular.const _).add ((l.const_mul _).mul u)

lemma annular_hall_regular (F:ExtremePhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1):
    AnnularRegular (fun s=>labHall (annularL F s) (annularU F s) c b):=by
  obtain ⟨l,u,_,_,_,_,_,_⟩:=annular_electric_curve_regular F
  have D:=annular_den_regular F c b
  have h:=((AnnularRegular.const 1).sub (l.mul u)).const_mul ((c:ℂ)*(b:ℂ))
  exact h.div D (fun s S=>annular_den_nonzero F angle S)

theorem annular_lab_curves_regular (F:ExtremePhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1) (h g ex ey:ℂ):
    AnnularRegular (annularJX F c b h g ex ey)∧AnnularRegular (annularJY F c b h g ex ey)∧
    AnnularRegular (annularEnergy F c b h g ex ey)∧AnnularRegular (annularShear F c b h g ex ey):=by
  obtain ⟨l,u,v,z,w,t,m,n⟩:=annular_electric_curve_regular F
  have D:=annular_den_regular F c b
  have nz:∀s∈closedPuncturedRight,annularDen F c b s≠0:=fun s S=>annular_den_nonzero F angle S
  have H:=annular_hall_regular F angle
  refine ⟨?_,?_,?_,?_⟩
  · exact ((((l.div D nz).mul_const ex).add (H.mul_const ey)).add (((v.const_mul _).div D nz).mul_const h)).sub
      ((((l.const_mul _).mul z).div D nz).mul_const g)
  · exact ((((u.div D nz).mul_const ey).sub (H.mul_const ex)).add ((((u.const_mul _).mul v).div D nz).mul_const h)).add
      (((z.const_mul _).div D nz).mul_const g)
  · exact ((((w.const_mul _).div D nz).mul_const ex).sub
      ((((u.const_mul _).mul w).div D nz).mul_const ey)).add
      ((t.sub ((((w.const_mul _).mul u).mul v).div D nz)).mul_const h) |>.sub
      ((((w.const_mul _).mul z).div D nz).mul_const g)
  · exact (((((l.const_mul _).mul n).div D nz).mul_const ex).add
      (((n.const_mul _).div D nz).mul_const ey)).add
      ((((n.const_mul _).mul v).div D nz).mul_const h) |>.add
      ((m.sub ((((l.const_mul _).mul n).mul z).div D nz)).mul_const g)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
