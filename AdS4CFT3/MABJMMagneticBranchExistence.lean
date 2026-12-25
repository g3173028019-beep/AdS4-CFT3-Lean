import AdS4CFT3.MABJMMagneticBranches
/-! Explicit regular horizons in both two-equal-flux branches,
including the merging point and positivity of every candidate.
This is the sufficiency counterpart to the earlier necessity
classification. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

theorem branch1_data {n:ℝ}(h:n∈Ioc 0 (1/3)):
    simplex (branch1plus n) (branch1minus n) n ∧
    branch1plus n*branch1minus n=n^2:=by
  have hD:0≤branch1Disc n:=by unfold branch1Disc;exact mul_nonneg (by linarith [h.1]) (by linarith [h.2])
  have sq:=sq_sqrt hD
  have sl:sqrt (branch1Disc n)<1-n:=by
    apply (sq_lt_sq₀ (sqrt_nonneg _) (by linarith [h.2])).mp
    rw [sq]
    unfold branch1Disc
    nlinarith [sq_pos_of_pos h.1]
  unfold branch1plus branch1minus
  refine ⟨⟨by positivity [show 0<1-n by linarith [h.2]],by linarith,h.1,by ring⟩,?_⟩
  unfold branch1Disc at sq ⊢
  nlinarith

theorem branch1_flux {n:ℝ}(h:n∈Ioc 0 (1/3)):
    nu (branch1plus n) (ps (branch1plus n) (branch1minus n) n)=n ∧
    nu (branch1minus n) (ps (branch1plus n) (branch1minus n) n)=n ∧
    nu n (ps (branch1plus n) (branch1minus n) n)=1-2*n:=by
  obtain ⟨hs,hp⟩:=branch1_data h
  have e:ps (branch1plus n) (branch1minus n) n=n:=by unfold ps;nlinarith [congrArg (fun z:ℝ=>z*n) hs.2.2.2,hp]
  have eq:nu (branch1plus n) (ps (branch1plus n) (branch1minus n) n)=nu (branch1minus n) (ps (branch1plus n) (branch1minus n) n):=(flux_pair_factor hs).mpr (Or.inr hp)
  have sum:=(flux_simplex hs).2.2.2
  have c:nu n (ps (branch1plus n) (branch1minus n) n)=1-2*n:=by rw [e];unfold nu;field_simp [h.1.ne'];ring
  rw [c] at sum
  exact ⟨by linarith,by linarith,c⟩

theorem branch2_data {n:ℝ}(h:n∈Ico (1/3) (1/2)):
    (0<branch2minus n ∧ branch2plus n<1/2) ∧
    (3*(branch2plus n)^2+(3*n-3)*branch2plus n+1-2*n=0) ∧
    (3*(branch2minus n)^2+(3*n-3)*branch2minus n+1-2*n=0):=by
  have hD:0≤branch2Disc n:=by unfold branch2Disc;exact mul_nonneg (by linarith [h.1]) (by linarith [h.1])
  have sq:=sq_sqrt hD
  have sl:sqrt (branch2Disc n)<1-n:=by
    apply (sq_lt_sq₀ (sqrt_nonneg _) (by linarith [h.2])).mp
    rw [sq];unfold branch2Disc;nlinarith [h.2]
  have sh:sqrt (branch2Disc n)<n:=by
    apply (sq_lt_sq₀ (sqrt_nonneg _) (by linarith [h.1])).mp
    rw [sq];unfold branch2Disc;nlinarith [h.2]
  unfold branch2plus branch2minus
  unfold branch2Disc at sq
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩ <;>unfold branch2Disc <;>nlinarith

theorem branch2_root_valid {n u:ℝ}(hu:u∈Ioo 0 (1/2))(he:3*u^2+(3*n-3)*u+1-2*n=0):
    simplex u u (1-2*u) ∧ nu u (ps u u (1-2*u))=n ∧ nu (1-2*u) (ps u u (1-2*u))=1-2*n:=by
  have hs:simplex u u (1-2*u):=⟨hu.1,hu.1,by linarith [hu.2],by ring⟩
  have p:=pair_pos hs
  have e:nu u (ps u u (1-2*u))=n:=by
    unfold nu
    apply (div_eq_iff p.ne').mpr
    unfold ps
    nlinarith [congrArg (fun z:ℝ=>z*u) he]
  have ss:=(flux_simplex hs).2.2.2
  rw [e] at ss
  exact ⟨hs,e,by linarith⟩

theorem branch2_valid {n:ℝ}(h:n∈Ico (1/3) (1/2)):
    (simplex (branch2plus n) (branch2plus n) (1-2*branch2plus n) ∧
    nu (branch2plus n) (ps (branch2plus n) (branch2plus n) (1-2*branch2plus n))=n ∧
    nu (1-2*branch2plus n) (ps (branch2plus n) (branch2plus n) (1-2*branch2plus n))=1-2*n) ∧
    (simplex (branch2minus n) (branch2minus n) (1-2*branch2minus n) ∧
    nu (branch2minus n) (ps (branch2minus n) (branch2minus n) (1-2*branch2minus n))=n ∧
    nu (1-2*branch2minus n) (ps (branch2minus n) (branch2minus n) (1-2*branch2minus n))=1-2*n):=by
  obtain ⟨⟨l,r⟩,p,m⟩:=branch2_data h
  have e:branch2minus n≤branch2plus n:=by unfold branch2minus branch2plus;linarith [sqrt_nonneg (branch2Disc n)]
  exact ⟨branch2_root_valid ⟨l.trans_le e,r⟩ p,branch2_root_valid ⟨l,e.trans_lt r⟩ m⟩

theorem equal_flux_classification {a b c n:ℝ}(h:simplex a b c)
    (ha:nu a (ps a b c)=n)(hb:nu b (ps a b c)=n)(hc:nu c (ps a b c)=1-2*n):
    (n≤1/3 ∧ c=n ∧ ((a=branch1plus n ∧ b=branch1minus n) ∨ (a=branch1minus n ∧ b=branch1plus n))) ∨
    (1/3≤n ∧ a=b ∧ c=1-2*a ∧ (a=branch2plus n ∨ a=branch2minus n)):=by
  rcases (flux_pair_factor h).mp (ha.trans hb.symm) with e|e
  · right;obtain ⟨hn,hc',hb'⟩:=branch2_necessity h ha e;exact ⟨hn,e,hc',hb'⟩
  · left;obtain ⟨hc',hn,hb'⟩:=branch1_necessity h hc e;exact ⟨hn,hc',hb'⟩

#print axioms branch1_flux
#print axioms branch2_valid
#print axioms equal_flux_classification
end AdS4CFT3.MABJM.Magnetic
