import AdS4CFT3.STUBallBPS
/-! # Arbitrary scalar amplitudes on a regular chiral Euclidean STU ball
The real product parameter governs the metric, not the individual complex
amplitudes. The BPS reduction applies uniformly, including mixed sources. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology
def dual (v:Triple) : Triple := fun i=> -cof v i
def field (v:Triple) (p r:ℝ) := scal v (f p (r^2))
lemma dual_tri (v:Triple) : tri (dual v)= -(tri v)^2 := by simp [dual,tri,cof];ring
lemma dual_rel (v:Triple) (i:Fin 3) : v i*dual v i= -tri v ∧
    cof (dual v) i=v i*tri v ∧ cof v i= -dual v i := by
  fin_cases i <;> simp [dual,tri,cof] <;> constructor <;> ring
lemma disk {v:Triple} {p:ℝ} (h:tri v=(p:ℂ)) (r:ℝ) (i:Fin 3) :
    1-field v p r i*field (dual v) p r i=(sig p (r^2):ℝ) := by
  unfold field scal sig;push_cast
  rw [show v i*(f p (r^2):ℝ)*(dual v i*(f p (r^2):ℝ))=(v i*dual v i)*(f p (r^2):ℝ)^2 by ring,(dual_rel v i).1,h];ring

theorem family_bps {p r:ℝ} {v:Triple} (hpV:tri v=(p:ℂ))
    (hp:-1<p) (hn:p≤0) (hr:0<r) (hr':r<1) :
    let y:=r^2
    (∀i,HasDerivAt (fun t:ℝ=>field v p t i) (v i*(fp p r:ℝ)) r ∧
      HasDerivAt (fun t:ℝ=>field (dual v) p t i) (dual v i*(fp p r:ℝ)) r) ∧
    @radialBPS 0 r (slope p y) (y*warp p y) (field v p r) (field (dual v) p r) (scal v (fp p r)) (scal (dual v) (fp p r)) := by
  let y:=r^2;let F:=f p y;let J:=slope p y
  have hy:y<1:=pow_lt_one₀ hr.le hr' (by decide)
  have hd:=d_pos hp hn hy.le
  have H:=equations hp hn (sq_nonneg r) hy
  have hd':r*fp p r= -2*y*(1+p)/(d p y)^2:=by unfold fp y;ring
  rw [←hd'] at H
  have E₁:((1-p^2*F^3)*(r*fp p r):ℝ)=(1-J)*sig p y*F*(1+p*F):=H.1
  have E₂:((1+p*F^3)*(r*fp p r):ℝ)=(-1-J)*sig p y*F*(1-F):=H.2.1
  dsimp only
  constructor
  · intro i
    have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (profile_has hd.ne')
    exact ⟨D.const_mul (v i),D.const_mul ((dual v) i)⟩
  · have tZ:tri (field v p r)=(p:ℂ)*(F:ℂ)^3 := by rw [field,tri_scal,hpV] <;> rfl
    have tT:tri (field (dual v) p r)= -(p:ℂ)^2*(F:ℂ)^3 := by rw [field,tri_scal,dual_tri v,hpV] <;> rfl
    have Z':∀i,field v p r i+cof (field (dual v) p r) i=v i*((F:ℂ)*(1+(p:ℂ)*F)) := by
      intro i;simp only [field];rw [cof_scal,(dual_rel v i).2.1,hpV];unfold scal;change _=v i*((F:ℂ)*(1+(p:ℂ)*F));ring
    have T':∀i,field (dual v) p r i+cof (field v p r) i=(dual v) i*((F:ℂ)*(1-F)) := by
      intro i;simp only [field];rw [cof_scal,(dual_rel v i).2.2];unfold scal;ring
    have he₁:=congrArg Complex.ofReal E₁;have he₂:=congrArg Complex.ofReal E₂
    push_cast at he₁ he₂
    refine ⟨fun i=>?_,fun i=>?_,?_⟩
    · rw [tT,disk hpV,Z'];unfold scal;change _=(1-(J:ℂ))*(sig p y:ℝ)*(v i*((F:ℂ)*(1+(p:ℂ)*F)))
      linear_combination (v i)*he₁
    · rw [tZ,disk hpV,T'];unfold scal;change _=(-1-(J:ℂ))*(sig p y:ℝ)*((dual v) i*((F:ℂ)*(1-F)))
      linear_combination ((dual v) i)*he₂
    · simp only [tZ,tT,disk hpV,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      have he:=H.2.2
      simp only [sub_eq_add_neg,neg_mul] at he ⊢
      exact_mod_cast he

end AdS4CFT3.STU
