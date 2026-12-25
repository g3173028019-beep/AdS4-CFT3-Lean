import AdS4CFT3.TwistedPhysicalFlavorSimplex
import AdS4CFT3.TwistedChamberOrbit
/-! # All regular physical level-one vacua in the moving three-flavor strip
The logarithmic labels are not prescribed here. The true slit logarithm has
phase strictly between -2π and 0. Each physical row therefore uses one of N
integer slots, all different by strict dissipativity and the two Weyl actions.
The constructed positive vacuum is the sole physical orbit admitting this
chart; roots on other charts or walls are not removed from the full index. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Set Chamber Chamber.Homotopy Independent Physical Abelian
def labels {N:ℕ}(p:Region)(k:ℕ)(η:ℝ)(v:Point N)(n:Cartan N→ℤ):Prop:=∀u,fullLog p k η v u=(n u:ℂ)*period
theorem solve_iff_labels {N k:ℕ}{p:Region}{η:ℝ}{v:Point N}(W:fullWindow p η v):
    (∀u,fourRows k 1 (fug (fullMass p η)) (hol v) u=1)↔∃n,labels p k η v n:=by
  constructor
  · intro h
    have E(u:Cartan N):∃j:ℤ,fullLog p k η v u=(j:ℂ)*period:=Complex.exp_eq_one_iff.mp ((exponentiation W u).trans (h u))
    exact ⟨fun u=>(E u).choose,fun u=>(E u).choose_spec⟩
  · rintro ⟨n,e⟩ u;rw [←exponentiation W];exact Complex.exp_eq_one_iff.mpr ⟨n u,e u⟩
theorem chi_phase {p:Region}{z:ℂ}(W:window p z):(logChi p z).im∈Ioo (-(2*Real.pi)) 0:=by
  have P:=Complex.neg_pi_lt_arg (-chi p z)
  have Q:=lt_of_le_of_ne (Complex.arg_le_pi (-chi p z)) (Complex.mem_slitPlane_iff_arg.mp (cut W)).1
  simp [logChi,Homotopy.center,Complex.mul_im,Complex.log_im];constructor <;>linarith
theorem actual_band {N:ℕ}{p:Region}{η:ℝ}{v:Point N}{n:Cartan N→ℤ}(W:fullWindow p η v)(C:physicalChart v)(E:labels p 1 η v n)(u:Cartan N):
    -(N:ℤ)<n u ∧ n u≤0:=by
  have range (f:Fin N→ℂ)(h:∀j,(f j).im∈Ioo (-(2*Real.pi)) 0):
      -(2*Real.pi)*(N:ℝ)≤(∑j,f j).im ∧ (∑j,f j).im≤0:=by
    rw [Complex.im_sum];constructor
    · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using sum_le_sum (s:=univ) (fun j _=>(h j).1.le)
    · exact sum_nonpos fun j _=>(h j).2.le
  have F: -(2*Real.pi)*(N:ℝ)≤(forceRow p (unshift η v) u).im ∧ (forceRow p (unshift η v) u).im≤0:=by
    cases u with
    | inl i=>exact range _ (fun j=>chi_phase (W i j))
    | inr j=>exact range _ (fun i=>chi_phase (W i j))
  have e:=congrArg Complex.im (E u);rw [log_form] at e
  simp [period,Complex.mul_im,Complex.mul_re] at e
  have l:-(N:ℝ)*(2*Real.pi)<(n u:ℝ)*(2*Real.pi):=by nlinarith [F.1,(C u).1]
  have h:(n u:ℝ)*(2*Real.pi)<1*(2*Real.pi):=by nlinarith [F.2,(C u).2]
  have pos:0≤2*Real.pi:=by positivity
  have ll:-(N:ℤ)<n u:=by exact_mod_cast lt_of_mul_lt_mul_right l pos
  have hh:n u<(1:ℤ):=by exact_mod_cast lt_of_mul_lt_mul_right h pos
  omega
theorem window_act {N:ℕ}{p:Region}{η:ℝ}{v:Point N}(W:fullWindow p η v)(g:Weyl N):fullWindow p η (act g v):=fun i j=>W (g.1 i) (g.2 j)
theorem fullLog_act {N:ℕ}(p:Region)(k η:ℝ)(v:Point N)(g:Weyl N)(u:Cartan N):fullLog p k η (act g v) u=fullLog p k η v (wCoord g u):=by
  rw [log_form,log_form];cases u with
  | inl i=>
    change k*v (low (g.1 i))+(∑j,logChi p (dif (unshift η v) (g.1 i) (g.2 j)))=k*v (low (g.1 i))+(∑j,logChi p (dif (unshift η v) (g.1 i) j))
    rw [Equiv.sum_comp g.2 (fun j=>logChi p (dif (unshift η v) (g.1 i) j))]
  | inr j=>
    change k*v (high (g.2 j))+(∑i,logChi p (dif (unshift η v) (g.1 i) (g.2 j)))=k*v (high (g.2 j))+(∑i,logChi p (dif (unshift η v) i (g.2 j)))
    rw [Equiv.sum_comp g.1 (fun i=>logChi p (dif (unshift η v) i (g.2 j)))]
theorem canonicalize_actual {N:ℕ}{p:Region}{η:ℝ}{v:Point N}(W:fullWindow p η v)(C:physicalChart v)
    (E:∀u,fourRows 1 1 (fug (fullMass p η)) (hol v) u=1)(sep:separated (hol v)):
    ∃g:Weyl N,fullLabel 1 p η (act g v):=by
  obtain ⟨n,hn⟩:=(solve_iff_labels W).mp E
  have se:separated v:=⟨fun i j e=>sep.1 (congrArg Complex.exp e),fun i j e=>sep.2 (congrArg Complex.exp e)⟩
  obtain ⟨sl,sh⟩:=labels_inj_of_fix (n:=n) se (fun g h=>by
    apply fullInj p (by norm_num: (1:ℝ)≠0) η (window_act W g) W
    funext u;rw [fullLog_act,show (1:ℝ)=((1:ℕ):ℝ) by norm_num,hn,hn]
    exact congrArg (fun j:ℤ=>(j:ℂ)*period) (congrFun h u))
  obtain ⟨g,actn⟩:=canonical_label_sort sl sh (actual_band W C hn)
  refine ⟨g,?_⟩;intro u;rw [fullLog_act,hn]
  exact congrArg (fun j:ℤ=>(j:ℂ)*period) (congrFun actn u)
theorem canonical_one_chart {N:ℕ}{p:Region}{η:ℝ}(he:allowed p η){w:Point N}(S:State p (levelTime 1 (by decide)) η w):
    physicalChart (physicalPoint 1 η w):=by
  have ηL:=he.1;have ηU:=he.2
  have lowerBound:-(Real.pi/2)≤lower p:=by unfold lower;linarith [p.α0]
  have upperBound:upper p≤Real.pi/2:=by unfold upper;linarith [p.β0]
  have lev:levelShift 1=0:=by norm_num [levelShift]
  intro u;cases u with
  | inl i=>
    have A:=angles S i;unfold apart at A
    change 0<(w (low i)+levelShift 1-Strip.imShift (η/2)).im ∧ (w (low i)+levelShift 1-Strip.imShift (η/2)).im<2*Real.pi
    rw [lev,add_zero];simp [Strip.imShift,Complex.mul_im];constructor <;>linarith [A.1,A.2,Real.pi_pos]
  | inr i=>
    have A:=angles S i;unfold apart at A
    change 0<(w (high i)+levelShift 1- -Strip.imShift (η/2)).im ∧ (w (high i)+levelShift 1- -Strip.imShift (η/2)).im<2*Real.pi
    rw [highEq S i,lev,add_zero];simp [Strip.imShift,bar,period,Complex.mul_im];constructor <;>linarith [A.1,A.2,Real.pi_pos]
/-- Exactly one Weyl orbit of all separated multiplicative zeros in this physical logarithmic chart.
 No logarithmic label is assumed for the second (arbitrary) input root. -/
theorem unique_physical_orbit (N:ℕ)(p:Region){η:ℝ}(he:allowed p η):
    ∃V:Point N,fullActive 1 p η V ∧ physicalChart V ∧
      ∀v:Point N,fullWindow p η v→physicalChart v→
        (∀u,fourRows 1 1 (fug (fullMass p η)) (hol v) u=1)→separated (hol v)→∃g:Weyl N,act g v=V:=by
  obtain ⟨V,hV,_⟩:=fullPositiveCanonical N 1 (by decide) p he
  have t:0<(levelTime 1 (by decide):ℝ):=by norm_num [levelTime]
  obtain ⟨w,S,_⟩:=threeFlavorState N p t he
  have ws:=logPhysical (by decide:0<1) S
  have W:=physical_window 1 S
  have eq:V=physicalPoint 1 η w:=fullInj p (by norm_num: ((1:ℕ):ℝ)≠0) η hV.1 W (funext fun u=>(hV.2.1 u).trans (ws u).symm)
  refine ⟨V,hV,eq.symm ▸ canonical_one_chart he S,?_⟩
  intro v W C E sep;obtain ⟨g,L⟩:=canonicalize_actual W C E sep
  exact ⟨g,fullInj p (by norm_num: ((1:ℕ):ℝ)≠0) η (window_act W g) hV.1 (funext fun u=>(L u).trans (hV.2.1 u).symm)⟩
/-- Level-one classification in the physical moving chart for every strictly positive Δ:
the second root need not be paired, isolated, nonzero-weight, or labelled. -/
theorem positive_simplex_orbit (N:ℕ)(D:Fin 4→ℝ)(H:∀i,0<D i)(total:(∑i,D i)=2*Real.pi):
    let p:=physicalRegion D H total;let η:=physicalMean D
    ∃V:Point N,physicalChart V ∧ fullWindow p η V ∧
      (∀u,fourRows 1 1 (physicalY D) (hol V) u=1) ∧
      (∃r:ℝ,0<r ∧ fourHandle 1 1 (physicalY D) (hol V)=(r:ℂ)) ∧
      ∀v:Point N,fullWindow p η v→physicalChart v→(∀u,fourRows 1 1 (physicalY D) (hol v) u=1)→
        separated (hol v)→∃g:Weyl N,act g v=V:=by
  intro p η
  obtain ⟨he,P⟩:=physical_relabel D H total
  obtain ⟨V,A,C,U⟩:=unique_physical_orbit N p he
  obtain ⟨W,_,sol,_,_,_,_,r,rp,eq⟩:=A
  refine ⟨V,C,W,?_,⟨r,rp,?_⟩,?_⟩
  · intro u;rw [←permRows P];exact sol u
  · rw [←permHandle P];exact eq
  · intro v W C E sep;apply U v W C _ sep;intro u;rw [permRows P];exact E u
#print axioms unique_physical_orbit
#print axioms positive_simplex_orbit
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic

