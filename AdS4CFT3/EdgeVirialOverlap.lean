import AdS4CFT3.EdgeVirialMarginals
/-! # Simultaneous distinct collisions cost two inverse edge scales
An edge absent from the other always has a leaf coordinate, even when
the two edges share a particle. No independence of overlapping events is
presumed. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory MeasureTheory Real Set Filter
open scoped Topology
def cutoff (k a T:ℝ):=(k/T)*(2*length a)
lemma cut_nonneg {k T:ℝ} (hk:0<k) (hT:1≤T) (a:ℝ):0≤cutoff k a T:=by
  unfold cutoff;rw [←excluded_length];exact mul_nonneg (div_nonneg hk.le (by linarith)) (integral_nonneg (fun s=>(loss_bounds a s).1))
def edgeF {n:ℕ} (k a T:ℝ)(i j:Fin n)(x:Vec n):=L k a T (x i) (x j)
lemma edge_range {n:ℕ} (k a T:ℝ) (i j:Fin n) (x:Vec n):0≤edgeF k a T i j x ∧ edgeF k a T i j x≤1:=loss_bounds _ _
lemma edge_abs {n:ℕ} (k a T:ℝ) (i j:Fin n) (x:Vec n):|edgeF k a T i j x|≤1:=by rw [abs_of_nonneg (edge_range _ _ _ _ _ _).1];exact (edge_range _ _ _ _ _ _).2
lemma edge_cont {n:ℕ} (k a T:ℝ) (i j:Fin n):Continuous (edgeF k a T i j):=by unfold edgeF L loss core;fun_prop (disch:=intros;positivity)
lemma single_bound {n:ℕ} {k T:ℝ} (hk:0<k) (hT:1≤T) (a:ℝ) {i j:Fin (n+1)} (hij:i≠j):
    W T (edgeF k a T i j)≤cutoff k a T*U T^n:=by
  obtain ⟨i',rfl⟩:=Fin.exists_succAbove_eq hij
  rw [split j hT (edgeF k a T (j.succAbove i') j) (edge_cont ..) (edge_abs k a T _ _)];simp only [edgeF,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [←site_mass n T,←integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((sites_int n hT).const_mul _) ?_
  · exact .of_forall fun x=>mul_nonneg (sites_nonneg hT _) (integral_nonneg fun v=>mul_nonneg (soft_bounds hT _).1 (loss_bounds _ _).1)
  · exact .of_forall fun x=>by dsimp only;rw [mul_comm (cutoff ..)];exact mul_le_mul_of_nonneg_left (conditional_loss hk hT a (x i')) (sites_nonneg hT x)
lemma leaf_bound {n:ℕ} {k T:ℝ} (hk:0<k) (hT:1≤T) (a:ℝ) {i j p q:Fin (n+2)}
    (hij:i≠j) (hpq:p≠q) (hp:p≠j) (hq:q≠j):
    W T (fun x=>edgeF k a T i j x*edgeF k a T p q x)≤(cutoff k a T)^2*U T^n:=by
  obtain ⟨i',rfl⟩:=Fin.exists_succAbove_eq hij
  obtain ⟨p',rfl⟩:=Fin.exists_succAbove_eq hp
  obtain ⟨q',rfl⟩:=Fin.exists_succAbove_eq hq
  have hpq':p'≠q':=fun h=>hpq (congrArg _ h)
  have hc:= (edge_cont k a T (j.succAbove i') j).mul (edge_cont k a T (j.succAbove p') (j.succAbove q'))
  have hb(x:Vec (n+2)):|edgeF k a T (j.succAbove i') j x*edgeF k a T (j.succAbove p') (j.succAbove q') x|≤1:=by
    rw [abs_mul];exact mul_le_one₀ (edge_abs ..) (abs_nonneg _) (edge_abs ..)
  rw [split j hT (fun x => edgeF k a T (j.succAbove i') j x * edgeF k a T (j.succAbove p') (j.succAbove q') x) hc hb]
  simp only [edgeF,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  let c:=cutoff k a T
  have hcn:0≤c:=cut_nonneg hk hT a
  have hh(y:Vec (n+1)):0≤L k a T (y p') (y q'):= (loss_bounds _ _).1
  have h:(∫y:Vec (n+1),sites T y*(∫v:ℝ,soft T v*(L k a T (y i') v*L k a T (y p') (y q'))))≤c*W T (edgeF k a T p' q'):=by
    unfold W;rw [←integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((weighted_int hT (edgeF k a T p' q') (edge_cont ..) (edge_abs k a T p' q')).const_mul c) ?_
    · exact .of_forall fun y=>mul_nonneg (sites_nonneg hT _) (integral_nonneg fun v=>mul_nonneg (soft_bounds hT _).1 (mul_nonneg (loss_bounds _ _).1 (hh y)))
    · apply Eventually.of_forall;intro y
      dsimp only;simp_rw [←mul_assoc,integral_mul_const]
      change sites T y*((∫v:ℝ,soft T v*L k a T (y i') v)*L k a T (y p') (y q'))≤c*sites T y*L k a T (y p') (y q')
      rw [mul_comm c (sites T y),mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (conditional_loss hk hT a _) (hh y)) (sites_nonneg hT y)
  exact h.trans ((mul_le_mul_of_nonneg_left (single_bound hk hT a hpq') hcn).trans_eq (by dsimp [c];ring))
lemma double_bound {n:ℕ} {k T:ℝ} (hk:0<k) (hT:1≤T) (a:ℝ) {i j p q:Fin (n+2)}
    (hij:i<j) (hpq:p<q) (hd:(i,j)≠(p,q)):
    W T (fun x=>edgeF k a T i j x*edgeF k a T p q x)≤(cutoff k a T)^2*U T^n:=by
  by_cases h:p≠j ∧ q≠j
  · exact leaf_bound hk hT a hij.ne hpq.ne h.1 h.2
  · have H:p≠i ∧ q≠i:=by
      push_neg at h;constructor <;> intro he <;> subst_vars
      · have :q=j:=h hij.ne;exact hd (by simp [this])
      · have hp:p≠j:=by omega
        have :=h hp;omega
    have eq:edgeF k a T i j=edgeF k a T j i:=funext fun x=>Lsym _ _ _ _ _
    rw [eq];exact leaf_bound hk hT a hij.ne' hpq.ne H.1 H.2
end AdS4CFT3.MassGas.Edge.Virial
