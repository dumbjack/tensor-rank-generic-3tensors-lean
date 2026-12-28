module

public import Mathlib

@[expose] public section

namespace Arxiv.Arxiv0805_3777

/-- The space of complex tensors of a fixed format, topologised as the finite-dimensional complex
vector space that it is. -/
noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

/--
`IsGenericRank ds r` says that `r` is the generic rank of complex tensors of format `ds`: the
tensors of rank `r` contain a dense open set.

This is the form the sources establish: the tensors of rank other than the generic rank lie in a
proper algebraic subset [Fri12, Theorem 3.4]. It determines `r` uniquely, by
`IsGenericRank.unique`.
-/
def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

section Helpers

/-! ## Part 1: 3-Tensor Indexing & Polynomial Non-Dominance (Dimension-Count Lower Bound) -/

private def mkIdx3 {m₁ m₂ m₃ : ℕ} (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    HolorIndex [m₁, m₂, m₃] :=
  ⟨[i.val, j.val, k.val], by simp [i.isLt, j.isLt, k.isLt]⟩

private def idx3Equiv (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ × Fin m₂ × Fin m₃) ≃ HolorIndex [m₁, m₂, m₃] where
  toFun p := mkIdx3 p.1 p.2.1 p.2.2
  invFun idx :=
    match idx with
    | ⟨[i, j, k], hlt⟩ =>
      have h1 : i < m₁ := (List.forall₂_cons.mp hlt).1
      have h2 : j < m₂ := (List.forall₂_cons.mp (List.forall₂_cons.mp hlt).2).1
      have h3 : k < m₃ :=
        (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp hlt).2).2).1
      (⟨i, h1⟩, ⟨j, h2⟩, ⟨k, h3⟩)
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    rfl
  right_inv := by
    rintro ⟨l, hl⟩
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | _⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · rfl
    · simp at hl

private def holor3Homeomorph (m₁ m₂ m₃ : ℕ) :
    (Fin m₁ × Fin m₂ × Fin m₃ → ℂ) ≃ₜ Holor ℂ [m₁, m₂, m₃] where
  toFun y idx := y ((idx3Equiv m₁ m₂ m₃).symm idx)
  invFun T p := T (idx3Equiv m₁ m₂ m₃ p)
  left_inv y := funext fun p => by simp
  right_inv T := funext fun idx => by simp
  continuous_toFun := continuous_pi fun idx => continuous_apply ((idx3Equiv m₁ m₂ m₃).symm idx)
  continuous_invFun := continuous_pi fun p => continuous_apply (idx3Equiv m₁ m₂ m₃ p)

private abbrev TensorIdx (m₁ m₂ m₃ : ℕ) : Type :=
  Fin m₁ × Fin m₂ × Fin m₃

private lemma eval₂_optionEquivLeft {σ : Type*}
    (z : ℂ) (w : σ → ℂ) (q : MvPolynomial (Option σ) ℂ) :
    Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom z (MvPolynomial.optionEquivLeft ℂ σ q) =
      MvPolynomial.aeval (Option.elim' z w) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.optionEquivLeft_C]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, Polynomial.eval₂_add, map_add, h₁, h₂]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp, MvPolynomial.aeval_X]
    cases o with
    | none => simp [MvPolynomial.optionEquivLeft_X_none]
    | some s => simp [MvPolynomial.optionEquivLeft_X_some]

/-- A multivariate polynomial over `ℂ` vanishing on a nonempty open set is identically zero. -/
private lemma mvPolynomial_eq_zero_of_eq_zero_on_open
    {τ : Type} [Fintype τ] [DecidableEq τ]
    (q : MvPolynomial τ ℂ) {V : Set (τ → ℂ)} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hq : ∀ y ∈ V, MvPolynomial.aeval y q = 0) : q = 0 := by
  induction hn : Fintype.card τ generalizing τ with
  | zero =>
    have : IsEmpty τ := Fintype.card_eq_zero_iff.mp hn
    obtain ⟨y, hyV⟩ := hVne
    have h0 := hq y hyV
    rw [MvPolynomial.eq_C_of_isEmpty q] at h0 ⊢
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
    rw [h0, map_zero]
  | succ n ih =>
    obtain ⟨y₀, hy₀⟩ := hVne
    have hnonempty : Nonempty τ := Fintype.card_pos_iff.mp (by omega)
    let t₀ : τ := Classical.arbitrary τ
    let e : Option {t : τ // t ≠ t₀} ≃ τ := Equiv.optionSubtypeNe t₀
    let q' : MvPolynomial (Option {t : τ // t ≠ t₀}) ℂ := MvPolynomial.rename e.symm q
    suffices hq' : q' = 0 by
      have h1 : MvPolynomial.rename e q' = 0 := by rw [hq', map_zero]
      have h2 : MvPolynomial.rename e q' = q := by
        have hcomp : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
        simp only [q', MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id]
        rfl
      exact h2 ▸ h1
    let p : Polynomial (MvPolynomial {t : τ // t ≠ t₀} ℂ) :=
      MvPolynomial.optionEquivLeft ℂ {t : τ // t ≠ t₀} q'
    suffices hp : p = 0 by
      exact (MvPolynomial.optionEquivLeft ℂ {t : τ // t ≠ t₀}).injective (by simpa [p] using hp)
    let φ : ℂ × ({t : τ // t ≠ t₀} → ℂ) → (τ → ℂ) :=
      fun ⟨z, w⟩ t => if h : t = t₀ then z else w ⟨t, h⟩
    have hφ_cont : Continuous φ := by
      apply continuous_pi
      intro t
      by_cases h : t = t₀
      · simp [φ, h]; exact continuous_fst
      · simp [φ, h]; exact (continuous_apply (⟨t, h⟩ : {t : τ // t ≠ t₀})).comp continuous_snd
    have hφ_y₀ : φ (y₀ t₀, fun t => y₀ t.1) = y₀ := by
      ext t; by_cases h : t = t₀ <;> simp [φ, h]
    have hmem : (y₀ t₀, fun t : {t : τ // t ≠ t₀} => y₀ t.1) ∈ φ ⁻¹' V := by
      simpa [hφ_y₀] using hy₀
    have hopen' : IsOpen (φ ⁻¹' V) := hVopen.preimage hφ_cont
    rw [isOpen_prod_iff] at hopen'
    obtain ⟨U₁, U₂, hU₁, hU₂, hz₀, hw₀, hprod⟩ := hopen' _ _ hmem
    have hcard : Fintype.card {t : τ // t ≠ t₀} = n := by
      have h := Fintype.card_congr e
      rw [Fintype.card_option, hn] at h
      omega
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    simp only [Polynomial.coeff_zero]
    refine ih (p.coeff k) hU₂ ⟨fun t => y₀ t.1, hw₀⟩ (fun w hw => ?_) hcard
    let r : Polynomial ℂ := p.map (MvPolynomial.aeval w).toRingHom
    have hr_zero_on_U₁ : ∀ z ∈ U₁, r.eval z = 0 := by
      intro z hz
      have hmemV : φ (z, w) ∈ V := hprod (Set.mk_mem_prod hz hw)
      have hqv : MvPolynomial.aeval (φ (z, w)) q = 0 := hq _ hmemV
      have hev : r.eval z = MvPolynomial.aeval (φ (z, w)) q := by
        simp only [r, p, Polynomial.eval_map]
        rw [eval₂_optionEquivLeft z w q', MvPolynomial.aeval_rename]
        congr 1
        ext t
        rcases eq_or_ne t t₀ with rfl | hne
        · have hnone : e.symm t₀ = none := e.symm_apply_eq.mpr rfl
          simp [φ, hnone]
        · have hsome : e.symm t = some ⟨t, hne⟩ := e.symm_apply_eq.mpr rfl
          simp [φ, hne, hsome]
      rw [hev, hqv]
    have hU₁_inf : U₁.Infinite := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₁ (y₀ t₀) hz₀
      have hinf : (Metric.ball (y₀ t₀) ε).Infinite := by
        have hsub : (fun m : ℕ => y₀ t₀ + ((ε / (m + 2 : ℝ)) : ℂ)) '' Set.univ ⊆
            Metric.ball (y₀ t₀) ε := by
          rintro _ ⟨m, -, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          have hcast : ((ε / (m + 2 : ℝ)) : ℂ) = Complex.ofReal (ε / ((m : ℝ) + 2)) := by
            push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact div_lt_self hε (by linarith)
        refine Set.Infinite.mono hsub (Set.infinite_univ.image ?_)
        intro a _ b _ hab
        have h1 : ((ε / (a + 2 : ℝ)) : ℂ) = ((ε / (b + 2 : ℝ)) : ℂ) := add_left_cancel hab
        have h2 : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) :=
          Complex.ofReal_injective (by simpa using h1)
        have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          have := (div_eq_div_iff (by positivity) (by positivity)).mp h2
          nlinarith
        exact_mod_cast (by linarith : (a : ℝ) = b)
      exact hinf.mono hball
    have hr0 : r = 0 := by
      by_contra hne
      have hsub : U₁ ⊆ (r.roots.toFinset : Set ℂ) := fun z hz => by
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hr_zero_on_U₁ z hz]
      exact hU₁_inf ((r.roots.toFinset.finite_toSet).subset hsub)
    have hcoeff : r.coeff k = 0 := by rw [hr0, Polynomial.coeff_zero]
    simpa [r, Polynomial.coeff_map] using hcoeff

private lemma continuous_mvPolynomial_aeval {τ : Type} [Fintype τ] (g : MvPolynomial τ ℂ) :
    Continuous (fun y : τ → ℂ => MvPolynomial.aeval y g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p t hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply t)

/-- The nonvanishing locus of a nonzero multivariate polynomial over `ℂ` is open and dense. -/
private lemma dense_open_nonvanishing_mvPolynomial
    {τ : Type} [Fintype τ] [DecidableEq τ]
    {g : MvPolynomial τ ℂ} (hg : g ≠ 0) :
    IsOpen {y : τ → ℂ | MvPolynomial.aeval y g ≠ 0} ∧
    Dense {y : τ → ℂ | MvPolynomial.aeval y g ≠ 0} := by
  refine ⟨isOpen_ne.preimage (continuous_mvPolynomial_aeval g), ?_⟩
  rw [dense_iff_inter_open]
  intro V hVopen hVne
  by_contra hdisj
  have hzero : ∀ y ∈ V, MvPolynomial.aeval y g = 0 := by
    intro y hy
    by_contra hne
    exact hdisj ⟨y, hy, hne⟩
  exact hg (mvPolynomial_eq_zero_of_eq_zero_on_open g hVopen hVne hzero)

/-- Algebraic dimension-count non-dominance: for any polynomial map `P : τ → MvPolynomial σ ℂ`
with `Fintype.card σ < Fintype.card τ`, there exists a nonzero polynomial `g : MvPolynomial τ ℂ`
vanishing identically on the image of `P`. -/
private lemma exists_nonzero_poly_vanishing_on_range_of_card_lt
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (hcard : Fintype.card σ < Fintype.card τ)
    (P : τ → MvPolynomial σ ℂ) :
    ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧
      ∀ x : σ → ℂ, MvPolynomial.aeval (fun j => MvPolynomial.aeval x (P j)) g = 0 := by
  set N := Fintype.card σ
  set M := Fintype.card τ
  set d := (Finset.univ.sup fun j : τ => (P j).totalDegree) + 1
  have hd_pos : 1 ≤ d := by omega
  have hP_deg : ∀ j : τ, (P j).totalDegree ≤ d := fun j =>
    le_trans (Finset.le_sup (f := fun j : τ => (P j).totalDegree) (Finset.mem_univ j)) (by omega)
  set D := (M * d + 1) ^ N + 1
  have hD_pos : 1 ≤ D := by omega
  set B := M * D * d + 1
  have hdim_lt : B ^ N < D ^ M := by
    have hB_le : B ≤ (M * d + 1) * D := by
      dsimp only [B]
      nlinarith
    have hstep1 : B ^ N ≤ ((M * d + 1) * D) ^ N := Nat.pow_le_pow_left hB_le N
    have hstep2 : ((M * d + 1) * D) ^ N = (M * d + 1) ^ N * D ^ N := mul_pow _ _ _
    have hstep3 : (M * d + 1) ^ N * D ^ N < D * D ^ N := by
      have hDN_pos : 0 < D ^ N := Nat.pow_pos (by omega)
      exact Nat.mul_lt_mul_of_pos_right (by omega) hDN_pos
    have hstep4 : D * D ^ N = D ^ (N + 1) := by rw [pow_succ']
    have hstep5 : D ^ (N + 1) ≤ D ^ M := Nat.pow_le_pow_right (by omega) hcard
    omega
  -- Construct the linear map from box-degree `< D` polynomials in `τ` to box-degree `< B`
  -- coefficients in `σ`
  let mon : (τ → Fin D) → MvPolynomial τ ℂ := fun e =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (e j).val) 1
  let L : ((τ → Fin D) → ℂ) →ₗ[ℂ] ((σ → Fin B) → ℂ) :=
    { toFun := fun c k =>
        (MvPolynomial.aeval P (∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e)).coeff
          (Finsupp.equivFunOnFinite.symm fun i => (k i).val)
      map_add' := fun c₁ c₂ => by
        ext k
        have hsum : ∑ e : τ → Fin D, MvPolynomial.C (c₁ e + c₂ e) * mon e =
            (∑ e : τ → Fin D, MvPolynomial.C (c₁ e) * mon e) +
            (∑ e : τ → Fin D, MvPolynomial.C (c₂ e) * mon e) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by rw [map_add, add_mul]
        simp only [Pi.add_apply]
        rw [hsum, map_add]
        rfl
      map_smul' := fun a c => by
        ext k
        have hsum : ∑ e : τ → Fin D, MvPolynomial.C (a * c e) * mon e =
            MvPolynomial.C a * ∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by rw [map_mul, mul_assoc]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hsum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul] }
  have hfinrank : Module.finrank ℂ ((σ → Fin B) → ℂ) < Module.finrank ℂ ((τ → Fin D) → ℂ) := by
    simp only [Module.finrank_pi, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    exact hdim_lt
  have hnot_inj : ¬ Function.Injective L := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfinrank
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c, hcL, hcne⟩ := hnot_inj
  let g : MvPolynomial τ ℂ := ∑ e : τ → Fin D, MvPolynomial.C (c e) * mon e
  refine ⟨g, ?_, ?_⟩
  · -- Show `g ≠ 0`
    intro hg0
    apply hcne
    ext e₀
    have hcoeff : g.coeff (Finsupp.equivFunOnFinite.symm fun j => (e₀ j).val) = c e₀ := by
      simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, mon,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ he
        have hne_fs : (Finsupp.equivFunOnFinite.symm fun j => (e j).val) ≠
            (Finsupp.equivFunOnFinite.symm fun j => (e₀ j).val) := by
          intro heq
          apply he
          ext j
          exact congrFun (Finsupp.equivFunOnFinite.symm.injective heq) j
        simp [hne_fs]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    rw [← hcoeff, hg0]
    rfl
  · -- Show `MvPolynomial.aeval P g = 0`, hence `g` vanishes on `range P`
    have hfg : MvPolynomial.aeval P g = 0 := by
      have hdeg_g : (MvPolynomial.aeval P g).totalDegree ≤ M * D * d := by
        have hmon_deg : ∀ e : τ → Fin D,
            (MvPolynomial.aeval P (MvPolynomial.C (c e) * mon e)).totalDegree ≤ M * D * d := by
          intro e
          have heval : MvPolynomial.aeval P (mon e) = ∏ j : τ, P j ^ (e j).val := by
            simp only [mon, MvPolynomial.aeval_monomial, map_one, one_mul]
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            refine Finset.prod_congr rfl fun j _ => rfl
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, heval]
          calc (MvPolynomial.C (c e) * ∏ j : τ, P j ^ (e j).val).totalDegree
              ≤ (MvPolynomial.C (c e)).totalDegree + (∏ j : τ, P j ^ (e j).val).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ = (∏ j : τ, P j ^ (e j).val).totalDegree := by simp
            _ ≤ ∑ j : τ, (P j ^ (e j).val).totalDegree := by
                have hprod_deg : ∀ (S : Finset τ),
                    (∏ j ∈ S, P j ^ (e j).val).totalDegree ≤
                      ∑ j ∈ S, (P j ^ (e j).val).totalDegree := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simp
                  | insert j S hj ih =>
                    rw [Finset.prod_insert hj, Finset.sum_insert hj]
                    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
                exact hprod_deg Finset.univ
            _ ≤ ∑ j : τ, (e j).val * (P j).totalDegree :=
                Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
            _ ≤ ∑ _j : τ, D * d :=
                Finset.sum_le_sum fun j _ =>
                  Nat.mul_le_mul (le_of_lt (e j).isLt) (hP_deg j)
            _ = M * (D * d) := by
                simp [M]
            _ = M * D * d := by ring
        have hsum_deg : ∀ (S : Finset (τ → Fin D)),
            (∑ e ∈ S, MvPolynomial.aeval P (MvPolynomial.C (c e) * mon e)).totalDegree ≤ M * D * d := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert e S he ih =>
            rw [Finset.sum_insert he]
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hmon_deg e) ih)
        rw [map_sum]
        exact hsum_deg Finset.univ
      apply MvPolynomial.ext
      intro s
      change (MvPolynomial.aeval P g).coeff s = 0
      by_cases hs : ∀ i : σ, s i < B
      · let k : σ → Fin B := fun i => ⟨s i, hs i⟩
        have hks : (Finsupp.equivFunOnFinite.symm fun i => (k i).val) = s := by
          ext i; rfl
        have hLk : L c k = 0 := congrFun hcL k
        simpa [L, g, hks] using hLk
      · push Not at hs
        obtain ⟨i₀, hi₀⟩ := hs
        by_contra hne0
        have hmem : s ∈ (MvPolynomial.aeval P g).support :=
          MvPolynomial.mem_support_iff.mpr hne0
        have hle_deg : s.sum (fun _ n => n) ≤ (MvPolynomial.aeval P g).totalDegree :=
          MvPolynomial.le_totalDegree hmem
        have hi₀_le : s i₀ ≤ s.sum (fun _ n => n) :=
          Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
        omega
    intro x
    have hcomp : MvPolynomial.aeval (fun j => MvPolynomial.aeval x (P j)) g =
        MvPolynomial.aeval x (MvPolynomial.aeval P g) := by
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      simp
    rw [hcomp, hfg, map_zero]

/-! ## Part 2: Chart Covering of Rank-`≤ r` Tensors & Dense Open Lower Bound -/

private lemma cprankMax1_eq_outer {m₁ m₂ m₃ : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax1 T) :
    ∃ (a : Fin m₁ → ℂ) (b : Fin m₂ → ℂ) (c : Fin m₃ → ℂ),
      ∀ i j k, T (mkIdx3 i j k) = a i * b j * c k := by
  cases h with
  | cons a₁ b₁ hb₁ =>
    cases hb₁ with
    | cons a₂ b₂ hb₂ =>
      cases hb₂ with
      | cons a₃ b₃ hb₃ =>
        cases hb₃ with
        | nil =>
          refine ⟨fun i => a₁ ⟨[i.val], by simp [i.isLt]⟩,
            fun j => a₂ ⟨[j.val], by simp [j.isLt]⟩,
            fun k => a₃ ⟨[k.val], by simp [k.isLt]⟩ * b₃ ⟨[], by simp⟩,
            fun i j k => ?_⟩
          simp [mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
          ring

private lemma cprankMax_mono {m₁ m₂ m₃ n m : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (hnm : n ≤ m) (h : Holor.CPRankMax n T) : Holor.CPRankMax m T := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    rwa [hn] at h
  | succ m ih =>
    by_cases hle : n ≤ m
    · have h0 : Holor.CPRankMax1 (0 : Holor ℂ [m₁, m₂, m₃]) := by
        have hz : (0 : Holor ℂ [m₁, m₂, m₃]) =
            Holor.mul (fun _ : HolorIndex [m₁] => (0 : ℂ))
              (Holor.mul (fun _ : HolorIndex [m₂] => (0 : ℂ))
                (Holor.mul (fun _ : HolorIndex [m₃] => (0 : ℂ))
                  (fun _ : HolorIndex [] => (0 : ℂ)))) := by
          funext idx; simp [Holor.mul]; rfl
        rw [hz]
        exact Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
          (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
      have hadd : (0 : Holor ℂ [m₁, m₂, m₃]) + T = T := zero_add T
      rw [← hadd]
      exact Holor.CPRankMax.succ m 0 T h0 (ih hle)
    · have heq : n = m + 1 := by omega
      rwa [heq] at h

private lemma cprankMax_eq_sum_outer {m₁ m₂ m₃ r : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax r T) :
    ∃ (a : Fin r → Fin m₁ → ℂ) (b : Fin r → Fin m₂ → ℂ) (c : Fin r → Fin m₃ → ℂ),
      ∀ i j k, T (mkIdx3 i j k) = ∑ t : Fin r, a t i * b t j * c t k := by
  induction r generalizing T with
  | zero =>
    cases h with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i j k => by rfl⟩
  | succ r ih =>
    cases h with
    | succ =>
      rename_i x y hx hy
      obtain ⟨ax, bx, cx, hxe⟩ := cprankMax1_eq_outer hx
      obtain ⟨ay, by_, cy, hye⟩ := ih hy
      refine ⟨Fin.cons ax ay, Fin.cons bx by_, Fin.cons cx cy, fun i j k => ?_⟩
      change x (mkIdx3 i j k) + y (mkIdx3 i j k) = _
      rw [hxe, hye, Fin.sum_univ_succ]
      rfl

private abbrev ChartParam (m₁ m₂ m₃ r : ℕ) (ch : Fin r → Fin m₁ × Fin m₂) : Type :=
  (Σ t : Fin r, {i : Fin m₁ // i ≠ (ch t).1}) ⊕
  (Σ t : Fin r, {j : Fin m₂ // j ≠ (ch t).2}) ⊕
  (Fin r × Fin m₃)

private noncomputable def chartPoly {m₁ m₂ m₃ r : ℕ} (ch : Fin r → Fin m₁ × Fin m₂) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ChartParam m₁ m₂ m₃ r ch) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin r,
      (if hi : i = (ch t).1 then (1 : MvPolynomial _ ℂ)
        else MvPolynomial.X (Sum.inl ⟨t, ⟨i, hi⟩⟩)) *
      (if hj : j = (ch t).2 then (1 : MvPolynomial _ ℂ)
        else MvPolynomial.X (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private lemma chartParam_card {m₁ m₂ m₃ r : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ch : Fin r → Fin m₁ × Fin m₂) :
    Fintype.card (ChartParam m₁ m₂ m₃ r ch) = r * (m₁ - 1 + (m₂ - 1) + m₃) := by
  have h1 : ∀ t : Fin r, Fintype.card {i : Fin m₁ // i ≠ (ch t).1} = m₁ - 1 := fun t => by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe (ch t).1)
    rw [Fintype.card_option, Fintype.card_fin] at h
    omega
  have h2 : ∀ t : Fin r, Fintype.card {j : Fin m₂ // j ≠ (ch t).2} = m₂ - 1 := fun t => by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe (ch t).2)
    rw [Fintype.card_option, Fintype.card_fin] at h
    omega
  simp only [ChartParam, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, h1, h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private lemma dense_open_cprank_gt_of_dim_lt {m₁ m₂ m₃ r : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdim : r * (m₁ - 1 + (m₂ - 1) + m₃) < m₁ * m₂ * m₃) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, r + 1 ≤ T.cprank := by
  classical
  have hchart_poly : ∀ ch : Fin r → Fin m₁ × Fin m₂,
      ∃ g : MvPolynomial (TensorIdx m₁ m₂ m₃) ℂ, g ≠ 0 ∧
        ∀ x : ChartParam m₁ m₂ m₃ r ch → ℂ,
          MvPolynomial.aeval (fun idx => MvPolynomial.aeval x (chartPoly ch idx)) g = 0 := by
    intro ch
    apply exists_nonzero_poly_vanishing_on_range_of_card_lt
    rw [chartParam_card hm₁ hm₂ ch]
    simpa [TensorIdx, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hdim
  choose g hg_ne hg_van using hchart_poly
  let g_all : MvPolynomial (TensorIdx m₁ m₂ m₃) ℂ := ∏ ch : Fin r → Fin m₁ × Fin m₂, g ch
  have hg_all_ne : g_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ch _ => hg_ne ch
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg_all_ne
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g_all ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  by_contra hlt
  push Not at hlt
  have hle : (e y).cprank ≤ r := by omega
  have hspec : Holor.CPRankMax (e y).cprank (e y) :=
    Nat.find_spec (p := fun n => Holor.CPRankMax n (e y))
      ⟨[m₁, m₂, m₃].prod, Holor.cprankMax_upper_bound (e y)⟩
  have hmax : Holor.CPRankMax r (e y) := cprankMax_mono hle hspec
  obtain ⟨a, b, c, habc⟩ := cprankMax_eq_sum_outer hmax
  -- Choose normalized chart `ch` and parameter `x` realizing `y`
  let ch : Fin r → Fin m₁ × Fin m₂ := fun t =>
    if h : (∃ i : Fin m₁, a t i ≠ 0) ∧ (∃ j : Fin m₂, b t j ≠ 0) then
      (Classical.choose h.1, Classical.choose h.2)
    else
      (⟨0, hm₁⟩, ⟨0, hm₂⟩)
  let x : ChartParam m₁ m₂ m₃ r ch → ℂ := fun
    | Sum.inl ⟨t, ⟨i, _⟩⟩ =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        (a t (Classical.choose h.1))⁻¹ * a t i
      else 0
    | Sum.inr (Sum.inl ⟨t, ⟨j, _⟩⟩) =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        (b t (Classical.choose h.2))⁻¹ * b t j
      else 0
    | Sum.inr (Sum.inr (t, k)) =>
      if h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0) then
        a t (Classical.choose h.1) * b t (Classical.choose h.2) * c t k
      else 0
  have hy_eq : y = fun idx => MvPolynomial.aeval x (chartPoly ch idx) := by
    ext ⟨i, j, k⟩
    have h1 : y (i, j, k) = (e y) (mkIdx3 i j k) :=
      (congrArg y ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))).symm
    rw [h1, habc i j k]
    simp only [chartPoly, map_sum, map_mul, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (∃ i' : Fin m₁, a t i' ≠ 0) ∧ (∃ j' : Fin m₂, b t j' ≠ 0)
    · have ha0 : a t (Classical.choose h.1) ≠ 0 := Classical.choose_spec h.1
      have hb0 : b t (Classical.choose h.2) ≠ 0 := Classical.choose_spec h.2
      have hch1 : (ch t).1 = Classical.choose h.1 := by simp [ch, h]
      have hch2 : (ch t).2 = Classical.choose h.2 := by simp [ch, h]
      have hx_c : x (Sum.inr (Sum.inr (t, k))) =
          a t (Classical.choose h.1) * b t (Classical.choose h.2) * c t k := dite_eq_left h
      by_cases hi : i = (ch t).1 <;> by_cases hj : j = (ch t).2
      · simp only [hi, hj, ↓reduceDIte, map_one, one_mul, hx_c]
        rw [hch1, hch2]
      · have hx_b : x (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩)) =
            (b t (Classical.choose h.2))⁻¹ * b t j := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, map_one, one_mul, MvPolynomial.aeval_X, hx_b, hx_c]
        rw [hch1]
        field_simp [hb0]
      · have hx_a : x (Sum.inl ⟨t, ⟨i, hi⟩⟩) =
            (a t (Classical.choose h.1))⁻¹ * a t i := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, map_one, mul_one, MvPolynomial.aeval_X, hx_a, hx_c]
        rw [hch2]
        field_simp [ha0]
      · have hx_a : x (Sum.inl ⟨t, ⟨i, hi⟩⟩) =
            (a t (Classical.choose h.1))⁻¹ * a t i := dite_eq_left h
        have hx_b : x (Sum.inr (Sum.inl ⟨t, ⟨j, hj⟩⟩)) =
            (b t (Classical.choose h.2))⁻¹ * b t j := dite_eq_left h
        simp only [hi, hj, ↓reduceDIte, MvPolynomial.aeval_X, hx_a, hx_b, hx_c]
        field_simp [ha0, hb0]
    · have hab0 : a t i * b t j * c t k = 0 := by
        by_contra hne
        exact h ⟨⟨i, fun ha => hne (by simp [ha])⟩, ⟨j, fun hb => hne (by simp [hb])⟩⟩
      have hx_c : x (Sum.inr (Sum.inr (t, k))) = 0 := dite_eq_right h
      rw [hab0, hx_c, mul_zero]
  have hvan_all : MvPolynomial.aeval y g_all = 0 := by
    simp only [g_all, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ch) (by rw [hy_eq]; exact hg_van ch x)
  exact hyU hvan_all

/-! ## Part 3: Dominant Polynomial Map Engine (Chevalley + Nullstellensatz + IFT) -/

/-- Submersion lemma: if a `C¹` map `Φ : (σ → ℂ) → (τ → ℂ)` has surjective Fréchet derivative at
some point `x₀`, then `Set.range Φ` contains a nonempty open set. -/
private lemma exists_nonempty_open_subset_range_of_surjective_fderiv
    {σ τ : Type} [Fintype σ] [Fintype τ]
    {Φ : (σ → ℂ) → (τ → ℂ)} (hΦ : ContDiff ℂ 1 Φ) {x₀ : σ → ℂ}
    (hsurj : Function.Surjective (fderiv ℂ Φ x₀)) :
    ∃ V : Set (τ → ℂ), IsOpen V ∧ V.Nonempty ∧ V ⊆ Set.range Φ := by
  obtain ⟨L_lin, hL_lin⟩ :=
    LinearMap.exists_rightInverse_of_surjective (fderiv ℂ Φ x₀).toLinearMap
      (LinearMap.range_eq_top.mpr hsurj)
  let L : (τ → ℂ) →L[ℂ] (σ → ℂ) := L_lin.toContinuousLinearMap
  let Ψ : (τ → ℂ) → (τ → ℂ) := fun y => Φ (x₀ + L y)
  have hΨ_deriv : HasStrictFDerivAt Ψ (ContinuousLinearEquiv.refl ℂ (τ → ℂ) : (τ → ℂ) →L[ℂ] (τ → ℂ)) 0 := by
    have h1 : HasStrictFDerivAt Φ (fderiv ℂ Φ x₀) x₀ :=
      hΦ.hasStrictFDerivAt (by norm_num)
    have h2 : HasStrictFDerivAt (fun y : τ → ℂ => x₀ + L y) L 0 := by
      simpa using (hasStrictFDerivAt_const x₀ (0 : τ → ℂ)).add L.hasStrictFDerivAt
    have h0 : x₀ + L 0 = x₀ := by simp
    have h1' : HasStrictFDerivAt Φ (fderiv ℂ Φ x₀) (x₀ + L 0) := by rwa [h0]
    have h3 : HasStrictFDerivAt Ψ ((fderiv ℂ Φ x₀).comp L) 0 := h1'.comp 0 h2
    have hcomp : (fderiv ℂ Φ x₀).comp L = (ContinuousLinearEquiv.refl ℂ (τ → ℂ) : (τ → ℂ) →L[ℂ] (τ → ℂ)) := by
      ext y j
      have hy := LinearMap.congr_fun hL_lin y
      exact congrFun hy j
    rwa [hcomp] at h3
  let e := hΨ_deriv.toOpenPartialHomeomorph Ψ
  have h0_src : (0 : τ → ℂ) ∈ e.source := hΨ_deriv.mem_toOpenPartialHomeomorph_source
  refine ⟨e.target, e.open_target, ⟨e 0, e.map_source h0_src⟩, ?_⟩
  intro y hy
  exact ⟨x₀ + L (e.symm y), by simpa [Ψ, e] using e.right_inv hy⟩

/-- In the prime spectrum of an integral domain `R`, any constructible set containing the generic
point `⊥` contains a nonempty basic open `D(g)` (`g ≠ 0`). -/
private lemma exists_basicOpen_subset_of_isConstructible_of_bot_mem
    {R : Type*} [CommRing R] [IsDomain R]
    {s : Set (PrimeSpectrum R)} (hs : Topology.IsConstructible s) :
    ((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ s →
      ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ s) ∧
    ((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∉ s →
      ∃ g : R, g ≠ 0 ∧ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ sᶜ) := by
  let botR : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hUopen _ =>
    constructor
    · intro hbot
      obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgmem, hgsub⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hbot hUopen
      have hg0 : g ≠ 0 := by
        intro h0
        simp [h0] at hgmem
      exact ⟨g, hg0, hgsub⟩
    · intro hnbot
      refine ⟨1, one_ne_zero, fun q _ hqU => ?_⟩
      obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgmem, hgsub⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hqU hUopen
      have hg0 : g ≠ 0 := by
        intro h0
        simp [h0] at hgmem
      exact hnbot (hgsub (by simpa [botR, PrimeSpectrum.mem_basicOpen] using hg0))
  | union s _ t _ hs ht =>
    constructor
    · rintro (h | h)
      · obtain ⟨g, hg0, hsub⟩ := hs.1 h
        exact ⟨g, hg0, hsub.trans Set.subset_union_left⟩
      · obtain ⟨g, hg0, hsub⟩ := ht.1 h
        exact ⟨g, hg0, hsub.trans Set.subset_union_right⟩
    · intro h
      have h1 : botR ∉ s := fun hs' => h (Or.inl hs')
      have h2 : botR ∉ t := fun ht' => h (Or.inr ht')
      obtain ⟨g₁, hg₁, hsub₁⟩ := hs.2 h1
      obtain ⟨g₂, hg₂, hsub₂⟩ := ht.2 h2
      refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun q hq => ?_⟩
      rw [PrimeSpectrum.basicOpen_mul] at hq
      rintro (hqs | hqt)
      · exact hsub₁ hq.1 hqs
      · exact hsub₂ hq.2 hqt
  | compl s _ hs =>
    exact ⟨fun h => hs.2 h, fun h => by rw [compl_compl]; exact hs.1 (not_not.mp h)⟩

/-- Chevalley + Nullstellensatz: if the range of a polynomial map `Φ : (σ → ℂ) → (τ → ℂ)`
contains a nonempty open set, then it contains the nonvanishing locus of a nonzero polynomial. -/
private lemma exists_nonzero_poly_subset_range
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (P : τ → MvPolynomial σ ℂ)
    {V : Set (τ → ℂ)} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hVsub : V ⊆ Set.range (fun x : σ → ℂ => fun j : τ => MvPolynomial.aeval x (P j))) :
    ∃ g : MvPolynomial τ ℂ, g ≠ 0 ∧
      ∀ y : τ → ℂ, MvPolynomial.aeval y g ≠ 0 →
        y ∈ Set.range (fun x : σ → ℂ => fun j : τ => MvPolynomial.aeval x (P j)) := by
  let Φ : (σ → ℂ) → (τ → ℂ) := fun x j => MvPolynomial.aeval x (P j)
  let f : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := MvPolynomial.aeval P
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    apply mvPolynomial_eq_zero_of_eq_zero_on_open q hVopen hVne
    intro y hy
    obtain ⟨x, rfl⟩ := hVsub hy
    have hcomp : MvPolynomial.aeval (Φ x) q = MvPolynomial.aeval x (f q) := by
      simp only [f, Φ]
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      simp
    rw [hcomp, hq, map_zero]
  have hf_fp : f.toRingHom.FinitePresentation := by
    let : Algebra (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) := f.toRingHom.toAlgebra
    change (algebraMap (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)).FinitePresentation
    rw [RingHom.finitePresentation_algebraMap]
    have hft : Algebra.FiniteType (MvPolynomial τ ℂ) (MvPolynomial σ ℂ) :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial τ ℂ) (MvPolynomial σ ℂ)
    exact Algebra.FinitePresentation.of_finiteType.mp hft
  have hcons : Topology.IsConstructible (Set.range (PrimeSpectrum.comap f.toRingHom)) :=
    PrimeSpectrum.isConstructible_range_comap hf_fp
  let botτ : PrimeSpectrum (MvPolynomial τ ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  let botσ : PrimeSpectrum (MvPolynomial σ ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_mem : botτ ∈ Set.range (PrimeSpectrum.comap f.toRingHom) := by
    refine ⟨botσ, ?_⟩
    ext q
    simp only [botτ, botσ, PrimeSpectrum.comap, Ideal.mem_comap, Ideal.mem_bot,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨fun h => hf_inj (h.trans (map_zero f).symm), fun h => h ▸ map_zero f⟩
  obtain ⟨g, hg0, hg_sub⟩ :=
    (exists_basicOpen_subset_of_isConstructible_of_bot_mem hcons).1 hbot_mem
  refine ⟨g, hg0, fun y hy => ?_⟩
  let ev : MvPolynomial τ ℂ →+* ℂ := (MvPolynomial.aeval y).toRingHom
  have hev_surj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  have hm_max : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev_surj
  let my : PrimeSpectrum (MvPolynomial τ ℂ) := ⟨RingHom.ker ev, hm_max.isPrime⟩
  have hmy_mem : my ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (MvPolynomial τ ℂ))) := by
    simpa [my, ev, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker] using hy
  obtain ⟨q, hq⟩ := hg_sub hmy_mem
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.map f.toRingHom (RingHom.ker ev)
  have hI_le : I ≤ q.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    have : Ideal.comap f.toRingHom q.asIdeal = RingHom.ker ev := congrArg PrimeSpectrum.asIdeal hq
    exact this.ge
  have hI_ne_top : I ≠ ⊤ := fun htop => q.isPrime.ne_top (top_le_iff.mp (htop ▸ hI_le))
  have hzl_ne : (MvPolynomial.zeroLocus ℂ I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hrad : I.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) I, hemp,
        MvPolynomial.vanishingIdeal_empty]
    have h1 : (1 : MvPolynomial σ ℂ) ∈ I.radical := hrad ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := h1
    rw [one_pow] at hk
    exact hI_ne_top (Ideal.eq_top_of_isUnit_mem I hk isUnit_one)
  obtain ⟨x, hx⟩ := hzl_ne
  refine ⟨x, funext fun j => ?_⟩
  have hj_ker : MvPolynomial.X j - MvPolynomial.C (y j) ∈ RingHom.ker ev := by
    simp [ev, RingHom.mem_ker]
  have hj_I : P j - MvPolynomial.C (y j) ∈ I := by
    have hmem : f.toRingHom (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ I :=
      Ideal.mem_map_of_mem f.toRingHom hj_ker
    have heq : f.toRingHom (MvPolynomial.X j - MvPolynomial.C (y j)) = P j - MvPolynomial.C (y j) := by
      simp [f]
    rwa [heq] at hmem
  have hj_eval := hx (P j - MvPolynomial.C (y j)) hj_I
  simp only [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hj_eval
  exact hj_eval

/-! ## Part 4: Generic Rank-`r` Parameterization & Surjective-Jacobian Upper Bound -/

private abbrev ParamIdx (m₁ m₂ m₃ r : ℕ) : Type :=
  (Fin r × Fin m₁) ⊕ (Fin r × Fin m₂) ⊕ (Fin r × Fin m₃)

private noncomputable def rankParamPoly (m₁ m₂ m₃ r : ℕ) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ParamIdx m₁ m₂ m₃ r) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin r,
      MvPolynomial.X (Sum.inl (t, i)) *
      MvPolynomial.X (Sum.inr (Sum.inl (t, j))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private noncomputable def rankParamMap (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) → (TensorIdx m₁ m₂ m₃ → ℂ) :=
  fun p idx => MvPolynomial.aeval p (rankParamPoly m₁ m₂ m₃ r idx)

private lemma rankParamMap_eval {m₁ m₂ m₃ r : ℕ} (p : ParamIdx m₁ m₂ m₃ r → ℂ)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    rankParamMap m₁ m₂ m₃ r p (i, j, k) = ∑ t : Fin r,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) := by
  simp [rankParamMap, rankParamPoly]

private lemma rankParamMap_contDiff (m₁ m₂ m₃ r : ℕ) :
    ContDiff ℂ 1 (rankParamMap m₁ m₂ m₃ r) := by
  rw [contDiff_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  refine ContDiff.sum fun t _ => ?_
  exact ((contDiff_apply ℂ (fun _ => ℂ) (Sum.inl (t, i))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inl (t, j))))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inr (t, k))))

private noncomputable def rankParamDerivLin {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →ₗ[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) where
  toFun v idx :=
    let ⟨i, j, k⟩ := idx
    ∑ t : Fin r,
      (v (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * v (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * v (Sum.inr (Sum.inr (t, k))))
  map_add' u v := by
    ext ⟨i, j, k⟩
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  map_smul' c v := by
    ext ⟨i, j, k⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

private noncomputable def rankParamDeriv {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) :=
  (rankParamDerivLin p₀).toContinuousLinearMap

private lemma rankParam_hasFDerivAt {m₁ m₂ m₃ r : ℕ} (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ) :
    HasFDerivAt (rankParamMap m₁ m₂ m₃ r) (rankParamDeriv p₀) p₀ := by
  let D := rankParamDeriv p₀
  have hDeq : D = ContinuousLinearMap.pi
      (fun idx : TensorIdx m₁ m₂ m₃ => (ContinuousLinearMap.proj idx).comp D) := by
    ext v idx; rfl
  rw [show rankParamDeriv p₀ = D from rfl, hDeq, hasFDerivAt_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  let Lterm : Fin r → ((ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] ℂ) := fun t =>
    (p₀ (Sum.inr (Sum.inr (t, k))) •
      (p₀ (Sum.inr (Sum.inl (t, j))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)) +
       p₀ (Sum.inl (t, i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))))) +
    (p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j)))) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))
  have hterm : ∀ t : Fin r,
      HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ =>
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
        (Lterm t) p₀ := by
    intro t
    have ha : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i)))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))).hasFDerivAt
    have hb : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))).hasFDerivAt
    have hc : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inr (t, k))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))).hasFDerivAt
    have habc := (ha.mul hb).mul hc
    have hL : Lterm t =
        (((fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i))) *
          (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))) p₀ •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k))) +
          p₀ (Sum.inr (Sum.inr (t, k))) •
            (p₀ (Sum.inl (t, i)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))) +
            p₀ (Sum.inr (Sum.inl (t, j))) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)))) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [Lterm, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.mul_apply,
        smul_eq_mul]
      ring
    rw [hL]
    exact habc
  have hsum : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => ∑ t : Fin r,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
      (∑ t : Fin r, Lterm t) p₀ :=
    HasFDerivAt.fun_sum fun t _ => hterm t
  have hLsum : (ContinuousLinearMap.proj (i, j, k)).comp D = ∑ t : Fin r, Lterm t := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [D, rankParamDeriv, rankParamDerivLin, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, sum_apply, Lterm, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hLsum]
  exact hsum

private lemma dense_open_cprank_le_of_surjective_deriv {m₁ m₂ m₃ r : ℕ}
    (p₀ : ParamIdx m₁ m₂ m₃ r → ℂ)
    (hsurj_D : Function.Surjective (rankParamDeriv p₀)) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  have hsurj : Function.Surjective (fderiv ℂ (rankParamMap m₁ m₂ m₃ r) p₀) := by
    rw [(rankParam_hasFDerivAt p₀).fderiv]
    exact hsurj_D
  obtain ⟨V, hVopen, hVne, hVsub⟩ :=
    exists_nonempty_open_subset_range_of_surjective_fderiv (rankParamMap_contDiff m₁ m₂ m₃ r) hsurj
  obtain ⟨g, hg0, hg_sub⟩ :=
    exists_nonzero_poly_subset_range (rankParamPoly m₁ m₂ m₃ r) hVopen hVne hVsub
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg0
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  obtain ⟨p, hp⟩ := hg_sub y hyU
  let term : Fin r → Holor ℂ [m₁, m₂, m₃] := fun t =>
    let a : Holor ℂ [m₁] := fun idx =>
      match idx with
      | ⟨[i], hi⟩ => p (Sum.inl (t, ⟨i, (List.forall₂_cons.mp hi).1⟩))
    let b : Holor ℂ [m₂] := fun idx =>
      match idx with
      | ⟨[j], hj⟩ => p (Sum.inr (Sum.inl (t, ⟨j, (List.forall₂_cons.mp hj).1⟩)))
    let c : Holor ℂ [m₃] := fun idx =>
      match idx with
      | ⟨[k], hk⟩ => p (Sum.inr (Sum.inr (t, ⟨k, (List.forall₂_cons.mp hk).1⟩)))
    Holor.mul a (Holor.mul b (Holor.mul c (fun _ => (1 : ℂ))))
  have hterm_r1 : ∀ t : Fin r, Holor.CPRankMax1 (term t) := fun _ =>
    Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
      (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
  have hsum : e y = ∑ t : Fin r, term t := by
    funext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := (idx3Equiv m₁ m₂ m₃).surjective idx
    have hsum_apply : (∑ t : Fin r, term t) (idx3Equiv m₁ m₂ m₃ (i, j, k)) =
        ∑ t : Fin r, term t (idx3Equiv m₁ m₂ m₃ (i, j, k)) :=
      Finset.sum_apply _ _ _
    rw [hsum_apply]
    have hy_eq : e y (idx3Equiv m₁ m₂ m₃ (i, j, k)) = rankParamMap m₁ m₂ m₃ r p (i, j, k) := by
      rw [← hp]
      exact congrArg (rankParamMap m₁ m₂ m₃ r p) ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))
    rw [hy_eq, rankParamMap_eval, show idx3Equiv m₁ m₂ m₃ (i, j, k) = mkIdx3 i j k from rfl]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
    ring
  have hmax : ∀ S : Finset (Fin r), Holor.CPRankMax S.card (∑ t ∈ S, term t) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty]
      exact Holor.CPRankMax.zero
    | insert t S ht ih =>
      rw [Finset.card_insert_of_notMem ht, Finset.sum_insert ht]
      exact Holor.CPRankMax.succ S.card (term t) (∑ x ∈ S, term x) (hterm_r1 t) ih
  have hspec : Holor.CPRankMax r (e y) := by
    rw [hsum]
    simpa [Fintype.card_fin] using hmax Finset.univ
  classical
  exact Nat.find_min' _ hspec


namespace Mode3Lower
private lemma cprank_le_mul_first_two {m₁ m₂ m₃ : ℕ} (T : Holor ℂ [m₁, m₂, m₃]) :
    T.cprank ≤ m₁ * m₂ := by
  let term : Fin m₁ × Fin m₂ → Holor ℂ [m₁, m₂, m₃] := fun ⟨i₀, j₀⟩ =>
    let a : Holor ℂ [m₁] := fun idx =>
      match idx with
      | ⟨[i], _⟩ => if i = i₀.val then 1 else 0
    let b : Holor ℂ [m₂] := fun idx =>
      match idx with
      | ⟨[j], _⟩ => if j = j₀.val then 1 else 0
    let c : Holor ℂ [m₃] := fun idx =>
      match idx with
      | ⟨[k], hk⟩ => T (mkIdx3 i₀ j₀ ⟨k, (List.forall₂_cons.mp hk).1⟩)
    Holor.mul a (Holor.mul b (Holor.mul c (fun _ => (1 : ℂ))))
  have hterm_r1 : ∀ p : Fin m₁ × Fin m₂, Holor.CPRankMax1 (term p) := fun _ =>
    Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
      (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
  have hsum : T = ∑ p : Fin m₁ × Fin m₂, term p := by
    funext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := (idx3Equiv m₁ m₂ m₃).surjective idx
    have hsum_apply : (∑ p : Fin m₁ × Fin m₂, term p) (idx3Equiv m₁ m₂ m₃ (i, j, k)) =
        ∑ p : Fin m₁ × Fin m₂, term p (idx3Equiv m₁ m₂ m₃ (i, j, k)) :=
      Finset.sum_apply _ _ _
    rw [hsum_apply, show idx3Equiv m₁ m₂ m₃ (i, j, k) = mkIdx3 i j k from rfl,
      Finset.sum_eq_single (i, j)]
    · simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
    · rintro ⟨i', j'⟩ _ hne
      have : i.val ≠ i'.val ∨ j.val ≠ j'.val := by
        by_contra hall
        push Not at hall
        exact hne (Prod.ext (Fin.ext hall.1.symm) (Fin.ext hall.2.symm))
      rcases this with hi | hj
      · simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop, hi]
      · simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmax : ∀ S : Finset (Fin m₁ × Fin m₂), Holor.CPRankMax S.card (∑ p ∈ S, term p) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty]
      exact Holor.CPRankMax.zero
    | insert p S hp ih =>
      rw [Finset.card_insert_of_notMem hp, Finset.sum_insert hp]
      exact Holor.CPRankMax.succ S.card (term p) (∑ x ∈ S, term x) (hterm_r1 p) ih
  have hspec : Holor.CPRankMax (m₁ * m₂) T := by
    rw [hsum]
    simpa [Fintype.card_prod, Fintype.card_fin] using hmax Finset.univ
  classical
  exact Nat.find_min' _ hspec

/-- Mode-3 flattening of a 3-tensor: an `(m₁ * m₂) × m₃` matrix. -/
private def flatten3 {m₁ m₂ m₃ : ℕ} (T : Holor ℂ [m₁, m₂, m₃]) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₃) ℂ :=
  fun p k => T (mkIdx3 p.1 p.2 k)

private lemma flatten3_zero (m₁ m₂ m₃ : ℕ) :
    flatten3 (0 : Holor ℂ [m₁, m₂, m₃]) = 0 := rfl

private lemma flatten3_add {m₁ m₂ m₃ : ℕ} (T₁ T₂ : Holor ℂ [m₁, m₂, m₃]) :
    flatten3 (T₁ + T₂) = flatten3 T₁ + flatten3 T₂ := rfl

private lemma rank_vecMulVec_le_one {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℂ) (v : β → ℂ) : (Matrix.vecMulVec u v).rank ≤ 1 := by
  have hle : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨w, rfl⟩
    have hmul : (Matrix.vecMulVec u v).mulVec w = (dotProduct v w) • u := by
      ext i
      simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [Matrix.mulVecLin_apply, hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  calc (Matrix.vecMulVec u v).rank
      = Module.finrank ℂ (LinearMap.range (Matrix.vecMulVec u v).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.span ℂ {u}) := Submodule.finrank_mono hle
    _ ≤ 1 := by
      simpa using finrank_span_le_card (R := ℂ) ({u} : Set (α → ℂ))

private lemma flatten3_cprankMax1_rank_le_one {m₁ m₂ m₃ : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax1 T) : (flatten3 T).rank ≤ 1 := by
  cases h with
  | cons a b hb =>
    cases hb with
    | cons b₁ b₂ hb₂ =>
      cases hb₂ with
      | cons c₁ c₂ hc₂ =>
        cases hc₂ with
        | nil =>
          have hflat : flatten3 (Holor.mul a (Holor.mul b₁ (Holor.mul c₁ c₂))) =
              Matrix.vecMulVec
                (fun p : Fin m₁ × Fin m₂ =>
                  a ⟨[p.1.val], by simp [p.1.isLt]⟩ * b₁ ⟨[p.2.val], by simp [p.2.isLt]⟩)
                (fun k : Fin m₃ =>
                  c₁ ⟨[k.val], by simp [k.isLt]⟩ * c₂ ⟨[], by simp⟩) := by
            ext ⟨i, j⟩ k
            simp [flatten3, mkIdx3, Matrix.vecMulVec, Holor.mul, HolorIndex.take, HolorIndex.drop]
            ring
          rw [hflat]
          exact rank_vecMulVec_le_one _ _

private lemma matrix_rank_add_le {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  let SA : Submodule ℂ (α → ℂ) := LinearMap.range A.mulVecLin
  let SB : Submodule ℂ (α → ℂ) := LinearMap.range B.mulVecLin
  have hle : LinearMap.range (A + B).mulVecLin ≤ SA ⊔ SB := by
    rintro _ ⟨w, rfl⟩
    have hadd : (A + B).mulVecLin w = A.mulVecLin w + B.mulVecLin w := by simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq SA SB
  calc (A + B).rank
      = Module.finrank ℂ (LinearMap.range (A + B).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (SA ⊔ SB : Submodule ℂ (α → ℂ)) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ SA + Module.finrank ℂ SB := by omega
    _ = A.rank + B.rank := rfl

private lemma rank_flatten3_le_of_cprankMax {m₁ m₂ m₃ r : ℕ} {T : Holor ℂ [m₁, m₂, m₃]}
    (h : Holor.CPRankMax r T) : (flatten3 T).rank ≤ r := by
  induction r generalizing T with
  | zero =>
    cases h with
    | zero =>
      rw [flatten3_zero]
      simp [Matrix.rank]
  | succ r ih =>
    cases h with
    | succ =>
      rename_i x y h1 hrest
      rw [flatten3_add]
      calc (flatten3 x + flatten3 y).rank
          ≤ (flatten3 x).rank + (flatten3 y).rank := matrix_rank_add_le _ _
        _ ≤ 1 + r := Nat.add_le_add (flatten3_cprankMax1_rank_le_one h1) (ih hrest)
        _ = r + 1 := Nat.add_comm _ _

private lemma rank_flatten3_le_cprank {m₁ m₂ m₃ : ℕ} (T : Holor ℂ [m₁, m₂, m₃]) :
    (flatten3 T).rank ≤ T.cprank := by
  classical
  have hspec : Holor.CPRankMax T.cprank T :=
    Nat.find_spec (p := fun n => Holor.CPRankMax n T)
      ⟨[m₁, m₂, m₃].prod, Holor.cprankMax_upper_bound T⟩
  exact rank_flatten3_le_of_cprankMax hspec

private lemma rank_submatrix_le {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (M : Matrix α β ℂ) (e₁ : α' → α) (e₂ : β' ↪ β) :
    (M.submatrix e₁ e₂).rank ≤ M.rank := by
  classical
  let proj : (α → ℂ) →ₗ[ℂ] (α' → ℂ) :=
    { toFun := fun v i => v (e₁ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ext0 : (β' → ℂ) →ₗ[ℂ] (β → ℂ) :=
    { toFun := fun w j => ∑ b : β', if e₂ b = j then w b else 0
      map_add' := fun u v => by
        ext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      map_smul' := fun c u => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp }
  have hcomp : (M.submatrix e₁ e₂).mulVecLin = proj.comp (M.mulVecLin.comp ext0) := by
    apply LinearMap.ext
    intro w
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, proj, ext0, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ j : β', M (e₁ i) (e₂ j) * w j
        = ∑ b : β', ∑ j : β, if e₂ b = j then M (e₁ i) j * w b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = ∑ j : β, ∑ b : β', if e₂ b = j then M (e₁ i) j * w b else 0 := Finset.sum_comm
      _ = ∑ j : β, M (e₁ i) j * ∑ b : β', if e₂ b = j then w b else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hrange : LinearMap.range (M.submatrix e₁ e₂).mulVecLin ≤
      Submodule.map proj (LinearMap.range M.mulVecLin) := by
    rw [hcomp]
    rintro _ ⟨w, rfl⟩
    exact ⟨M.mulVecLin (ext0 w), ⟨ext0 w, rfl⟩, rfl⟩
  calc (M.submatrix e₁ e₂).rank
      = Module.finrank ℂ (LinearMap.range (M.submatrix e₁ e₂).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.map proj (LinearMap.range M.mulVecLin)) :=
        Submodule.finrank_mono hrange
    _ ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) :=
        Submodule.finrank_map_le proj (LinearMap.range M.mulVecLin)
    _ = M.rank := rfl

private lemma dense_open_cprank_ge_min (m₁ m₂ m₃ : ℕ) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧
      ∀ T ∈ U, min m₃ (m₁ * m₂) ≤ T.cprank := by
  classical
  set r := min m₃ (m₁ * m₂)
  have hr1 : r ≤ m₁ * m₂ := Nat.min_le_right _ _
  have hr2 : r ≤ m₃ := Nat.min_le_left _ _
  let e1 : Fin r ↪ Fin m₁ × Fin m₂ :=
    (Fin.castLEEmb hr1).trans
      ((Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m₁ × Fin m₂) = m₁ * m₂)).symm.toEmbedding)
  let e2 : Fin r ↪ Fin m₃ := Fin.castLEEmb hr2
  let subMat : Holor ℂ [m₁, m₂, m₃] → Matrix (Fin r) (Fin r) ℂ :=
    fun T => (flatten3 T).submatrix e1 e2
  let U : Set (Holor ℂ [m₁, m₂, m₃]) := {T | (subMat T).det ≠ 0}
  refine ⟨U, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun T : Holor ℂ [m₁, m₂, m₃] => (subMat T).det) := by
      apply Continuous.matrix_det
      exact continuous_pi fun a => continuous_pi fun b =>
        continuous_apply (mkIdx3 (e1 a).1 (e1 a).2 (e2 b))
    exact isOpen_ne.preimage hcont
  · rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro T
    let I₀ : Holor ℂ [m₁, m₂, m₃] := fun idx =>
      if ∃ a : Fin r, idx = mkIdx3 (e1 a).1 (e1 a).2 (e2 a) then 1 else 0
    have hsub_I₀ : subMat I₀ = (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext a b
      simp only [subMat, Matrix.submatrix_apply, flatten3, I₀, Matrix.one_apply]
      split_ifs with h1 h2 h2
      · rfl
      · obtain ⟨a', ha'⟩ := h1
        have htuple : ((e1 a).1, (e1 a).2, e2 b) = ((e1 a').1, (e1 a').2, e2 a') :=
          (idx3Equiv m₁ m₂ m₃).injective ha'
        have he1 : e1 a = e1 a' :=
          Prod.ext (congrArg (fun p => p.1) htuple) (congrArg (fun p => p.2.1) htuple)
        have he2 : e2 b = e2 a' := congrArg (fun p => p.2.2) htuple
        exact absurd ((e1.injective he1).trans (e2.injective he2).symm) h2
      · exfalso; exact h1 ⟨b, by rw [h2]⟩
      · rfl
    have hsub_add : ∀ c : ℂ, subMat (T + c • I₀) = subMat T + c • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      intro c
      rw [← hsub_I₀]
      rfl
    have hpoly : ∀ c : ℂ, (subMat (T + c • I₀)).det = (-subMat T).charpoly.eval c := by
      intro c
      rw [hsub_add c, Matrix.eval_charpoly]
      congr 1
      ext a b
      simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      ring
    have hmonic : (-subMat T).charpoly.Monic := Matrix.charpoly_monic _
    have hne0 : (-subMat T).charpoly ≠ 0 := hmonic.ne_zero
    have hev : ∀ᶠ N : ℕ in Filter.atTop, T + (((N : ℝ) + 1)⁻¹ : ℂ) • I₀ ∈ U := by
      have hinj : Function.Injective (fun N : ℕ => (((N : ℝ) + 1)⁻¹ : ℂ)) := by
        intro a b hab
        have h1 : ((a : ℝ) + 1)⁻¹ = ((b : ℝ) + 1)⁻¹ := Complex.ofReal_injective (by simpa using hab)
        have h2 : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_injective h1
        exact_mod_cast (by linarith : (a : ℝ) = b)
      have hfinN : {N : ℕ | (-subMat T).charpoly.eval (((N : ℝ) + 1)⁻¹ : ℂ) = 0}.Finite := by
        refine Set.Finite.preimage hinj.injOn (s := {c : ℂ | (-subMat T).charpoly.eval c = 0}) ?_
        refine ((-subMat T).charpoly.roots.toFinset.finite_toSet).subset ?_
        intro c hc
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot]
        exact hc
      obtain ⟨M, hM⟩ := hfinN.bddAbove
      rw [Filter.eventually_atTop]
      refine ⟨M + 1, fun N hN => ?_⟩
      show (subMat (T + (((N : ℝ) + 1)⁻¹ : ℂ) • I₀)).det ≠ 0
      rw [hpoly]
      intro hroot
      have hle : N ≤ M := hM hroot
      omega
    have htend : Filter.Tendsto (fun N : ℕ => T + (((N : ℝ) + 1)⁻¹ : ℂ) • I₀)
        Filter.atTop (nhds T) := by
      refine tendsto_pi_nhds.mpr fun idx => ?_
      have h0 : Filter.Tendsto (fun N : ℕ => (((N : ℝ) + 1)⁻¹ : ℂ)) Filter.atTop (nhds 0) := by
        have hr : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hc : Filter.Tendsto (fun N : ℕ => Complex.ofReal (((N : ℝ) + 1)⁻¹))
            Filter.atTop (nhds (Complex.ofReal 0)) :=
          (Complex.continuous_ofReal.tendsto 0).comp hr
        simpa using hc
      change Filter.Tendsto (fun N : ℕ => T idx + (((N : ℝ) + 1)⁻¹ : ℂ) * I₀ idx)
        Filter.atTop (nhds (T idx))
      simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    exact mem_closure_of_tendsto htend hev
  · intro T hT
    have hdet : (subMat T).det ≠ 0 := hT
    have hrank_sub : (subMat T).rank = r := by
      rw [Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet))]
      simp
    have hle : (subMat T).rank ≤ (flatten3 T).rank := rank_submatrix_le (flatten3 T) e1 e2
    exact hrank_sub ▸ hle.trans (rank_flatten3_le_cprank T)


end Mode3Lower

namespace CriticalUpper
/-! ## Part 4: Surjective Jacobian for Rank-`r` Parameterization (`r > (m₁ - 1)(m₂ - 1)`, `r ≥ m₃`) -/

private lemma poly_eval_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

private lemma bivariate_vanishing_lemma {m₁ m₂ r : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hcrit : (m₁ - 1) * (m₂ - 1) < r)
    (s : Fin r) (M : Fin m₁ → Fin m₂ → ℂ)
    (hcol : ∀ i : Fin m₁, ∑ j : Fin m₂, M i j * ((s.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0)
    (hrow : ∀ j : Fin m₂, ∑ i : Fin m₁, M i j * (s.val + 1 : ℂ) ^ i.val = 0)
    (hpt : ∀ t : Fin r, ∑ i : Fin m₁, ∑ j : Fin m₂,
      M i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0) :
    ∀ i j, M i j = 0 := by
  let x : Fin r → ℂ := fun t => (t.val + 1 : ℂ)
  let y : Fin r → ℂ := fun t => (x t) ^ (m₁ - 1)
  let Pj : Fin m₂ → Polynomial ℂ := fun j =>
    ∑ i : Fin m₁, Polynomial.C (M i j) * Polynomial.X ^ i.val
  have hPj_eval : ∀ (j : Fin m₂) (u : ℂ),
      (Pj j).eval u = ∑ i : Fin m₁, M i j * u ^ i.val := by
    intro j u
    simp [Pj, poly_eval_sum]
  have hPj_coeff_lt : ∀ (j : Fin m₂) (i : Fin m₁), (Pj j).coeff i.val = M i j := by
    intro j i
    simp only [Pj, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      have : i.val ≠ i'.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hPj_coeff_ge : ∀ (j : Fin m₂) (d : ℕ), m₁ ≤ d → (Pj j).coeff d = 0 := by
    intro j d hd
    simp only [Pj, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : d ≠ i.val := by omega
    simp [this]
  have hdvd_X : ∀ j : Fin m₂, (Polynomial.X - Polynomial.C (x s)) ∣ Pj j := by
    intro j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, hPj_eval]
    exact hrow j
  choose Qj hQj using hdvd_X
  have hlin_ne0 : (Polynomial.X - Polynomial.C (x s) : Polynomial ℂ) ≠ 0 :=
    (Polynomial.monic_X_sub_C (x s)).ne_zero
  have hQj_coeff_ge : ∀ (j : Fin m₂) (d : ℕ), m₁ - 1 ≤ d → (Qj j).coeff d = 0 := by
    intro j d hd
    by_cases hQ0 : Qj j = 0
    · simp [hQ0]
    · have hPj_ne0 : Pj j ≠ 0 := by
        rw [hQj j]
        exact mul_ne_zero hlin_ne0 hQ0
      have hPj_deg : (Pj j).natDegree < m₁ := by
        by_contra hge
        push Not at hge
        have hlc : (Pj j).coeff (Pj j).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPj_ne0
        exact hlc (hPj_coeff_ge j _ hge)
      have hmul_deg : (Pj j).natDegree = 1 + (Qj j).natDegree := by
        rw [hQj j, Polynomial.natDegree_mul hlin_ne0 hQ0, Polynomial.natDegree_X_sub_C]
      have hQ_deg : (Qj j).natDegree < d := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hQ_deg
  let Q : Polynomial (Polynomial ℂ) :=
    ∑ j : Fin m₂, Polynomial.C (Qj j) * Polynomial.X ^ j.val
  have hQ_coeff_lt : ∀ j : Fin m₂, Q.coeff j.val = Qj j := by
    intro j
    simp only [Q, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      have : j.val ≠ j'.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQ_coeff_ge : ∀ d : ℕ, m₂ ≤ d → Q.coeff d = 0 := by
    intro d hd
    simp only [Q, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : d ≠ j.val := by omega
    simp [this]
  have hQ_root : Q.eval (Polynomial.C (y s)) = 0 := by
    have hmul : (Polynomial.X - Polynomial.C (x s)) * Q.eval (Polynomial.C (y s)) = 0 := by
      apply AddMonoidAlgebra.ext
      ext d
      simp only [Q, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum, Polynomial.coeff_zero]
      have hrew : ∑ j : Fin m₂, (Polynomial.X - Polynomial.C (x s)) *
          (Qj j * Polynomial.C (y s) ^ j.val) =
          ∑ j : Fin m₂, Pj j * Polynomial.C ((y s) ^ j.val) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← hQj j]
        simp only [y, map_pow]
      rw [hrew, poly_coeff_sum]
      by_cases hd : d < m₁
      · have : ∑ j : Fin m₂, (Pj j * Polynomial.C ((y s) ^ j.val)).coeff d =
            ∑ j : Fin m₂, M ⟨d, hd⟩ j * (y s) ^ j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_mul_C, hPj_coeff_lt j ⟨d, hd⟩]
        rw [this]
        exact hcol ⟨d, hd⟩
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_mul_C, hPj_coeff_ge j d (by omega), zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_left hlin_ne0
  have hdvd_Y : (Polynomial.X - Polynomial.C (Polynomial.C (y s))) ∣ Q := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    exact hQ_root
  obtain ⟨R, hR⟩ := hdvd_Y
  have hlinY_ne0 : (Polynomial.X - Polynomial.C (Polynomial.C (y s)) :
      Polynomial (Polynomial ℂ)) ≠ 0 :=
    (Polynomial.monic_X_sub_C (Polynomial.C (y s))).ne_zero
  have hR_coeff_ge : ∀ d : ℕ, m₂ - 1 ≤ d → R.coeff d = 0 := by
    intro d hd
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hQ_ne0 : Q ≠ 0 := by
        rw [hR]
        exact mul_ne_zero hlinY_ne0 hR0
      have hQ_deg : Q.natDegree < m₂ := by
        by_contra hge
        push Not at hge
        have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0
        exact hlc (hQ_coeff_ge _ hge)
      have hmul_deg : Q.natDegree = 1 + R.natDegree := by
        rw [hR, Polynomial.natDegree_mul hlinY_ne0 hR0, Polynomial.natDegree_X_sub_C]
      have hR_deg : R.natDegree < d := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hR_deg
  have hR_rec : ∀ j : ℕ, R.coeff j = Q.coeff (j + 1) + Polynomial.C (y s) * R.coeff (j + 1) := by
    intro j
    have hcoeff : Q.coeff (j + 1) =
        ((Polynomial.X - Polynomial.C (Polynomial.C (y s))) * R).coeff (j + 1) := by
      rw [hR]
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hcoeff
    linear_combination -hcoeff
  have hR_inner_ge : ∀ (k : ℕ) (j : ℕ), m₂ - 1 ≤ j + k →
      ∀ d : ℕ, m₁ - 1 ≤ d → (R.coeff j).coeff d = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj d _
      rw [hR_coeff_ge j (by omega), Polynomial.coeff_zero]
    | succ k ih =>
      intro j hj d hd
      rw [hR_rec j, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h1 : (Q.coeff (j + 1)).coeff d = 0 := by
        by_cases hj1 : j + 1 < m₂
        · rw [hQ_coeff_lt ⟨j + 1, hj1⟩]
          exact hQj_coeff_ge ⟨j + 1, hj1⟩ d hd
        · rw [hQ_coeff_ge (j + 1) (by omega), Polynomial.coeff_zero]
      have h2 : (R.coeff (j + 1)).coeff d = 0 := ih (j + 1) (by omega) d hd
      rw [h1, h2, mul_zero, add_zero]
  have hR_inner_bound : ∀ (j d : ℕ), m₁ - 1 ≤ d → (R.coeff j).coeff d = 0 := by
    intro j d hd
    exact hR_inner_ge (m₂ - 1) j (by omega) d hd
  let r_uni : Polynomial ℂ := R.eval (Polynomial.X ^ (m₁ - 1))
  have hR_as_sum : R = ∑ j : Fin (m₂ - 1), Polynomial.C (R.coeff j.val) * Polynomial.X ^ j.val := by
    apply AddMonoidAlgebra.ext
    ext d
    simp only [poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hd : d < m₂ - 1
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro j _ hne
        have : d ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hR_coeff_ge d (by omega)]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have : d ≠ j.val := by omega
      simp [this]
  have hr_uni_sum : r_uni =
      ∑ j : Fin (m₂ - 1), R.coeff j.val * Polynomial.X ^ ((m₁ - 1) * j.val) := by
    conv_lhs => rw [show r_uni = R.eval (Polynomial.X ^ (m₁ - 1)) from rfl, hR_as_sum]
    simp only [poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
  have hr_uni_coeff : ∀ (i : Fin (m₁ - 1)) (j : Fin (m₂ - 1)),
      r_uni.coeff (i.val + (m₁ - 1) * j.val) = (R.coeff j.val).coeff i.val := by
    intro i j
    rw [hr_uni_sum, poly_coeff_sum]
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_mul_X_pow']
      simp
    · intro j' _ hne
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · have hgt : j'.val < j.val := by
          by_contra hnot
          push Not at hnot
          have hgt' : j.val < j'.val := lt_of_le_of_ne hnot (fun h => hne (Fin.ext h.symm))
          have : (m₁ - 1) * (j.val + 1) ≤ (m₁ - 1) * j'.val :=
            Nat.mul_le_mul_left _ hgt'
          have : i.val + (m₁ - 1) * j.val < (m₁ - 1) * (j.val + 1) := by
            rw [mul_add, mul_one]; omega
          omega
        have hdiff : m₁ - 1 ≤ i.val + (m₁ - 1) * j.val - (m₁ - 1) * j'.val := by
          have : (m₁ - 1) * (j'.val + 1) ≤ (m₁ - 1) * j.val :=
            Nat.mul_le_mul_left _ hgt
          rw [mul_add, mul_one] at this
          omega
        exact hR_inner_bound j'.val _ hdiff
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  have hr_uni_coeff_ge : ∀ d : ℕ, (m₁ - 1) * (m₂ - 1) ≤ d → r_uni.coeff d = 0 := by
    intro d hd
    rw [hr_uni_sum, poly_coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hle
    · have hjle : (m₁ - 1) * (j.val + 1) ≤ (m₁ - 1) * (m₂ - 1) :=
        Nat.mul_le_mul_left _ j.isLt
      rw [mul_add, mul_one] at hjle
      exact hR_inner_bound j.val _ (by omega)
    · rfl
  have hr_uni_eval : ∀ t : Fin r, t ≠ s → r_uni.eval (x t) = 0 := by
    intro t hts
    have hprod : (x t - x s) * (y t - y s) * r_uni.eval (x t) = 0 := by
      have hQ_eval_t : (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) =
          (y t - y s) * r_uni.eval (x t) := by
        rw [hR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
      have hQ_eval_t2 : (x t - x s) * (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) =
          ∑ i : Fin m₁, ∑ j : Fin m₂, M i j * (x t) ^ i.val * (y t) ^ j.val := by
        have hstep1 : (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) =
            ∑ j : Fin m₂, (Qj j).eval (x t) * (y t) ^ j.val := by
          simp only [Q, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, y]
        rw [hstep1, Finset.mul_sum]
        calc ∑ j : Fin m₂, (x t - x s) * ((Qj j).eval (x t) * (y t) ^ j.val)
            = ∑ j : Fin m₂, (Pj j).eval (x t) * (y t) ^ j.val := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hval : (Pj j).eval (x t) = (x t - x s) * (Qj j).eval (x t) := by
                rw [hQj j, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
              rw [hval, mul_assoc]
          _ = ∑ j : Fin m₂, ∑ i : Fin m₁, M i j * (x t) ^ i.val * (y t) ^ j.val := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hPj_eval, Finset.sum_mul]
          _ = ∑ i : Fin m₁, ∑ j : Fin m₂, M i j * (x t) ^ i.val * (y t) ^ j.val :=
              Finset.sum_comm
      calc (x t - x s) * (y t - y s) * r_uni.eval (x t)
          = (x t - x s) * ((y t - y s) * r_uni.eval (x t)) := by ring
        _ = (x t - x s) * (Q.eval (Polynomial.X ^ (m₁ - 1))).eval (x t) := by rw [← hQ_eval_t]
        _ = ∑ i : Fin m₁, ∑ j : Fin m₂, M i j * (x t) ^ i.val * (y t) ^ j.val := hQ_eval_t2
        _ = 0 := hpt t
    have hx_ne : x t - x s ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      dsimp only [x] at heq
      have hnat : (t.val + 1 : ℕ) = (s.val + 1 : ℕ) := by exact_mod_cast heq
      exact hts (Fin.ext (by omega))
    have hy_ne : y t - y s ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      have hnat : (t.val + 1 : ℕ) ^ (m₁ - 1) = (s.val + 1 : ℕ) ^ (m₁ - 1) := by
        have hcast : (((t.val + 1 : ℕ) ^ (m₁ - 1) : ℕ) : ℂ) =
            (((s.val + 1 : ℕ) ^ (m₁ - 1) : ℕ) : ℂ) := by
          simpa [y, x] using heq
        exact Nat.cast_injective hcast
      have hbase : t.val + 1 = s.val + 1 := Nat.pow_left_injective (by omega) hnat
      exact hts (Fin.ext (by omega))
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hx_ne hy_ne)
  have hr_uni_zero : r_uni = 0 := by
    by_contra hne
    have hdeg : r_uni.natDegree < (m₁ - 1) * (m₂ - 1) := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hr_uni_coeff_ge _ hge)
    have hx_inj : Function.Injective x := by
      intro a b hab
      dsimp only [x] at hab
      have hnat : (a.val + 1 : ℕ) = (b.val + 1 : ℕ) := by exact_mod_cast hab
      exact Fin.ext (by omega)
    let S : Finset ℂ := (Finset.univ.erase s).image x
    have hS_card : S.card = r - 1 := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin]
    have hS_sub : S ⊆ r_uni.roots.toFinset := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hr_uni_eval t (Finset.ne_of_mem_erase ht)
    have hle1 : S.card ≤ r_uni.roots.toFinset.card := Finset.card_le_card hS_sub
    have hle2 : r_uni.roots.toFinset.card ≤ r_uni.roots.card := Multiset.toFinset_card_le _
    have hle3 : r_uni.roots.card ≤ r_uni.natDegree := Polynomial.card_roots' r_uni
    omega
  have hR_zero : R = 0 := by
    apply AddMonoidAlgebra.ext
    ext j i
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
    by_cases hj : j < m₂ - 1
    · by_cases hi : i < m₁ - 1
      · have h := hr_uni_coeff ⟨i, hi⟩ ⟨j, hj⟩
        rw [hr_uni_zero, Polynomial.coeff_zero] at h
        exact h.symm
      · exact hR_inner_bound j i (by omega)
    · rw [hR_coeff_ge j (by omega), Polynomial.coeff_zero]
  have hQ_zero : Q = 0 := by rw [hR, hR_zero, mul_zero]
  intro i j
  have hQj_zero : Qj j = 0 := by
    rw [← hQ_coeff_lt j, hQ_zero, Polynomial.coeff_zero]
  have hPj_zero : Pj j = 0 := by rw [hQj j, hQj_zero, mul_zero]
  rw [← hPj_coeff_lt j i, hPj_zero, Polynomial.coeff_zero]

private abbrev ParamIdx (m₁ m₂ m₃ r : ℕ) : Type :=
  (Fin r × Fin m₁) ⊕ (Fin r × Fin m₂) ⊕ (Fin r × Fin m₃)

private noncomputable def rankParamPoly (m₁ m₂ m₃ r : ℕ) :
    TensorIdx m₁ m₂ m₃ → MvPolynomial (ParamIdx m₁ m₂ m₃ r) ℂ :=
  fun ⟨i, j, k⟩ =>
    ∑ t : Fin r,
      MvPolynomial.X (Sum.inl (t, i)) *
      MvPolynomial.X (Sum.inr (Sum.inl (t, j))) *
      MvPolynomial.X (Sum.inr (Sum.inr (t, k)))

private noncomputable def rankParamMap (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) → (TensorIdx m₁ m₂ m₃ → ℂ) :=
  fun p idx => MvPolynomial.aeval p (rankParamPoly m₁ m₂ m₃ r idx)

private lemma rankParamMap_eval {m₁ m₂ m₃ r : ℕ} (p : ParamIdx m₁ m₂ m₃ r → ℂ)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    rankParamMap m₁ m₂ m₃ r p (i, j, k) = ∑ t : Fin r,
      p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) := by
  simp [rankParamMap, rankParamPoly]

private lemma rankParamMap_contDiff (m₁ m₂ m₃ r : ℕ) :
    ContDiff ℂ 1 (rankParamMap m₁ m₂ m₃ r) := by
  rw [contDiff_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  refine ContDiff.sum fun t _ => ?_
  exact ((contDiff_apply ℂ (fun _ => ℂ) (Sum.inl (t, i))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inl (t, j))))).mul
    (contDiff_apply ℂ (fun _ => ℂ) (Sum.inr (Sum.inr (t, k))))

private def rankParamBase (m₁ m₂ m₃ r : ℕ) : ParamIdx m₁ m₂ m₃ r → ℂ := fun
  | Sum.inl (t, i) => (t.val + 1 : ℂ) ^ i.val
  | Sum.inr (Sum.inl (t, j)) => ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val
  | Sum.inr (Sum.inr (t, k)) => if t.val = k.val then 1 else 0

private noncomputable def rankParamDerivLin (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →ₗ[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) where
  toFun v idx :=
    let p₀ := rankParamBase m₁ m₂ m₃ r
    let ⟨i, j, k⟩ := idx
    ∑ t : Fin r,
      (v (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * v (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * v (Sum.inr (Sum.inr (t, k))))
  map_add' u v := by
    ext ⟨i, j, k⟩
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  map_smul' c v := by
    ext ⟨i, j, k⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

private noncomputable def rankParamDeriv (m₁ m₂ m₃ r : ℕ) :
    (ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] (TensorIdx m₁ m₂ m₃ → ℂ) :=
  (rankParamDerivLin m₁ m₂ m₃ r).toContinuousLinearMap

private lemma rankParam_hasFDerivAt (m₁ m₂ m₃ r : ℕ) :
    HasFDerivAt (rankParamMap m₁ m₂ m₃ r) (rankParamDeriv m₁ m₂ m₃ r) (rankParamBase m₁ m₂ m₃ r) := by
  let p₀ := rankParamBase m₁ m₂ m₃ r
  let D := rankParamDeriv m₁ m₂ m₃ r
  have hDeq : D = ContinuousLinearMap.pi
      (fun idx : TensorIdx m₁ m₂ m₃ => (ContinuousLinearMap.proj idx).comp D) := by
    ext v idx; rfl
  rw [show rankParamDeriv m₁ m₂ m₃ r = D from rfl, hDeq, hasFDerivAt_pi]
  rintro ⟨i, j, k⟩
  have hfun : (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => rankParamMap m₁ m₂ m₃ r p (i, j, k)) =
      fun p => ∑ t : Fin r,
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))) :=
    funext fun p => rankParamMap_eval p i j k
  rw [hfun]
  let Lterm : Fin r → ((ParamIdx m₁ m₂ m₃ r → ℂ) →L[ℂ] ℂ) := fun t =>
    (p₀ (Sum.inr (Sum.inr (t, k))) •
      (p₀ (Sum.inr (Sum.inl (t, j))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)) +
       p₀ (Sum.inl (t, i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))))) +
    (p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j)))) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))
  have hterm : ∀ t : Fin r,
      HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ =>
        p (Sum.inl (t, i)) * p (Sum.inr (Sum.inl (t, j))) * p (Sum.inr (Sum.inr (t, k))))
        (Lterm t) p₀ := by
    intro t
    have ha : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i)))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i))).hasFDerivAt
    have hb : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j)))).hasFDerivAt
    have hc : HasFDerivAt (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inr (t, k))))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))) p₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k)))).hasFDerivAt
    have habc := (ha.mul hb).mul hc
    have hL : Lterm t =
        (((fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inl (t, i))) *
          (fun p : ParamIdx m₁ m₂ m₃ r → ℂ => p (Sum.inr (Sum.inl (t, j))))) p₀ •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inr (t, k))) +
          p₀ (Sum.inr (Sum.inr (t, k))) •
            (p₀ (Sum.inl (t, i)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inr (Sum.inl (t, j))) +
            p₀ (Sum.inr (Sum.inl (t, j))) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ParamIdx m₁ m₂ m₃ r => ℂ) (Sum.inl (t, i)))) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [Lterm, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply]
      ring
    rw [hL]
    exact habc
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin r))) (fun t _ => hterm t)
  have hLeq : (ContinuousLinearMap.proj (i, j, k)).comp D = ∑ t : Fin r, Lterm t := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sum_apply,
      Lterm, add_apply, smul_apply, smul_eq_mul]
    change ∑ t : Fin r,
      (v (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * v (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
       p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j))) * v (Sum.inr (Sum.inr (t, k)))) = _
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hLeq]
  exact hsum

private lemma rankParamDeriv_surjective {m₁ m₂ m₃ r : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hm₃r : m₃ ≤ r) (hcrit : (m₁ - 1) * (m₂ - 1) < r) :
    Function.Surjective (rankParamDeriv m₁ m₂ m₃ r) := by
  let D := rankParamDeriv m₁ m₂ m₃ r
  let p₀ := rankParamBase m₁ m₂ m₃ r
  show Function.Surjective D.toLinearMap
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range D.toLinearMap)
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot] at hW
    exact hne (by simpa using hW.sup_eq_top)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let projW : (TensorIdx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] W :=
    Submodule.projectionOnto W (LinearMap.range D.toLinearMap) hW.symm
  have hprojW_D : ∀ v : ParamIdx m₁ m₂ m₃ r → ℂ, projW (D v) = 0 := fun v =>
    Submodule.projectionOnto_apply_right hW.symm ⟨D v, ⟨v, rfl⟩⟩
  have hprojW_w : projW w = ⟨w, hwW⟩ :=
    Submodule.projectionOnto_apply_left hW.symm ⟨w, hwW⟩
  have hne_pair : (⟨w, hwW⟩ : W) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let B := Module.Basis.ofVectorSpace ℂ W
  have hex_coord : ∃ idx, B.repr ⟨w, hwW⟩ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_pair (B.repr.injective (by ext idx; simp [hall idx]))
  obtain ⟨bidx, hbidx⟩ := hex_coord
  let ψ : W →ₗ[ℂ] ℂ := B.coord bidx
  have hψ : ψ ⟨w, hwW⟩ ≠ 0 := hbidx
  let φ : (TensorIdx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ := ψ.comp projW
  have hφ_w : φ w ≠ 0 := by simpa [φ, hprojW_w] using hψ
  have hφ_D : ∀ v : ParamIdx m₁ m₂ m₃ r → ℂ, φ (D v) = 0 := fun v => by simp [φ, hprojW_D v]
  let M : Fin m₃ → Fin m₁ → Fin m₂ → ℂ := fun s i j => φ (Pi.single (i, j, s) 1)
  have hφ_expand : ∀ y : TensorIdx m₁ m₂ m₃ → ℂ,
      φ y = ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ k : Fin m₃, M k i j * y (i, j, k) := by
    intro y
    have hy : y = ∑ p : TensorIdx m₁ m₂ m₃, y p • Pi.single p (1 : ℂ) := by
      ext p
      rw [Finset.sum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Pi.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd (Finset.mem_univ p) h
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp [M, mul_comm]
  have hM_zero : ∀ s i j, M s i j = 0 := by
    intro s
    let s' : Fin r := Fin.castLE hm₃r s
    have hcol : ∀ i : Fin m₁,
        ∑ j : Fin m₂, M s i j * ((s'.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0 := by
      intro i
      have h0 := hφ_D (Pi.single (Sum.inl (s', i)) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i' j k, D (Pi.single (Sum.inl (s', i)) 1) (i', j, k) =
          if i' = i ∧ k = s then ((s'.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val else 0 := by
        intro i' j k
        change ∑ t : Fin r,
          ((Pi.single (Sum.inl (s', i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inl (t, i')) *
            p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i')) *
            (Pi.single (Sum.inl (s', i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inl (t, j))) *
            p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i')) * p₀ (Sum.inr (Sum.inl (t, j))) *
            (Pi.single (Sum.inl (s', i)) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inr (t, k)))) = _
        rw [Finset.sum_eq_single s']
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, add_zero, Sum.inl.injEq, Prod.mk.injEq, true_and]
          by_cases hi : i' = i <;> by_cases hk : k = s <;>
            simp [hi, hk, s']
          intro h; exact absurd (Fin.ext h.symm) hk
        · intro t _ hts
          have h1 : (Sum.inl (t, i') : ParamIdx m₁ m₂ m₃ r) ≠ Sum.inl (s', i) := fun h => by
            cases h; exact hts rfl
          simp [Pi.single_eq_of_ne h1]
        · intro h; exact absurd (Finset.mem_univ s') h
      have hcalc : ∑ i' : Fin m₁, ∑ j : Fin m₂, ∑ k : Fin m₃,
          M k i' j * D (Pi.single (Sum.inl (s', i)) 1) (i', j, k) =
          ∑ j : Fin m₂, M s i j * ((s'.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val := by
        simp_rw [hDval]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro k _ hks; simp [hks]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      exact hcalc.symm.trans h0
    have hrow : ∀ j : Fin m₂,
        ∑ i : Fin m₁, M s i j * (s'.val + 1 : ℂ) ^ i.val = 0 := by
      intro j
      have h0 := hφ_D (Pi.single (Sum.inr (Sum.inl (s', j))) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i j' k, D (Pi.single (Sum.inr (Sum.inl (s', j))) 1) (i, j', k) =
          if j' = j ∧ k = s then (s'.val + 1 : ℂ) ^ i.val else 0 := by
        intro i j' k
        change ∑ t : Fin r,
          ((Pi.single (Sum.inr (Sum.inl (s', j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inl (t, i)) *
            p₀ (Sum.inr (Sum.inl (t, j'))) * p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i)) *
            (Pi.single (Sum.inr (Sum.inl (s', j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inl (t, j'))) *
            p₀ (Sum.inr (Sum.inr (t, k))) +
           p₀ (Sum.inl (t, i)) * p₀ (Sum.inr (Sum.inl (t, j'))) *
            (Pi.single (Sum.inr (Sum.inl (s', j))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inr (t, k)))) = _
        rw [Finset.sum_eq_single s']
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, add_zero, zero_add, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, true_and]
          by_cases hj : j' = j <;> by_cases hk : k = s <;>
            simp [hj, hk, s']
          intro h; exact absurd (Fin.ext h.symm) hk
        · intro t _ hts
          have h2 : (Sum.inr (Sum.inl (t, j')) : ParamIdx m₁ m₂ m₃ r) ≠ Sum.inr (Sum.inl (s', j)) := fun h => by
            cases h; exact hts rfl
          simp [Pi.single_eq_of_ne h2]
        · intro h; exact absurd (Finset.mem_univ s') h
      have hcalc : ∑ i : Fin m₁, ∑ j' : Fin m₂, ∑ k : Fin m₃,
          M k i j' * D (Pi.single (Sum.inr (Sum.inl (s', j))) 1) (i, j', k) =
          ∑ i : Fin m₁, M s i j * (s'.val + 1 : ℂ) ^ i.val := by
        simp_rw [hDval]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro k _ hks; simp [hks]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun k _ => by simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      exact hcalc.symm.trans h0
    have hpt : ∀ t : Fin r, ∑ i : Fin m₁, ∑ j : Fin m₂,
        M s i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val = 0 := by
      intro t
      have h0 := hφ_D (Pi.single (Sum.inr (Sum.inr (t, s))) 1)
      rw [hφ_expand] at h0
      have hDval : ∀ i j k, D (Pi.single (Sum.inr (Sum.inr (t, s))) 1) (i, j, k) =
          if k = s then (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val else 0 := by
        intro i j k
        change ∑ t' : Fin r,
          ((Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inl (t', i)) *
            p₀ (Sum.inr (Sum.inl (t', j))) * p₀ (Sum.inr (Sum.inr (t', k))) +
           p₀ (Sum.inl (t', i)) *
            (Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inl (t', j))) *
            p₀ (Sum.inr (Sum.inr (t', k))) +
           p₀ (Sum.inl (t', i)) * p₀ (Sum.inr (Sum.inl (t', j))) *
            (Pi.single (Sum.inr (Sum.inr (t, s))) (1 : ℂ) : ParamIdx m₁ m₂ m₃ r → ℂ) (Sum.inr (Sum.inr (t', k)))) = _
        rw [Finset.sum_eq_single t]
        · simp only [p₀, rankParamBase, Pi.single_apply, reduceCtorEq, ↓reduceIte,
            mul_zero, zero_mul, zero_add, Sum.inr.injEq, Prod.mk.injEq, true_and]
          by_cases hk : k = s <;> simp [hk]
        · intro t' _ ht'
          have h3 : (Sum.inr (Sum.inr (t', k)) : ParamIdx m₁ m₂ m₃ r) ≠ Sum.inr (Sum.inr (t, s)) := fun h => by
            cases h; exact ht' rfl
          simp [Pi.single_eq_of_ne h3]
        · intro h; exact absurd (Finset.mem_univ t) h
      have hcalc : ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ k : Fin m₃,
          M k i j * D (Pi.single (Sum.inr (Sum.inr (t, s))) 1) (i, j, k) =
          ∑ i : Fin m₁, ∑ j : Fin m₂,
            M s i j * (t.val + 1 : ℂ) ^ i.val * ((t.val + 1 : ℂ) ^ (m₁ - 1)) ^ j.val := by
        simp_rw [hDval]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single s]
        · simp [mul_assoc]
        · intro k _ hks; simp [hks]
        · intro h; exact absurd (Finset.mem_univ s) h
      exact hcalc.symm.trans h0
    exact bivariate_vanishing_lemma hm₁ hm₂ hcrit s' (M s) hcol hrow hpt
  apply hφ_w
  rw [hφ_expand]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => by rw [hM_zero k i j, zero_mul]

private lemma dense_open_cprank_le_of_gt_critical {m₁ m₂ m₃ r : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hm₃r : m₃ ≤ r) (hcrit : (m₁ - 1) * (m₂ - 1) < r) :
    ∃ U : Set (Holor ℂ [m₁, m₂, m₃]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  have hsurj : Function.Surjective
      (fderiv ℂ (rankParamMap m₁ m₂ m₃ r) (rankParamBase m₁ m₂ m₃ r)) := by
    rw [(rankParam_hasFDerivAt m₁ m₂ m₃ r).fderiv]
    exact rankParamDeriv_surjective hm₁ hm₂ hm₃r hcrit
  obtain ⟨V, hVopen, hVne, hVsub⟩ :=
    exists_nonempty_open_subset_range_of_surjective_fderiv (rankParamMap_contDiff m₁ m₂ m₃ r) hsurj
  obtain ⟨g, hg0, hg_sub⟩ :=
    exists_nonzero_poly_subset_range (rankParamPoly m₁ m₂ m₃ r) hVopen hVne hVsub
  obtain ⟨hUvec_open, hUvec_dense⟩ := dense_open_nonvanishing_mvPolynomial hg0
  let e := holor3Homeomorph m₁ m₂ m₃
  let Uvec : Set (TensorIdx m₁ m₂ m₃ → ℂ) := {y | MvPolynomial.aeval y g ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  obtain ⟨p, hp⟩ := hg_sub y hyU
  let term : Fin r → Holor ℂ [m₁, m₂, m₃] := fun t =>
    let a : Holor ℂ [m₁] := fun idx =>
      match idx with
      | ⟨[i], hi⟩ => p (Sum.inl (t, ⟨i, (List.forall₂_cons.mp hi).1⟩))
    let b : Holor ℂ [m₂] := fun idx =>
      match idx with
      | ⟨[j], hj⟩ => p (Sum.inr (Sum.inl (t, ⟨j, (List.forall₂_cons.mp hj).1⟩)))
    let c : Holor ℂ [m₃] := fun idx =>
      match idx with
      | ⟨[k], hk⟩ => p (Sum.inr (Sum.inr (t, ⟨k, (List.forall₂_cons.mp hk).1⟩)))
    Holor.mul a (Holor.mul b (Holor.mul c (fun _ => (1 : ℂ))))
  have hterm_r1 : ∀ t : Fin r, Holor.CPRankMax1 (term t) := fun _ =>
    Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _
      (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)))
  have hsum : e y = ∑ t : Fin r, term t := by
    funext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := (idx3Equiv m₁ m₂ m₃).surjective idx
    have hsum_apply : (∑ t : Fin r, term t) (idx3Equiv m₁ m₂ m₃ (i, j, k)) =
        ∑ t : Fin r, term t (idx3Equiv m₁ m₂ m₃ (i, j, k)) :=
      Finset.sum_apply _ _ _
    rw [hsum_apply]
    have hy_eq : e y (idx3Equiv m₁ m₂ m₃ (i, j, k)) = rankParamMap m₁ m₂ m₃ r p (i, j, k) := by
      rw [← hp]
      exact congrArg (rankParamMap m₁ m₂ m₃ r p) ((idx3Equiv m₁ m₂ m₃).left_inv (i, j, k))
    rw [hy_eq, rankParamMap_eval, show idx3Equiv m₁ m₂ m₃ (i, j, k) = mkIdx3 i j k from rfl]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [term, mkIdx3, Holor.mul, HolorIndex.take, HolorIndex.drop]
    ring
  have hmax : ∀ S : Finset (Fin r), Holor.CPRankMax S.card (∑ t ∈ S, term t) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty]
      exact Holor.CPRankMax.zero
    | insert t S ht ih =>
      rw [Finset.card_insert_of_notMem ht, Finset.sum_insert ht]
      exact Holor.CPRankMax.succ S.card (term t) (∑ x ∈ S, term x) (hterm_r1 t) ih
  have hspec : Holor.CPRankMax r (e y) := by
    rw [hsum]
    simpa [Fintype.card_fin] using hmax Finset.univ
  classical
  exact Nat.find_min' _ hspec

end CriticalUpper

namespace StrassenLower
/-! ## Part 2: Strassen's Commutator Rank Inequality & Dense Open Lower Bound -/

private def sliceMat {n : ℕ} (T : Holor ℂ [3, n, n]) (k : Fin 3) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => T (mkIdx3 k i j)

private lemma matrix_rank_eq_card_of_isUnit_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A.det) : A.rank = n := by
  have hsurj : Function.Surjective A.mulVecLin := by
    intro v
    refine ⟨A⁻¹.mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA,
      Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

private lemma matrix_rank_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by
      simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank ℂ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℂ (LinearMap.range A.mulVecLin) + Module.finrank ℂ (LinearMap.range B.mulVecLin)
  omega

private lemma matrix_rank_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : (A - B).rank ≤ A.rank + B.rank := by
  have hneg : (-B).rank = B.rank := by
    have hr : LinearMap.range (-B).mulVecLin = LinearMap.range B.mulVecLin := by
      ext v
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨-u, by simp [Matrix.mulVec_neg]⟩
      · rintro ⟨u, rfl⟩
        exact ⟨-u, by simp [Matrix.mulVec_neg]⟩
    dsimp only [Matrix.rank]
    rw [hr]
  rw [sub_eq_add_neg]
  exact (matrix_rank_add_le A (-B)).trans (by rw [hneg])

/-- Strassen's commutator rank bound (1983): if a `3 × n × n` complex tensor `T` has invertible
0-th slice `A₀` and `Holor.CPRankMax r T`, then
`rank (A₁ * A₀⁻¹ * A₂ - A₂ * A₀⁻¹ * A₁) + 2 * n ≤ 2 * r`. -/
private lemma strassen_commutator_rank_le {n r : ℕ} {T : Holor ℂ [3, n, n]}
    (hA₀ : IsUnit (sliceMat T 0).det) (hmax : Holor.CPRankMax r T) :
    (sliceMat T 1 * (sliceMat T 0)⁻¹ * sliceMat T 2 -
      sliceMat T 2 * (sliceMat T 0)⁻¹ * sliceMat T 1).rank + 2 * n ≤ 2 * r := by
  classical
  obtain ⟨a, b, c, habc⟩ := cprankMax_eq_sum_outer hmax
  let A₀ := sliceMat T 0
  let A₁ := sliceMat T 1
  let A₂ := sliceMat T 2
  let S := {t : Fin r // a t 0 ≠ 0}
  let Z := {t : Fin r // a t 0 = 0}
  have hcard : Fintype.card S + Fintype.card Z = r := by
    have h1 := Fintype.card_subtype_compl (fun t : Fin r => a t 0 = 0)
    have hle := Fintype.card_subtype_le (fun t : Fin r => a t 0 = 0)
    rw [Fintype.card_fin] at h1 hle
    have hS : Fintype.card S = Fintype.card {x : Fin r // ¬a x 0 = 0} := rfl
    have hZ : Fintype.card Z = Fintype.card {x : Fin r // a x 0 = 0} := rfl
    omega
  let Upos : Matrix (Fin n) S ℂ := fun i t => a t.1 0 * b t.1 i
  let Vpos : Matrix S (Fin n) ℂ := fun t j => c t.1 j
  let D₁ : Matrix S S ℂ := Matrix.diagonal fun t => a t.1 1 / a t.1 0
  let D₂ : Matrix S S ℂ := Matrix.diagonal fun t => a t.1 2 / a t.1 0
  let Uzero : Matrix (Fin n) Z ℂ := fun i t => b t.1 i
  let Vzero : Matrix Z (Fin n) ℂ := fun t j => c t.1 j
  let E₁ : Matrix Z Z ℂ := Matrix.diagonal fun t => a t.1 1
  let E₂ : Matrix Z Z ℂ := Matrix.diagonal fun t => a t.1 2
  have hsum_split : ∀ (f : Fin r → ℂ),
      (∑ t : Fin r, f t) = (∑ t : S, f t.1) + (∑ t : Z, f t.1) := by
    intro f
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
      (fun t => a t 0 ≠ 0) f).symm
    rw [h]
    congr 1
    · exact (Finset.sum_subtype (Finset.univ.filter fun t : Fin r => a t 0 ≠ 0)
        (fun x => by simp) f)
    · have hflt : Finset.univ.filter (fun t : Fin r => ¬a t 0 ≠ 0) =
          Finset.univ.filter (fun t : Fin r => a t 0 = 0) := by
        ext t; simp
      rw [hflt]
      exact (Finset.sum_subtype (Finset.univ.filter fun t : Fin r => a t 0 = 0)
        (fun x => by simp) f)
  have hA₀_eq : A₀ = Upos * Vpos := by
    ext i j
    change T (mkIdx3 0 i j) = ∑ t : S, Upos i t * Vpos t j
    rw [habc 0 i j, hsum_split]
    have hzero : ∑ t : Z, a t.1 0 * b t.1 i * c t.1 j = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [t.2, zero_mul, zero_mul]
    rw [hzero, add_zero]
  have hA_eq : ∀ (k : Fin 3) (D : Matrix S S ℂ) (E : Matrix Z Z ℂ),
      D = Matrix.diagonal (fun t : S => a t.1 k / a t.1 0) →
      E = Matrix.diagonal (fun t : Z => a t.1 k) →
      sliceMat T k = Upos * D * Vpos + Uzero * E * Vzero := by
    intro k D E hD hE
    ext i j
    change T (mkIdx3 k i j) = (Upos * D * Vpos) i j + (Uzero * E * Vzero) i j
    rw [habc k i j, hsum_split, hD, hE]
    congr 1
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_diagonal]
      dsimp only [Upos, Vpos]
      have ht : a t.1 0 ≠ 0 := t.2
      field_simp [ht]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_diagonal]
      dsimp only [Uzero, Vzero]
      ring
  have hA₁_eq : A₁ = Upos * D₁ * Vpos + Uzero * E₁ * Vzero := hA_eq 1 D₁ E₁ rfl rfl
  have hA₂_eq : A₂ = Upos * D₂ * Vpos + Uzero * E₂ * Vzero := hA_eq 2 D₂ E₂ rfl rfl
  let A₁p := Upos * D₁ * Vpos
  let A₁z := Uzero * E₁ * Vzero
  let A₂p := Upos * D₂ * Vpos
  let A₂z := Uzero * E₂ * Vzero
  have hC_split : A₁ * A₀⁻¹ * A₂ - A₂ * A₀⁻¹ * A₁ =
      (A₁p * A₀⁻¹ * A₂p - A₂p * A₀⁻¹ * A₁p) +
      (A₁z * A₀⁻¹ * A₂ - A₂z * A₀⁻¹ * A₁) +
      (A₁p * A₀⁻¹ * A₂z - A₂p * A₀⁻¹ * A₁z) := by
    have h1 : A₁ = A₁p + A₁z := hA₁_eq
    have h2 : A₂ = A₂p + A₂z := hA₂_eq
    conv_lhs => rw [h1, h2]
    conv_rhs => rw [h1, h2]
    noncomm_ring
  let M : Matrix S S ℂ := Vpos * A₀⁻¹ * Upos
  have hM_idem : M * M = M := by
    calc M * M = Vpos * A₀⁻¹ * (Upos * Vpos) * A₀⁻¹ * Upos := by
            simp only [M, Matrix.mul_assoc]
      _ = Vpos * A₀⁻¹ * A₀ * A₀⁻¹ * Upos := by rw [← hA₀_eq]
      _ = Vpos * (A₀⁻¹ * A₀) * A₀⁻¹ * Upos := by simp only [Matrix.mul_assoc]
      _ = Vpos * A₀⁻¹ * Upos := by rw [Matrix.nonsing_inv_mul A₀ hA₀, Matrix.mul_one]
  have hD_comm : D₁ * D₂ = D₂ * D₁ := by
    simp only [D₁, D₂, Matrix.diagonal_mul_diagonal]
    congr 1; funext t; ring
  have hTerm1_eq : A₁p * A₀⁻¹ * A₂p - A₂p * A₀⁻¹ * A₁p =
      Upos * (D₁ * (M - 1) * D₂ - D₂ * (M - 1) * D₁) * Vpos := by
    have hD_sub : D₁ * (M - 1) * D₂ - D₂ * (M - 1) * D₁ = D₁ * M * D₂ - D₂ * M * D₁ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [hD_comm]
      abel
    rw [hD_sub]
    simp only [A₁p, A₂p, M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hTerm2_eq : A₁z * A₀⁻¹ * A₂ - A₂z * A₀⁻¹ * A₁ =
      Uzero * (E₁ * Vzero * A₀⁻¹ * A₂ - E₂ * Vzero * A₀⁻¹ * A₁) := by
    simp only [A₁z, A₂z, Matrix.mul_sub, Matrix.mul_assoc]
  have hTerm3_eq : A₁p * A₀⁻¹ * A₂z - A₂p * A₀⁻¹ * A₁z =
      (A₁p * A₀⁻¹ * Uzero * E₂ - A₂p * A₀⁻¹ * Uzero * E₁) * Vzero := by
    simp only [A₂z, A₁z, Matrix.sub_mul, Matrix.mul_assoc]
  have hM_rank_ge : n ≤ M.rank := by
    have hUMV : Upos * M * Vpos = A₀ := by
      calc Upos * M * Vpos = (Upos * Vpos) * A₀⁻¹ * (Upos * Vpos) := by
              simp only [M, Matrix.mul_assoc]
        _ = A₀ * A₀⁻¹ * A₀ := by rw [← hA₀_eq]
        _ = A₀ := by rw [Matrix.mul_nonsing_inv A₀ hA₀, Matrix.one_mul]
    have h1 : A₀.rank = n := matrix_rank_eq_card_of_isUnit_det A₀ hA₀
    have h2 : A₀.rank ≤ (Upos * M).rank := by
      rw [← hUMV]; exact Matrix.rank_mul_le_left (Upos * M) Vpos
    have h3 : (Upos * M).rank ≤ M.rank := Matrix.rank_mul_le_right Upos M
    omega
  have hMsub_rank : (M - 1).rank + n ≤ Fintype.card S := by
    have hrange_le_ker : LinearMap.range M.mulVecLin ≤ LinearMap.ker (M - 1).mulVecLin := by
      rintro v ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
        hM_idem, sub_self, Matrix.zero_mulVec]
    have hle1 : M.rank ≤ Module.finrank ℂ (LinearMap.ker (M - 1).mulVecLin) :=
      Submodule.finrank_mono hrange_le_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker (M - 1).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    change (M - 1).rank + Module.finrank ℂ (LinearMap.ker (M - 1).mulVecLin) = Fintype.card S at hrn
    omega
  have hRank1 : (A₁p * A₀⁻¹ * A₂p - A₂p * A₀⁻¹ * A₁p).rank ≤ 2 * (M - 1).rank := by
    rw [hTerm1_eq]
    have h1 : (Upos * (D₁ * (M - 1) * D₂ - D₂ * (M - 1) * D₁) * Vpos).rank ≤
        (D₁ * (M - 1) * D₂ - D₂ * (M - 1) * D₁).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h2 : (D₁ * (M - 1) * D₂ - D₂ * (M - 1) * D₁).rank ≤
        (D₁ * (M - 1) * D₂).rank + (D₂ * (M - 1) * D₁).rank :=
      matrix_rank_sub_le _ _
    have h3 : (D₁ * (M - 1) * D₂).rank ≤ (M - 1).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have h4 : (D₂ * (M - 1) * D₁).rank ≤ (M - 1).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  have hRank2 : (A₁z * A₀⁻¹ * A₂ - A₂z * A₀⁻¹ * A₁).rank ≤ Fintype.card Z := by
    rw [hTerm2_eq]
    have h1 : (Uzero * (E₁ * Vzero * A₀⁻¹ * A₂ - E₂ * Vzero * A₀⁻¹ * A₁)).rank ≤ Uzero.rank :=
      Matrix.rank_mul_le_left Uzero _
    have h2 : Uzero.rank ≤ Fintype.card Z := by
      rw [Matrix.rank]
      exact (LinearMap.finrank_range_le Uzero.mulVecLin).trans (by rw [Module.finrank_fintype_fun_eq_card])
    exact h1.trans h2
  have hRank3 : (A₁p * A₀⁻¹ * A₂z - A₂p * A₀⁻¹ * A₁z).rank ≤ Fintype.card Z := by
    rw [hTerm3_eq]
    have h1 : ((A₁p * A₀⁻¹ * Uzero * E₂ - A₂p * A₀⁻¹ * Uzero * E₁) * Vzero).rank ≤ Vzero.rank :=
      Matrix.rank_mul_le_right _ Vzero
    have h2 : Vzero.rank ≤ Fintype.card Z := by
      rw [Matrix.rank]
      exact (Submodule.finrank_le (LinearMap.range Vzero.mulVecLin)).trans
        (by rw [Module.finrank_fintype_fun_eq_card])
    exact h1.trans h2
  have hC_rank : (A₁ * A₀⁻¹ * A₂ - A₂ * A₀⁻¹ * A₁).rank ≤
      (A₁p * A₀⁻¹ * A₂p - A₂p * A₀⁻¹ * A₁p).rank +
      (A₁z * A₀⁻¹ * A₂ - A₂z * A₀⁻¹ * A₁).rank +
      (A₁p * A₀⁻¹ * A₂z - A₂p * A₀⁻¹ * A₁z).rank := by
    rw [hC_split]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_right (matrix_rank_add_le _ _) _)
  change (A₁ * A₀⁻¹ * A₂ - A₂ * A₀⁻¹ * A₁).rank + 2 * n ≤ 2 * r
  omega

/-- Strassen's commutator polynomial `det(X₀) * det(X₁ * adj(X₀) * X₂ - X₂ * adj(X₀) * X₁)`
in the entries of a `3 × n × n` complex tensor. -/
private noncomputable def strassenPoly (n : ℕ) : MvPolynomial (TensorIdx 3 n n) ℂ :=
  let X₀ : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 3 n n) ℂ) :=
    fun i j => MvPolynomial.X (0, i, j)
  let X₁ : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 3 n n) ℂ) :=
    fun i j => MvPolynomial.X (1, i, j)
  let X₂ : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 3 n n) ℂ) :=
    fun i j => MvPolynomial.X (2, i, j)
  X₀.det * (X₁ * X₀.adjugate * X₂ - X₂ * X₀.adjugate * X₁).det

private lemma strassenPoly_eval {n : ℕ} (y : TensorIdx 3 n n → ℂ) :
    MvPolynomial.aeval y (strassenPoly n) =
      (Matrix.of fun i j : Fin n => y (0, i, j)).det *
      ((Matrix.of fun i j : Fin n => y (1, i, j)) *
        (Matrix.of fun i j : Fin n => y (0, i, j)).adjugate *
        (Matrix.of fun i j : Fin n => y (2, i, j)) -
       (Matrix.of fun i j : Fin n => y (2, i, j)) *
        (Matrix.of fun i j : Fin n => y (0, i, j)).adjugate *
        (Matrix.of fun i j : Fin n => y (1, i, j))).det := by
  let f : MvPolynomial (TensorIdx 3 n n) ℂ →+* ℂ := (MvPolynomial.aeval y).toRingHom
  let X₀ : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 3 n n) ℂ) :=
    fun i j => MvPolynomial.X (0, i, j)
  let X₁ : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 3 n n) ℂ) :=
    fun i j => MvPolynomial.X (1, i, j)
  let X₂ : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 3 n n) ℂ) :=
    fun i j => MvPolynomial.X (2, i, j)
  change f (X₀.det * (X₁ * X₀.adjugate * X₂ - X₂ * X₀.adjugate * X₁).det) = _
  rw [map_mul, RingHom.map_det, RingHom.map_det]
  have hmap : ∀ k : Fin 3,
      f.mapMatrix (fun i j : Fin n => MvPolynomial.X (k, i, j)) =
        Matrix.of (fun i j : Fin n => y (k, i, j)) := by
    intro k; ext i j
    change f (MvPolynomial.X (k, i, j)) = y (k, i, j)
    simp [f]
  have hsub : f.mapMatrix (X₁ * X₀.adjugate * X₂ - X₂ * X₀.adjugate * X₁) =
      f.mapMatrix X₁ * (f.mapMatrix X₀).adjugate * f.mapMatrix X₂ -
      f.mapMatrix X₂ * (f.mapMatrix X₀).adjugate * f.mapMatrix X₁ := by
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, RingHom.map_adjugate]
  rw [hsub, hmap 0, hmap 1, hmap 2]

private lemma strassenPoly_ne_zero {n : ℕ} (hn : 2 ≤ n) : strassenPoly n ≠ 0 := by
  intro h0
  let P : Matrix (Fin n) (Fin n) ℂ := fun i j => if j.val = (i.val + 1) % n then 1 else 0
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n => (i.val : ℂ)
  let y₀ : TensorIdx 3 n n → ℂ := fun
    | (0, i, j) => (1 : Matrix (Fin n) (Fin n) ℂ) i j
    | (1, i, j) => D i j
    | (2, i, j) => P i j
  have hev := congrArg (MvPolynomial.aeval y₀) h0
  rw [map_zero, strassenPoly_eval] at hev
  have hA0 : (Matrix.of fun i j : Fin n => y₀ (0, i, j)) = 1 := rfl
  have hA1 : (Matrix.of fun i j : Fin n => y₀ (1, i, j)) = D := rfl
  have hA2 : (Matrix.of fun i j : Fin n => y₀ (2, i, j)) = P := rfl
  rw [hA0, hA1, hA2, Matrix.det_one, one_mul, Matrix.adjugate_one, Matrix.mul_one,
    Matrix.mul_one] at hev
  let d : Fin n → ℂ := fun i => (i.val : ℂ) - (((i.val + 1) % n : ℕ) : ℂ)
  have hcomm : D * P - P * D = Matrix.diagonal d * P := by
    ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [D, d, P]
    by_cases hij : j.val = (i.val + 1) % n
    · rw [ite_eq_left hij, hij]; ring
    · rw [ite_eq_right hij]; ring
  rw [hcomm, Matrix.det_mul, Matrix.det_diagonal] at hev
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := by
    intro i
    dsimp only [d]
    rw [sub_ne_zero]
    intro heq
    have hnat : i.val = (i.val + 1) % n := Nat.cast_injective heq
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at hnat; omega
    · have hi' : i.val + 1 = n := by omega
      rw [hi', Nat.mod_self] at hnat; omega
  have hprod_ne : (∏ i : Fin n, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  have hP_orth : P * P.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let k : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single k]
    · rw [Matrix.transpose_apply]
      simp only [P, k, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i.val + 1) % n ≠ (j.val + 1) % n := by
          intro hmod
          apply hij
          apply Fin.ext
          by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod; omega
          · have hj' : j.val + 1 = n := by omega
            rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hmod; omega
          · have hi' : i.val + 1 = n := by omega
            rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hmod; omega
          · omega
        simp [hij, hne]
    · intro l _ hl
      have hne : l.val ≠ (i.val + 1) % n := fun h => hl (Fin.ext h)
      simp [P, hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hP_det_ne : P.det ≠ 0 := by
    intro hP0
    have h1 := congrArg Matrix.det hP_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hP0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_ne_zero hprod_ne hP_det_ne hev

/-- Dense open lower bound for `3 × (2p+1) × (2p+1)` complex tensors: on a dense open set,
every tensor has CP rank at least `3p + 2`. -/
private lemma dense_open_cprank_ge_three_odd {p : ℕ} (hp : 1 ≤ p) :
    ∃ U : Set (Holor ℂ [3, 2 * p + 1, 2 * p + 1]),
      IsOpen U ∧ Dense U ∧ ∀ T ∈ U, 3 * p + 2 ≤ T.cprank := by
  classical
  let n := 2 * p + 1
  have hn : 2 ≤ n := by omega
  obtain ⟨hUvec_open, hUvec_dense⟩ :=
    dense_open_nonvanishing_mvPolynomial (strassenPoly_ne_zero hn)
  let e := holor3Homeomorph 3 n n
  let Uvec : Set (TensorIdx 3 n n → ℂ) := {y | MvPolynomial.aeval y (strassenPoly n) ≠ 0}
  refine ⟨e '' Uvec, e.isOpenMap _ hUvec_open,
    e.surjective.denseRange.dense_image e.continuous hUvec_dense, ?_⟩
  rintro T ⟨y, hyU, rfl⟩
  have hev : MvPolynomial.aeval y (strassenPoly n) ≠ 0 := hyU
  rw [strassenPoly_eval] at hev
  have hslice_eq : ∀ k : Fin 3, sliceMat (e y) k = Matrix.of fun i j : Fin n => y (k, i, j) := by
    intro k; ext i j
    exact congrArg y ((idx3Equiv 3 n n).left_inv (k, i, j))
  rw [← hslice_eq 0, ← hslice_eq 1, ← hslice_eq 2] at hev
  set A₀ := sliceMat (e y) 0
  set A₁ := sliceMat (e y) 1
  set A₂ := sliceMat (e y) 2
  have hdet0 : A₀.det ≠ 0 := left_ne_zero_of_mul hev
  have hdetC_adj : (A₁ * A₀.adjugate * A₂ - A₂ * A₀.adjugate * A₁).det ≠ 0 :=
    right_ne_zero_of_mul hev
  have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hdet0
  have hadj : A₀.adjugate = A₀.det • A₀⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hA₀_unit, one_smul]
  have hC_smul : A₁ * A₀.adjugate * A₂ - A₂ * A₀.adjugate * A₁ =
      A₀.det • (A₁ * A₀⁻¹ * A₂ - A₂ * A₀⁻¹ * A₁) := by
    rw [hadj]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [hC_smul, Matrix.det_smul] at hdetC_adj
  have hdetC : (A₁ * A₀⁻¹ * A₂ - A₂ * A₀⁻¹ * A₁).det ≠ 0 := right_ne_zero_of_mul hdetC_adj
  have hC_rank : (A₁ * A₀⁻¹ * A₂ - A₂ * A₀⁻¹ * A₁).rank = n :=
    matrix_rank_eq_card_of_isUnit_det _ (isUnit_iff_ne_zero.mpr hdetC)
  have hspec : Holor.CPRankMax (e y).cprank (e y) :=
    Nat.find_spec (p := fun r => Holor.CPRankMax r (e y))
      ⟨[3, n, n].prod, Holor.cprankMax_upper_bound (e y)⟩
  have hstrassen := strassen_commutator_rank_le hA₀_unit hspec
  rw [hC_rank] at hstrassen
  omega


end StrassenLower

/-! ## Part 5: Explicit Block-Decomposed Base Point for `3 × 2p × 2p` at Rank `3p` -/

private def aVec (x : ℂ) : Fin 3 → Fin 3 → ℂ
  | 0, 0 => 1
  | 0, 1 => x
  | 0, 2 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => x
  | 2, 0 => x
  | 2, 1 => 0
  | 2, 2 => 1

private def bcVec : Fin 3 → Fin 2 → ℂ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 1 => 1

/-- Explicit base point for `3 × 2p × 2p` at rank `r = 3p`:
block `q ∈ Fin p` carries 3 rank-1 terms (`m ∈ Fin 3`) with slice weights
`aVec q m` and `2 × 2` block factors `bcVec m` supported in block `q`. -/
private def threeEvenBase (p : ℕ) : ParamIdx 3 (2 * p) (2 * p) (3 * p) → ℂ := fun
  | Sum.inl (t, k) => aVec ((t.val / 3 : ℕ) : ℂ) ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ k
  | Sum.inr (Sum.inl (t, j)) =>
      if j.val / 2 = t.val / 3 then bcVec ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩
        ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
      else 0
  | Sum.inr (Sum.inr (t, l)) =>
      if l.val / 2 = t.val / 3 then bcVec ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩
        ⟨l.val % 2, Nat.mod_lt _ (by omega)⟩
      else 0

/-- Diagonal `2 × 2` block vanishing: if `w : Fin 3 → Fin 2 → Fin 2 → ℂ` satisfies the
tangent-space orthogonality equations for block `x : ℕ`, then `w = 0`. -/
private lemma diag_block_zero (x : ℕ) (w : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hpt : ∀ (m k : Fin 3), ∑ i : Fin 2, ∑ j : Fin 2,
      w k i j * bcVec m i * bcVec m j = 0)
    (hrow : ∀ (m : Fin 3) (j : Fin 2), ∑ k : Fin 3, ∑ i : Fin 2,
      w k i j * aVec (x : ℂ) m k * bcVec m i = 0) :
    ∀ k i j, w k i j = 0 := by
  have h00 : ∀ k : Fin 3, w k 0 0 = 0 := by
    intro k
    have h := hpt 0 k
    simp [Fin.sum_univ_two, bcVec] at h
    exact h
  have h11 : ∀ k : Fin 3, w k 1 1 = 0 := by
    intro k
    have h := hpt 1 k
    simp [Fin.sum_univ_two, bcVec] at h
    exact h
  have hanti : ∀ k : Fin 3, w k 1 0 = -w k 0 1 := by
    intro k
    have h := hpt 2 k
    simp [Fin.sum_univ_two, bcVec, h00 k, h11 k] at h
    linear_combination h
  have hr01 : w 0 0 1 + (x : ℂ) * w 1 0 1 = 0 := by
    have h := hrow 0 1
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr10 : w 1 1 0 + (x : ℂ) * w 2 1 0 = 0 := by
    have h := hrow 1 0
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr21 : (x : ℂ) * (w 0 0 1 + w 0 1 1) + (w 2 0 1 + w 2 1 1) = 0 := by
    have h := hrow 2 1
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hpoly : ((x : ℂ) ^ 3 + 1) * w 2 0 1 = 0 := by
    linear_combination -(x : ℂ) * hr01 - (x : ℂ) ^ 2 * hr10 + hr21
      + (x : ℂ) ^ 2 * hanti 1 + (x : ℂ) ^ 3 * hanti 2 - (x : ℂ) * h11 0 - h11 2
  have hne : ((x : ℂ) ^ 3 + 1) ≠ 0 := by
    have hnat : x ^ 3 + 1 ≠ 0 := by positivity
    exact_mod_cast hnat
  have hw201 : w 2 0 1 = 0 := (mul_eq_zero.mp hpoly).resolve_left hne
  have hw101 : w 1 0 1 = 0 := by
    linear_combination -hr10 + hanti 1 + (x : ℂ) * hanti 2 - (x : ℂ) * hw201
  have hw001 : w 0 0 1 = 0 := by linear_combination hr01 - (x : ℂ) * hw101
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp
  · exact h00 0
  · exact hw001
  · rw [hanti 0, hw001, neg_zero]
  · exact h11 0
  · exact h00 1
  · exact hw101
  · rw [hanti 1, hw101, neg_zero]
  · exact h11 1
  · exact h00 2
  · exact hw201
  · rw [hanti 2, hw201, neg_zero]
  · exact h11 2

/-- Off-diagonal `2 × 2` block vanishing: for distinct blocks `x ≠ y`, the 6 row equations
from block `x` and 6 column equations from block `y` force all 12 entries of `w` to vanish. -/
private lemma offdiag_block_zero (x y : ℕ) (hxy : x ≠ y) (w : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hrow : ∀ (m : Fin 3) (j : Fin 2), ∑ k : Fin 3, ∑ i : Fin 2,
      w k i j * aVec (x : ℂ) m k * bcVec m i = 0)
    (hcol : ∀ (m : Fin 3) (i : Fin 2), ∑ k : Fin 3, ∑ j : Fin 2,
      w k i j * aVec (y : ℂ) m k * bcVec m j = 0) :
    ∀ k i j, w k i j = 0 := by
  have hr00 : w 0 0 0 + (x : ℂ) * w 1 0 0 = 0 := by
    have h := hrow 0 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr01 : w 0 0 1 + (x : ℂ) * w 1 0 1 = 0 := by
    have h := hrow 0 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr10 : w 1 1 0 + (x : ℂ) * w 2 1 0 = 0 := by
    have h := hrow 1 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr11 : w 1 1 1 + (x : ℂ) * w 2 1 1 = 0 := by
    have h := hrow 1 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr20 : (x : ℂ) * (w 0 0 0 + w 0 1 0) + (w 2 0 0 + w 2 1 0) = 0 := by
    have h := hrow 2 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hr21 : (x : ℂ) * (w 0 0 1 + w 0 1 1) + (w 2 0 1 + w 2 1 1) = 0 := by
    have h := hrow 2 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc00 : w 0 0 0 + (y : ℂ) * w 1 0 0 = 0 := by
    have h := hcol 0 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc01 : w 0 1 0 + (y : ℂ) * w 1 1 0 = 0 := by
    have h := hcol 0 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc10 : w 1 0 1 + (y : ℂ) * w 2 0 1 = 0 := by
    have h := hcol 1 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc11 : w 1 1 1 + (y : ℂ) * w 2 1 1 = 0 := by
    have h := hcol 1 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc20 : (y : ℂ) * (w 0 0 0 + w 0 0 1) + (w 2 0 0 + w 2 0 1) = 0 := by
    have h := hcol 2 0; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hc21 : (y : ℂ) * (w 0 1 0 + w 0 1 1) + (w 2 1 0 + w 2 1 1) = 0 := by
    have h := hcol 2 1; simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec] at h
    linear_combination h
  have hxyC : (x : ℂ) - (y : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact Nat.cast_injective.ne hxy
  have hxy3C : (x : ℂ) ^ 3 * (y : ℂ) ^ 3 - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hnat : x ^ 3 * y ^ 3 = 1 := by
      have hcast : ((x ^ 3 * y ^ 3 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using heq
      exact Nat.cast_injective hcast
    have hx3 : x ^ 3 = 1 := (mul_eq_one.mp hnat).1
    have hy3 : y ^ 3 = 1 := (mul_eq_one.mp hnat).2
    have hx1 : x = 1 := by
      have : x ^ 3 = 1 ^ 3 := by simpa using hx3
      exact Nat.pow_left_injective (by omega) this
    have hy1 : y = 1 := by
      have : y ^ 3 = 1 ^ 3 := by simpa using hy3
      exact Nat.pow_left_injective (by omega) this
    exact hxy (hx1.trans hy1.symm)
  have hw100 : w 1 0 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination hr00 - hc00 : ((x : ℂ) - y) * w 1 0 0 = 0)).resolve_left hxyC
  have hw000 : w 0 0 0 = 0 := by linear_combination hr00 - (x : ℂ) * hw100
  have hw211 : w 2 1 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hr11 - hc11 : ((x : ℂ) - y) * w 2 1 1 = 0)).resolve_left hxyC
  have hw111 : w 1 1 1 = 0 := by linear_combination hr11 - (x : ℂ) * hw211
  -- Eliminate w200 between hr20 and hc20, and w011 between hr21 and hc21
  have hrel1 : ((x : ℂ) * (y : ℂ) ^ 2 + 1) * w 2 0 1 - ((x : ℂ) ^ 2 * y + 1) * w 2 1 0 = 0 := by
    linear_combination hc20 - hr20 - (y : ℂ) * hr01 + (x : ℂ) * (y : ℂ) * hc10
      + (x : ℂ) * hc01 - (x : ℂ) * (y : ℂ) * hr10 + ((x : ℂ) - y) * hw000
  have hrel2 : (y : ℂ) * ((x : ℂ) ^ 2 * y + 1) * w 2 0 1 -
      (x : ℂ) * ((x : ℂ) * (y : ℂ) ^ 2 + 1) * w 2 1 0 = 0 := by
    linear_combination (y : ℂ) * hr21 - (x : ℂ) * hc21 - (x : ℂ) * (y : ℂ) * hr01
      + (x : ℂ) ^ 2 * (y : ℂ) * hc10 + (x : ℂ) * (y : ℂ) * hc01
      - (x : ℂ) * (y : ℂ) ^ 2 * hr10 + ((x : ℂ) - y) * hw211
  have hdet : ((x : ℂ) - y) * ((x : ℂ) ^ 3 * (y : ℂ) ^ 3 - 1) * w 2 1 0 = 0 := by
    linear_combination -(y : ℂ) * ((x : ℂ) ^ 2 * y + 1) * hrel1
      + ((x : ℂ) * (y : ℂ) ^ 2 + 1) * hrel2
  have hw210 : w 2 1 0 = 0 :=
    (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero hxyC hxy3C)
  have hpos : ((x : ℂ) * (y : ℂ) ^ 2 + 1) ≠ 0 := by
    have hnat : x * y ^ 2 + 1 ≠ 0 := by positivity
    exact_mod_cast hnat
  have hw201 : w 2 0 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hrel1 + ((x : ℂ) ^ 2 * y + 1) * hw210 :
      ((x : ℂ) * (y : ℂ) ^ 2 + 1) * w 2 0 1 = 0)).resolve_left hpos
  have hw101 : w 1 0 1 = 0 := by linear_combination hc10 - (y : ℂ) * hw201
  have hw001 : w 0 0 1 = 0 := by linear_combination hr01 - (x : ℂ) * hw101
  have hw110 : w 1 1 0 = 0 := by linear_combination hr10 - (x : ℂ) * hw210
  have hw010 : w 0 1 0 = 0 := by linear_combination hc01 - (y : ℂ) * hw110
  have hw200 : w 2 0 0 = 0 := by
    linear_combination hr20 - (x : ℂ) * hw000 - (x : ℂ) * hw010 - hw210
  have hw011 : w 0 1 1 = 0 := by
    have hmul : ((x : ℂ) - y) * w 0 1 1 = 0 := by
      linear_combination hr21 - hc21 - (x : ℂ) * hw001 + (y : ℂ) * hw010
        - hw201 + hw210
    exact (mul_eq_zero.mp hmul).resolve_left hxyC
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j
  · exact hw000
  · exact hw001
  · exact hw010
  · exact hw011
  · exact hw100
  · exact hw101
  · exact hw110
  · exact hw111
  · exact hw200
  · exact hw201
  · exact hw210
  · exact hw211

private lemma rankParamDeriv_threeEven_surjective (p : ℕ) :
    Function.Surjective (rankParamDeriv (threeEvenBase p)) := by
  let p₀ := threeEvenBase p
  let D := rankParamDeriv p₀
  let L := rankParamDerivLin p₀
  have hD_eq : (D : (ParamIdx 3 (2 * p) (2 * p) (3 * p) → ℂ) → (TensorIdx 3 (2 * p) (2 * p) → ℂ)) = L :=
    rfl
  rw [hD_eq, ← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hK
    exact hne (by simpa using hK.sup_eq_top)
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  let projK : (TensorIdx 3 (2 * p) (2 * p) → ℂ) →ₗ[ℂ] K :=
    Submodule.projectionOnto K (LinearMap.range L) hK.symm
  have hprojK_L : ∀ v, projK (L v) = 0 := fun v =>
    Submodule.projectionOnto_apply_right hK.symm ⟨L v, ⟨v, rfl⟩⟩
  have hprojK_w : projK w = ⟨w, hwK⟩ :=
    Submodule.projectionOnto_apply_left hK.symm ⟨w, hwK⟩
  have hne_pair : (⟨w, hwK⟩ : K) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let B := Module.Basis.ofVectorSpace ℂ K
  have hex_coord : ∃ idx, B.repr ⟨w, hwK⟩ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_pair (B.repr.injective (by ext idx; simp [hall idx]))
  obtain ⟨bidx, hbidx⟩ := hex_coord
  let ψ : K →ₗ[ℂ] ℂ := B.coord bidx
  have hψ : ψ ⟨w, hwK⟩ ≠ 0 := hbidx
  let φ : (TensorIdx 3 (2 * p) (2 * p) → ℂ) →ₗ[ℂ] ℂ := ψ.comp projK
  have hφ_w : φ w ≠ 0 := by simpa [φ, hprojK_w] using hψ
  have hφ_range : ∀ v, φ (L v) = 0 := fun v => by simp [φ, hprojK_L v]
  let W : Fin 3 → Fin (2 * p) → Fin (2 * p) → ℂ := fun k j l =>
    φ (Pi.single (k, j, l) 1)
  have hφ_expand : ∀ z : TensorIdx 3 (2 * p) (2 * p) → ℂ,
      φ z = ∑ k : Fin 3, ∑ j : Fin (2 * p), ∑ l : Fin (2 * p), W k j l * z (k, j, l) := by
    intro z
    have hz : z = ∑ idx : TensorIdx 3 (2 * p) (2 * p), z idx • Pi.single idx (1 : ℂ) := by
      ext idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro idx' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ idx) h
    conv_lhs => rw [hz]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  -- Helper index constructors for block `q : Fin p`
  let mkT : Fin p → Fin 3 → Fin (3 * p) := fun q m =>
    ⟨3 * q.val + m.val, by omega⟩
  let mkB : Fin p → Fin 2 → Fin (2 * p) := fun q i =>
    ⟨2 * q.val + i.val, by omega⟩
  have hT_div : ∀ (q : Fin p) (m : Fin 3), (mkT q m).val / 3 = q.val := by
    intro q m; dsimp [mkT]; omega
  have hT_mod : ∀ (q : Fin p) (m : Fin 3), (mkT q m).val % 3 = m.val := by
    intro q m; dsimp [mkT]; omega
  have hB_div : ∀ (q : Fin p) (i : Fin 2), (mkB q i).val / 2 = q.val := by
    intro q i; dsimp [mkB]; omega
  have hB_mod : ∀ (q : Fin p) (i : Fin 2), (mkB q i).val % 2 = i.val := by
    intro q i; dsimp [mkB]; omega
  -- Evaluate `p₀` at `mkT q m` and `mkB r i`
  have hp₀_a : ∀ (q : Fin p) (m k : Fin 3),
      p₀ (Sum.inl (mkT q m, k)) = aVec (q.val : ℂ) m k := by
    intro q m k
    dsimp [p₀, threeEvenBase]
    rw [hT_div q m]
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    rw [hm]
  have hp₀_b : ∀ (q r : Fin p) (m : Fin 3) (i : Fin 2),
      p₀ (Sum.inr (Sum.inl (mkT q m, mkB r i))) = if r = q then bcVec m i else 0 := by
    intro q r m i
    dsimp [p₀, threeEvenBase]
    rw [hB_div r i, hT_div q m]
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    have hi : (⟨(mkB r i).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = i :=
      Fin.ext (hB_mod r i)
    rw [hm, hi]
    by_cases hrq : r = q
    · subst hrq; simp
    · have hval : r.val ≠ q.val := fun h => hrq (Fin.ext h)
      simp [hrq, hval]
  have hp₀_c : ∀ (q s : Fin p) (m : Fin 3) (j : Fin 2),
      p₀ (Sum.inr (Sum.inr (mkT q m, mkB s j))) = if s = q then bcVec m j else 0 := by
    intro q s m j
    dsimp [p₀, threeEvenBase]
    rw [hB_div s j, hT_div q m]
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    have hj : (⟨(mkB s j).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = j :=
      Fin.ext (hB_mod s j)
    rw [hm, hj]
    by_cases hsq : s = q
    · subst hsq; simp
    · have hval : s.val ≠ q.val := fun h => hsq (Fin.ext h)
      simp [hsq, hval]
  -- Reindexing sums over `Fin (2 * p)` as sums over `Fin p × Fin 2`
  let blockEquiv : Fin p × Fin 2 ≃ Fin (2 * p) :=
    { toFun := fun ⟨q, i⟩ => mkB q i
      invFun := fun j => ⟨⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩⟩
      left_inv := fun ⟨q, i⟩ => by ext <;> [exact hB_div q i; exact hB_mod q i]
      right_inv := fun j => Fin.ext (by dsimp [mkB]; omega) }
  -- Extract the 3 families of orthogonality equations on each `2 × 2` block `(r, s)`
  have hpt_eq : ∀ (q : Fin p) (m k : Fin 3),
      ∑ i : Fin 2, ∑ j : Fin 2, W k (mkB q i) (mkB q j) * bcVec m i * bcVec m j = 0 := by
    intro q m k
    have h0 := hφ_range (Pi.single (Sum.inl (mkT q m, k)) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k' : Fin 3) (j l : Fin (2 * p)),
        L (Pi.single (Sum.inl (mkT q m, k)) 1) (k', j, l) =
          if k' = k then
            p₀ (Sum.inr (Sum.inl (mkT q m, j))) * p₀ (Sum.inr (Sum.inr (mkT q m, l)))
          else 0 := by
      intro k' j l
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (mkT q m)]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
          Sum.inl.injEq, Prod.mk.injEq, true_and]
        by_cases hk : k = k'
        · subst hk; simp
        · have hk' : k' ≠ k := fun h => hk h.symm
          simp [hk']
      · intro t' _ ht'
        have h1 : (Sum.inl (t', k') : ParamIdx 3 (2 * p) (2 * p) (3 * p)) ≠
            Sum.inl (mkT q m, k) := fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h1]
      · intro h; exact absurd (Finset.mem_univ (mkT q m)) h
    simp_rw [hLval] at h0
    rw [Finset.sum_eq_single k] at h0
    · simp only [↓reduceIte] at h0
      rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type] at h0
      have h0' : ∑ r : Fin p, ∑ i : Fin 2, ∑ s : Fin p, ∑ j : Fin 2,
          W k (mkB r i) (mkB s j) *
            (p₀ (Sum.inr (Sum.inl (mkT q m, mkB r i))) *
             p₀ (Sum.inr (Sum.inr (mkT q m, mkB s j)))) = 0 := by
        convert h0 using 2 with r
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type]
        rfl
      rw [Finset.sum_eq_single q] at h0'
      · refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h0'
        rw [Finset.sum_eq_single q]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hp₀_b q q m i, hp₀_c q q m j]
          simp [mul_assoc]
        · intro s _ hsq
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hp₀_c q s m j, ite_eq_right hsq, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro r _ hrq
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ =>
          Finset.sum_eq_zero fun j _ => ?_
        rw [hp₀_b q r m i, ite_eq_right hrq, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hk']
    · intro h; exact absurd (Finset.mem_univ k) h
  have hrow_eq : ∀ (r s : Fin p) (m : Fin 3) (j : Fin 2),
      ∑ k : Fin 3, ∑ i : Fin 2,
        W k (mkB r i) (mkB s j) * aVec (r.val : ℂ) m k * bcVec m i = 0 := by
    intro r s m j
    have h0 := hφ_range (Pi.single (Sum.inr (Sum.inr (mkT r m, mkB s j))) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k : Fin 3) (j' l' : Fin (2 * p)),
        L (Pi.single (Sum.inr (Sum.inr (mkT r m, mkB s j))) 1) (k, j', l') =
          if l' = mkB s j then
            p₀ (Sum.inl (mkT r m, k)) * p₀ (Sum.inr (Sum.inl (mkT r m, j')))
          else 0 := by
      intro k j' l'
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (mkT r m)]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, zero_add,
          Sum.inr.injEq, Prod.mk.injEq, true_and]
        by_cases hl : mkB s j = l'
        · subst hl; simp
        · have hl' : l' ≠ mkB s j := fun h => hl h.symm
          simp [hl']
      · intro t' _ ht'
        have h3 : (Sum.inr (Sum.inr (t', l')) : ParamIdx 3 (2 * p) (2 * p) (3 * p)) ≠
            Sum.inr (Sum.inr (mkT r m, mkB s j)) := fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h3]
      · intro h; exact absurd (Finset.mem_univ (mkT r m)) h
    simp_rw [hLval] at h0
    have h0' : ∑ k : Fin 3, ∑ r' : Fin p, ∑ i : Fin 2,
        W k (mkB r' i) (mkB s j) *
          (p₀ (Sum.inl (mkT r m, k)) * p₀ (Sum.inr (Sum.inl (mkT r m, mkB r' i)))) = 0 := by
      have hstep : ∑ k : Fin 3, ∑ j' : Fin (2 * p),
          W k j' (mkB s j) *
            (p₀ (Sum.inl (mkT r m, k)) * p₀ (Sum.inr (Sum.inl (mkT r m, j')))) = 0 := by
        refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j' _ => ?_).symm.trans h0
        rw [Finset.sum_eq_single (mkB s j)]
        · simp
        · intro l' _ hl'; simp [hl']
        · intro h; exact absurd (Finset.mem_univ (mkB s j)) h
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hstep
      rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type]
      rfl
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0'
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp₀_a r m k, hp₀_b r r m i]
      simp [mul_assoc]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hp₀_b r r' m i, ite_eq_right hr', mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hcol_eq : ∀ (r s : Fin p) (m : Fin 3) (i : Fin 2),
      ∑ k : Fin 3, ∑ j : Fin 2,
        W k (mkB r i) (mkB s j) * aVec (s.val : ℂ) m k * bcVec m j = 0 := by
    intro r s m i
    have h0 := hφ_range (Pi.single (Sum.inr (Sum.inl (mkT s m, mkB r i))) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k : Fin 3) (j' l' : Fin (2 * p)),
        L (Pi.single (Sum.inr (Sum.inl (mkT s m, mkB r i))) 1) (k, j', l') =
          if j' = mkB r i then
            p₀ (Sum.inl (mkT s m, k)) * p₀ (Sum.inr (Sum.inr (mkT s m, l')))
          else 0 := by
      intro k j' l'
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (mkT s m)]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, zero_add,
          add_zero, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
        by_cases hj : mkB r i = j'
        · subst hj; simp
        · have hj' : j' ≠ mkB r i := fun h => hj h.symm
          simp [hj']
      · intro t' _ ht'
        have h2 : (Sum.inr (Sum.inl (t', j')) : ParamIdx 3 (2 * p) (2 * p) (3 * p)) ≠
            Sum.inr (Sum.inl (mkT s m, mkB r i)) := fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h2]
      · intro h; exact absurd (Finset.mem_univ (mkT s m)) h
    simp_rw [hLval] at h0
    have h0' : ∑ k : Fin 3, ∑ s' : Fin p, ∑ j : Fin 2,
        W k (mkB r i) (mkB s' j) *
          (p₀ (Sum.inl (mkT s m, k)) * p₀ (Sum.inr (Sum.inr (mkT s m, mkB s' j)))) = 0 := by
      have hstep : ∑ k : Fin 3, ∑ l' : Fin (2 * p),
          W k (mkB r i) l' *
            (p₀ (Sum.inl (mkT s m, k)) * p₀ (Sum.inr (Sum.inr (mkT s m, l')))) = 0 := by
        refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0
        rw [Finset.sum_eq_single (mkB r i)]
        · refine Finset.sum_congr rfl fun l' _ => by simp
        · intro j' _ hj'
          exact Finset.sum_eq_zero fun l' _ => by simp [hj']
        · intro h; exact absurd (Finset.mem_univ (mkB r i)) h
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hstep
      rw [← Equiv.sum_comp blockEquiv, Fintype.sum_prod_type]
      rfl
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0'
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hp₀_a s m k, hp₀_c s s m j]
      simp [mul_assoc]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hp₀_c s s' m j, ite_eq_right hs', mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ s) h
  -- Conclude `W = 0` block by block
  have hW_zero : ∀ k j l, W k j l = 0 := by
    intro k j l
    obtain ⟨⟨r, i⟩, rfl⟩ := blockEquiv.surjective j
    obtain ⟨⟨s, j'⟩, rfl⟩ := blockEquiv.surjective l
    let wblk : Fin 3 → Fin 2 → Fin 2 → ℂ := fun k' i' j'' => W k' (mkB r i') (mkB s j'')
    by_cases hrs : r = s
    · subst hrs
      exact diag_block_zero r.val wblk (hpt_eq r) (hrow_eq r r) k i j'
    · have hne_val : r.val ≠ s.val := fun h => hrs (Fin.ext h)
      exact offdiag_block_zero r.val s.val hne_val wblk (hrow_eq r s) (hcol_eq r s) k i j'
  apply hφ_w
  rw [hφ_expand]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun l _ => by rw [hW_zero k j l, zero_mul]


/-- Explicit base point for `3 × (2p+1) × (2p+1)` at rank `r = 3p + 2`:
- For `q ∈ Fin p` and `m ∈ Fin 3`, term `3q + m` has slice weight `aVec (q + 1) m` and
  `2 × 2` block factors `bcVec m` supported on `{2q, 2q + 1}`.
- The last two terms `3p` and `3p + 1` sit at the corner `(2p, 2p)` with slice weights
  `(1, 0, 0)` and `(0, 1, 0)` respectively. -/
private def threeOddBase (p : ℕ) : ParamIdx 3 (2 * p + 1) (2 * p + 1) (3 * p + 2) → ℂ := fun
  | Sum.inl (t, k) =>
      if t.val < 3 * p then
        aVec ((t.val / 3 + 1 : ℕ) : ℂ) ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ k
      else if t.val = 3 * p then
        if k = 0 then 1 else 0
      else
        if k = 1 then 1 else 0
  | Sum.inr (Sum.inl (t, j)) =>
      if t.val < 3 * p then
        if j.val < 2 * p ∧ j.val / 2 = t.val / 3 then
          bcVec ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
        else 0
      else
        if j.val = 2 * p then 1 else 0
  | Sum.inr (Sum.inr (t, l)) =>
      if t.val < 3 * p then
        if l.val < 2 * p ∧ l.val / 2 = t.val / 3 then
          bcVec ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨l.val % 2, Nat.mod_lt _ (by omega)⟩
        else 0
      else
        if l.val = 2 * p then 1 else 0

private lemma rankParamDeriv_threeOdd_surjective (p : ℕ) :
    Function.Surjective (rankParamDeriv (threeOddBase p)) := by
  let n := 2 * p + 1
  let r := 3 * p + 2
  let p₀ := threeOddBase p
  let D := rankParamDeriv p₀
  let L := rankParamDerivLin p₀
  have hD_eq : (D : (ParamIdx 3 n n r → ℂ) → (TensorIdx 3 n n → ℂ)) = L := rfl
  rw [hD_eq, ← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hK
    exact hne (by simpa using hK.sup_eq_top)
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  let projK : (TensorIdx 3 n n → ℂ) →ₗ[ℂ] K :=
    Submodule.projectionOnto K (LinearMap.range L) hK.symm
  have hprojK_L : ∀ v, projK (L v) = 0 := fun v =>
    Submodule.projectionOnto_apply_right hK.symm ⟨L v, ⟨v, rfl⟩⟩
  have hprojK_w : projK w = ⟨w, hwK⟩ :=
    Submodule.projectionOnto_apply_left hK.symm ⟨w, hwK⟩
  have hne_pair : (⟨w, hwK⟩ : K) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let B := Module.Basis.ofVectorSpace ℂ K
  have hex_coord : ∃ idx, B.repr ⟨w, hwK⟩ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_pair (B.repr.injective (by ext idx; simp [hall idx]))
  obtain ⟨bidx, hbidx⟩ := hex_coord
  let ψ : K →ₗ[ℂ] ℂ := B.coord bidx
  have hψ : ψ ⟨w, hwK⟩ ≠ 0 := hbidx
  let φ : (TensorIdx 3 n n → ℂ) →ₗ[ℂ] ℂ := ψ.comp projK
  have hφ_w : φ w ≠ 0 := by simpa [φ, hprojK_w] using hψ
  have hφ_range : ∀ v, φ (L v) = 0 := fun v => by simp [φ, hprojK_L v]
  let W : Fin 3 → Fin n → Fin n → ℂ := fun k j l => φ (Pi.single (k, j, l) 1)
  have hφ_expand : ∀ z : TensorIdx 3 n n → ℂ,
      φ z = ∑ k : Fin 3, ∑ j : Fin n, ∑ l : Fin n, W k j l * z (k, j, l) := by
    intro z
    have hz : z = ∑ idx : TensorIdx 3 n n, z idx • Pi.single idx (1 : ℂ) := by
      ext idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro idx' _ hne'; simp [hne'.symm]
      · intro h; exact absurd (Finset.mem_univ idx) h
    conv_lhs => rw [hz]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  -- Index constructors for `p` blocks of size 2 plus the corner index `last = 2p`
  let mkT : Fin p → Fin 3 → Fin r := fun q m => ⟨3 * q.val + m.val, by omega⟩
  let tC0 : Fin r := ⟨3 * p, by omega⟩
  let tC1 : Fin r := ⟨3 * p + 1, by omega⟩
  let mkB : Fin p → Fin 2 → Fin n := fun q i => ⟨2 * q.val + i.val, by omega⟩
  let last : Fin n := ⟨2 * p, by omega⟩
  have hT_lt : ∀ (q : Fin p) (m : Fin 3), (mkT q m).val < 3 * p := by
    intro q m; dsimp [mkT]; omega
  have hT_div : ∀ (q : Fin p) (m : Fin 3), (mkT q m).val / 3 = q.val := by
    intro q m; dsimp [mkT]; omega
  have hT_mod : ∀ (q : Fin p) (m : Fin 3), (mkT q m).val % 3 = m.val := by
    intro q m; dsimp [mkT]; omega
  have hB_lt : ∀ (q : Fin p) (i : Fin 2), (mkB q i).val < 2 * p := by
    intro q i; dsimp [mkB]; omega
  have hB_div : ∀ (q : Fin p) (i : Fin 2), (mkB q i).val / 2 = q.val := by
    intro q i; dsimp [mkB]; omega
  have hB_mod : ∀ (q : Fin p) (i : Fin 2), (mkB q i).val % 2 = i.val := by
    intro q i; dsimp [mkB]; omega
  -- Evaluate `p₀` at block terms and corner terms
  have hp₀_a : ∀ (q : Fin p) (m k : Fin 3),
      p₀ (Sum.inl (mkT q m, k)) = aVec ((q.val + 1 : ℕ) : ℂ) m k := by
    intro q m k
    dsimp [p₀, threeOddBase]
    rw [ite_eq_left (hT_lt q m), hT_div q m]
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    rw [hm]
  have hp₀_b : ∀ (q q' : Fin p) (m : Fin 3) (i : Fin 2),
      p₀ (Sum.inr (Sum.inl (mkT q m, mkB q' i))) = if q' = q then bcVec m i else 0 := by
    intro q q' m i
    dsimp [p₀, threeOddBase]
    rw [ite_eq_left (hT_lt q m), hB_div q' i, hT_div q m]
    have hlt := hB_lt q' i
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    have hi : (⟨(mkB q' i).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = i :=
      Fin.ext (hB_mod q' i)
    rw [hm, hi]
    by_cases hqq : q' = q
    · subst hqq; simp [hlt]
    · have hval : q'.val ≠ q.val := fun h => hqq (Fin.ext h)
      simp [hqq, hval]
  have hp₀_c : ∀ (q q' : Fin p) (m : Fin 3) (j : Fin 2),
      p₀ (Sum.inr (Sum.inr (mkT q m, mkB q' j))) = if q' = q then bcVec m j else 0 := by
    intro q q' m j
    dsimp [p₀, threeOddBase]
    rw [ite_eq_left (hT_lt q m), hB_div q' j, hT_div q m]
    have hlt := hB_lt q' j
    have hm : (⟨(mkT q m).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = m :=
      Fin.ext (hT_mod q m)
    have hj : (⟨(mkB q' j).val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = j :=
      Fin.ext (hB_mod q' j)
    rw [hm, hj]
    by_cases hqq : q' = q
    · subst hqq; simp [hlt]
    · have hval : q'.val ≠ q.val := fun h => hqq (Fin.ext h)
      simp [hqq, hval]
  have hp₀_b_last : ∀ (q : Fin p) (m : Fin 3),
      p₀ (Sum.inr (Sum.inl (mkT q m, last))) = 0 := by
    intro q m
    dsimp [p₀, threeOddBase, last]
    rw [ite_eq_left (hT_lt q m)]
    simp
  have hp₀_c_last : ∀ (q : Fin p) (m : Fin 3),
      p₀ (Sum.inr (Sum.inr (mkT q m, last))) = 0 := by
    intro q m
    dsimp [p₀, threeOddBase, last]
    rw [ite_eq_left (hT_lt q m)]
    simp
  have hp₀_a_C0 : ∀ k : Fin 3, p₀ (Sum.inl (tC0, k)) = if k = 0 then 1 else 0 := by
    intro k; dsimp [p₀, threeOddBase, tC0]; simp
  have hp₀_a_C1 : ∀ k : Fin 3, p₀ (Sum.inl (tC1, k)) = if k = 1 then 1 else 0 := by
    intro k; dsimp [p₀, threeOddBase, tC1]; simp
  have hp₀_b_C0 : ∀ j : Fin n, p₀ (Sum.inr (Sum.inl (tC0, j))) = if j = last then 1 else 0 := by
    intro j; dsimp [p₀, threeOddBase, tC0, last]
    by_cases hj : j.val = 2 * p
    · have : j = ⟨2 * p, by omega⟩ := Fin.ext hj
      simp [this]
    · have : j ≠ ⟨2 * p, by omega⟩ := fun h => hj (congrArg Fin.val h)
      simp [hj, this]
  have hp₀_c_C0 : ∀ l : Fin n, p₀ (Sum.inr (Sum.inr (tC0, l))) = if l = last then 1 else 0 := by
    intro l; dsimp [p₀, threeOddBase, tC0, last]
    by_cases hl : l.val = 2 * p
    · have : l = ⟨2 * p, by omega⟩ := Fin.ext hl
      simp [this]
    · have : l ≠ ⟨2 * p, by omega⟩ := fun h => hl (congrArg Fin.val h)
      simp [hl, this]
  have hp₀_b_C1 : ∀ j : Fin n, p₀ (Sum.inr (Sum.inl (tC1, j))) = if j = last then 1 else 0 := by
    intro j; dsimp [p₀, threeOddBase, tC1, last]
    by_cases hj : j.val = 2 * p
    · have : j = ⟨2 * p, by omega⟩ := Fin.ext hj
      simp [this]
    · have : j ≠ ⟨2 * p, by omega⟩ := fun h => hj (congrArg Fin.val h)
      simp [hj, this]
  have hp₀_c_C1 : ∀ l : Fin n, p₀ (Sum.inr (Sum.inr (tC1, l))) = if l = last then 1 else 0 := by
    intro l; dsimp [p₀, threeOddBase, tC1, last]
    by_cases hl : l.val = 2 * p
    · have : l = ⟨2 * p, by omega⟩ := Fin.ext hl
      simp [this]
    · have : l ≠ ⟨2 * p, by omega⟩ := fun h => hl (congrArg Fin.val h)
      simp [hl, this]
  -- Equivalence `Option (Fin p × Fin 2) ≃ Fin (2 * p + 1)`
  let idxEquiv : Option (Fin p × Fin 2) ≃ Fin n :=
    { toFun := fun
        | none => last
        | some (q, i) => mkB q i
      invFun := fun j =>
        if hj : j.val < 2 * p then
          some (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩)
        else none
      left_inv := fun
        | none => by dsimp [last]; simp
        | some (q, i) => by
            dsimp
            rw [dite_eq_left (hB_lt q i)]
            congr 1; ext <;> [exact hB_div q i; exact hB_mod q i]
      right_inv := fun j => by
        by_cases hj : j.val < 2 * p
        · simp only [hj, ↓reduceDIte]
          exact Fin.ext (by dsimp [mkB]; omega)
        · simp only [hj, ↓reduceDIte]
          exact Fin.ext (by dsimp [last]; omega) }
  have hsum_odd : ∀ (f : Fin n → ℂ),
      (∑ j : Fin n, f j) = f last + ∑ q : Fin p, ∑ i : Fin 2, f (mkB q i) := by
    intro f
    rw [← Equiv.sum_comp idxEquiv, Fintype.sum_option, Fintype.sum_prod_type]
    rfl
  -- Generic orthogonality extractions from `hφ_range`
  have horth_a : ∀ (t : Fin r) (k : Fin 3),
      ∑ j : Fin n, ∑ l : Fin n,
        W k j l * (p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, l)))) = 0 := by
    intro t k
    have h0 := hφ_range (Pi.single (Sum.inl (t, k)) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k' : Fin 3) (j l : Fin n),
        L (Pi.single (Sum.inl (t, k)) 1) (k', j, l) =
          if k' = k then p₀ (Sum.inr (Sum.inl (t, j))) * p₀ (Sum.inr (Sum.inr (t, l))) else 0 := by
      intro k' j l
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single t]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
          Sum.inl.injEq, Prod.mk.injEq, true_and]
        by_cases hk : k = k'
        · subst hk; simp
        · have hk' : k' ≠ k := fun h => hk h.symm
          simp [hk']
      · intro t' _ ht'
        have h1 : (Sum.inl (t', k') : ParamIdx 3 n n r) ≠ Sum.inl (t, k) :=
          fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h1]
      · intro h; exact absurd (Finset.mem_univ t) h
    simp_rw [hLval] at h0
    rw [Finset.sum_eq_single k] at h0
    · simpa using h0
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hk']
    · intro h; exact absurd (Finset.mem_univ k) h
  have horth_c : ∀ (t : Fin r) (l : Fin n),
      ∑ k : Fin 3, ∑ j : Fin n,
        W k j l * (p₀ (Sum.inl (t, k)) * p₀ (Sum.inr (Sum.inl (t, j)))) = 0 := by
    intro t l
    have h0 := hφ_range (Pi.single (Sum.inr (Sum.inr (t, l))) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k : Fin 3) (j' l' : Fin n),
        L (Pi.single (Sum.inr (Sum.inr (t, l))) 1) (k, j', l') =
          if l' = l then p₀ (Sum.inl (t, k)) * p₀ (Sum.inr (Sum.inl (t, j'))) else 0 := by
      intro k j' l'
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single t]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, zero_add,
          Sum.inr.injEq, Prod.mk.injEq, true_and]
        by_cases hl : l = l'
        · subst hl; simp
        · have hl' : l' ≠ l := fun h => hl h.symm
          simp [hl']
      · intro t' _ ht'
        have h3 : (Sum.inr (Sum.inr (t', l')) : ParamIdx 3 n n r) ≠ Sum.inr (Sum.inr (t, l)) :=
          fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h3]
      · intro h; exact absurd (Finset.mem_univ t) h
    simp_rw [hLval] at h0
    refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j' _ => ?_).symm.trans h0
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'; simp [hl']
    · intro h; exact absurd (Finset.mem_univ l) h
  have horth_b : ∀ (t : Fin r) (j : Fin n),
      ∑ k : Fin 3, ∑ l : Fin n,
        W k j l * (p₀ (Sum.inl (t, k)) * p₀ (Sum.inr (Sum.inr (t, l)))) = 0 := by
    intro t j
    have h0 := hφ_range (Pi.single (Sum.inr (Sum.inl (t, j))) 1)
    rw [hφ_expand] at h0
    have hLval : ∀ (k : Fin 3) (j' l' : Fin n),
        L (Pi.single (Sum.inr (Sum.inl (t, j))) 1) (k, j', l') =
          if j' = j then p₀ (Sum.inl (t, k)) * p₀ (Sum.inr (Sum.inr (t, l'))) else 0 := by
      intro k j' l'
      dsimp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single t]
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, zero_add,
          add_zero, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
        by_cases hj : j = j'
        · subst hj; simp
        · have hj' : j' ≠ j := fun h => hj h.symm
          simp [hj']
      · intro t' _ ht'
        have h2 : (Sum.inr (Sum.inl (t', j')) : ParamIdx 3 n n r) ≠ Sum.inr (Sum.inl (t, j)) :=
          fun h => by cases h; exact ht' rfl
        simp [Pi.single_eq_of_ne h2]
      · intro h; exact absurd (Finset.mem_univ t) h
    simp_rw [hLval] at h0
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun l' _ => by simp
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun l' _ => by simp [hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Region 1: `2 × 2` blocks `(q₁, q₂)` vanish via `diag_block_zero` & `offdiag_block_zero`
  have hpt_eq : ∀ (q : Fin p) (m k : Fin 3),
      ∑ i : Fin 2, ∑ j : Fin 2, W k (mkB q i) (mkB q j) * bcVec m i * bcVec m j = 0 := by
    intro q m k
    have h0 := horth_a (mkT q m) k
    rw [hsum_odd] at h0
    have hlast0 : ∑ l : Fin n,
        W k last l * (p₀ (Sum.inr (Sum.inl (mkT q m, last))) *
          p₀ (Sum.inr (Sum.inr (mkT q m, l)))) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hp₀_b_last q m, zero_mul, mul_zero]
    rw [hlast0, zero_add] at h0
    rw [Finset.sum_eq_single q] at h0
    · refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h0
      rw [hsum_odd, hp₀_c_last q m, mul_zero, mul_zero, zero_add]
      rw [Finset.sum_eq_single q]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hp₀_b q q m i, hp₀_c q q m j]
        simp [mul_assoc]
      · intro q' _ hq'
        exact Finset.sum_eq_zero fun j _ => by rw [hp₀_c q q' m j, ite_eq_right hq', mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro q' _ hq'
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
      rw [hp₀_b q q' m i, ite_eq_right hq', zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hrow_any : ∀ (q : Fin p) (m : Fin 3) (l : Fin n),
      ∑ k : Fin 3, ∑ i : Fin 2,
        W k (mkB q i) l * aVec ((q.val + 1 : ℕ) : ℂ) m k * bcVec m i = 0 := by
    intro q m l
    have h0 := horth_c (mkT q m) l
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0
    rw [hsum_odd, hp₀_b_last q m, mul_zero, mul_zero, zero_add]
    rw [Finset.sum_eq_single q]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp₀_a q m k, hp₀_b q q m i]
      simp [mul_assoc]
    · intro q' _ hq'
      exact Finset.sum_eq_zero fun i _ => by rw [hp₀_b q q' m i, ite_eq_right hq', mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hcol_any : ∀ (q : Fin p) (m : Fin 3) (j : Fin n),
      ∑ k : Fin 3, ∑ i : Fin 2,
        W k j (mkB q i) * aVec ((q.val + 1 : ℕ) : ℂ) m k * bcVec m i = 0 := by
    intro q m j
    have h0 := horth_b (mkT q m) j
    refine (Finset.sum_congr rfl fun k _ => ?_).symm.trans h0
    rw [hsum_odd, hp₀_c_last q m, mul_zero, mul_zero, zero_add]
    rw [Finset.sum_eq_single q]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp₀_a q m k, hp₀_c q q m i]
      simp [mul_assoc]
    · intro q' _ hq'
      exact Finset.sum_eq_zero fun i _ => by rw [hp₀_c q q' m i, ite_eq_right hq', mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hW_blocks : ∀ (k : Fin 3) (q₁ q₂ : Fin p) (i₁ i₂ : Fin 2),
      W k (mkB q₁ i₁) (mkB q₂ i₂) = 0 := by
    intro k q₁ q₂ i₁ i₂
    let wblk : Fin 3 → Fin 2 → Fin 2 → ℂ := fun k' i' j' => W k' (mkB q₁ i') (mkB q₂ j')
    by_cases hqq : q₁ = q₂
    · subst hqq
      exact diag_block_zero (q₁.val + 1) wblk (hpt_eq q₁) (fun m j' => hrow_any q₁ m (mkB q₁ j')) k i₁ i₂
    · have hne_val : q₁.val + 1 ≠ q₂.val + 1 := fun h => hqq (Fin.ext (by omega))
      exact offdiag_block_zero (q₁.val + 1) (q₂.val + 1) hne_val wblk
        (fun m j' => hrow_any q₁ m (mkB q₂ j')) (fun m i' => hcol_any q₂ m (mkB q₁ i')) k i₁ i₂
  -- Region 2: Corner `(last, last)` vanishes via `tC0`
  have hW_corner : ∀ k : Fin 3, W k last last = 0 := by
    intro k
    have h0 := horth_a tC0 k
    rw [Finset.sum_eq_single last] at h0
    · rw [Finset.sum_eq_single last] at h0
      · simpa [hp₀_b_C0, hp₀_c_C0] using h0
      · intro l _ hl; simp [hp₀_c_C0 l, hl]
      · intro h; exact absurd (Finset.mem_univ last) h
    · intro j _ hj
      exact Finset.sum_eq_zero fun l _ => by simp [hp₀_b_C0 j, hj]
    · intro h; exact absurd (Finset.mem_univ last) h
  -- Region 3: Last column `(j, last)` vanishes for `k = 0, 1` via `tC0, tC1`, and for `k = 2` via `hrow_any`
  have hW_col0 : ∀ j : Fin n, W 0 j last = 0 := by
    intro j
    have h0 := horth_b tC0 j
    rw [Finset.sum_eq_single (0 : Fin 3)] at h0
    · rw [Finset.sum_eq_single last] at h0
      · simpa [hp₀_a_C0, hp₀_c_C0] using h0
      · intro l _ hl; simp [hp₀_c_C0 l, hl]
      · intro h; exact absurd (Finset.mem_univ last) h
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ => by simp [hp₀_a_C0 k, hk]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 3)) h
  have hW_col1 : ∀ j : Fin n, W 1 j last = 0 := by
    intro j
    have h0 := horth_b tC1 j
    rw [Finset.sum_eq_single (1 : Fin 3)] at h0
    · rw [Finset.sum_eq_single last] at h0
      · simpa [hp₀_a_C1, hp₀_c_C1] using h0
      · intro l _ hl; simp [hp₀_c_C1 l, hl]
      · intro h; exact absurd (Finset.mem_univ last) h
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ => by simp [hp₀_a_C1 k, hk]
    · intro h; exact absurd (Finset.mem_univ (1 : Fin 3)) h
  have hW_col2 : ∀ (q : Fin p) (i : Fin 2), W 2 (mkB q i) last = 0 := by
    intro q i
    have h1 := hrow_any q 1 last
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec, hW_col1] at h1
    have hq_ne : ((q.val : ℂ) + 1) ≠ 0 := by
      have : q.val + 1 ≠ 0 := by omega
      exact_mod_cast this
    have hi1 : W 2 (mkB q 1) last = 0 := h1.resolve_right hq_ne
    have h2 := hrow_any q 2 last
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec, hW_col0, hi1] at h2
    fin_cases i
    · exact h2
    · exact hi1
  -- Region 4: Last row `(last, l)` vanishes symmetrically
  have hW_row0 : ∀ l : Fin n, W 0 last l = 0 := by
    intro l
    have h0 := horth_c tC0 l
    rw [Finset.sum_eq_single (0 : Fin 3)] at h0
    · rw [Finset.sum_eq_single last] at h0
      · simpa [hp₀_a_C0, hp₀_b_C0] using h0
      · intro j _ hj; simp [hp₀_b_C0 j, hj]
      · intro h; exact absurd (Finset.mem_univ last) h
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ => by simp [hp₀_a_C0 k, hk]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 3)) h
  have hW_row1 : ∀ l : Fin n, W 1 last l = 0 := by
    intro l
    have h0 := horth_c tC1 l
    rw [Finset.sum_eq_single (1 : Fin 3)] at h0
    · rw [Finset.sum_eq_single last] at h0
      · simpa [hp₀_a_C1, hp₀_b_C1] using h0
      · intro j _ hj; simp [hp₀_b_C1 j, hj]
      · intro h; exact absurd (Finset.mem_univ last) h
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ => by simp [hp₀_a_C1 k, hk]
    · intro h; exact absurd (Finset.mem_univ (1 : Fin 3)) h
  have hW_row2 : ∀ (q : Fin p) (i : Fin 2), W 2 last (mkB q i) = 0 := by
    intro q i
    have h1 := hcol_any q 1 last
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec, hW_row1] at h1
    have hq_ne : ((q.val : ℂ) + 1) ≠ 0 := by
      have : q.val + 1 ≠ 0 := by omega
      exact_mod_cast this
    have hi1 : W 2 last (mkB q 1) = 0 := h1.resolve_right hq_ne
    have h2 := hcol_any q 2 last
    simp [Fin.sum_univ_three, Fin.sum_univ_two, aVec, bcVec, hW_row0, hi1] at h2
    fin_cases i
    · exact h2
    · exact hi1
  -- Conclude `W = 0` everywhere
  have hW_zero : ∀ k j l, W k j l = 0 := by
    intro k j l
    obtain ⟨oj, rfl⟩ := idxEquiv.surjective j
    obtain ⟨ol, rfl⟩ := idxEquiv.surjective l
    cases oj with
    | none =>
      cases ol with
      | none => exact hW_corner k
      | some qi =>
        fin_cases k
        · exact hW_row0 (mkB qi.1 qi.2)
        · exact hW_row1 (mkB qi.1 qi.2)
        · exact hW_row2 qi.1 qi.2
    | some qj =>
      cases ol with
      | none =>
        fin_cases k
        · exact hW_col0 (mkB qj.1 qj.2)
        · exact hW_col1 (mkB qj.1 qj.2)
        · exact hW_col2 qj.1 qj.2
      | some ql =>
        exact hW_blocks k qj.1 ql.1 qj.2 ql.2
  apply hφ_w
  rw [hφ_expand]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun l _ => by rw [hW_zero k j l, zero_mul]


namespace FourSlices

/-- Degree-≤3 Vandermonde evaluation `w 0 + w 1 * x + w 2 * x^2 + w 3 * x^3`. -/
private def eval4 (w : Fin 4 → ℂ) (x : ℂ) : ℂ :=
  w 0 + w 1 * x + w 2 * x ^ 2 + w 3 * x ^ 3

/-- A degree-≤3 polynomial over `ℂ` with four pairwise distinct roots is identically zero. -/
private lemma eq_zero_of_four_roots (w : Fin 4 → ℂ) {x0 x1 x2 x3 : ℂ}
    (h01 : x1 - x0 ≠ 0) (h02 : x2 - x0 ≠ 0) (h03 : x3 - x0 ≠ 0)
    (h12 : x2 - x1 ≠ 0) (h13 : x3 - x1 ≠ 0) (h23 : x3 - x2 ≠ 0)
    (e0 : eval4 w x0 = 0) (e1 : eval4 w x1 = 0)
    (e2 : eval4 w x2 = 0) (e3 : eval4 w x3 = 0) :
    ∀ s : Fin 4, w s = 0 := by
  have d1 : w 1 + w 2 * (x1 + x0) + w 3 * (x1 ^ 2 + x1 * x0 + x0 ^ 2) = 0 := by
    have h : (x1 - x0) * (w 1 + w 2 * (x1 + x0) + w 3 * (x1 ^ 2 + x1 * x0 + x0 ^ 2)) = 0 := by
      unfold eval4 at e0 e1; linear_combination e1 - e0
    exact (mul_eq_zero.mp h).resolve_left h01
  have d2 : w 1 + w 2 * (x2 + x0) + w 3 * (x2 ^ 2 + x2 * x0 + x0 ^ 2) = 0 := by
    have h : (x2 - x0) * (w 1 + w 2 * (x2 + x0) + w 3 * (x2 ^ 2 + x2 * x0 + x0 ^ 2)) = 0 := by
      unfold eval4 at e0 e2; linear_combination e2 - e0
    exact (mul_eq_zero.mp h).resolve_left h02
  have d3 : w 1 + w 2 * (x3 + x0) + w 3 * (x3 ^ 2 + x3 * x0 + x0 ^ 2) = 0 := by
    have h : (x3 - x0) * (w 1 + w 2 * (x3 + x0) + w 3 * (x3 ^ 2 + x3 * x0 + x0 ^ 2)) = 0 := by
      unfold eval4 at e0 e3; linear_combination e3 - e0
    exact (mul_eq_zero.mp h).resolve_left h03
  have q1 : w 2 + w 3 * (x2 + x1 + x0) = 0 := by
    have h : (x2 - x1) * (w 2 + w 3 * (x2 + x1 + x0)) = 0 := by
      linear_combination d2 - d1
    exact (mul_eq_zero.mp h).resolve_left h12
  have q2 : w 2 + w 3 * (x3 + x1 + x0) = 0 := by
    have h : (x3 - x1) * (w 2 + w 3 * (x3 + x1 + x0)) = 0 := by
      linear_combination d3 - d1
    exact (mul_eq_zero.mp h).resolve_left h13
  have hw3 : w 3 = 0 := by
    have h : (x3 - x2) * w 3 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.mp h).resolve_left h23
  have hw2 : w 2 = 0 := by linear_combination q1 - (x2 + x1 + x0) * hw3
  have hw1 : w 1 = 0 := by
    linear_combination d1 - (x1 + x0) * hw2 - (x1 ^ 2 + x1 * x0 + x0 ^ 2) * hw3
  have hw0 : w 0 = 0 := by
    unfold eval4 at e0
    linear_combination e0 - x0 * hw1 - x0 ^ 2 * hw2 - x0 ^ 3 * hw3
  intro s
  fin_cases s
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3

private lemma natCast_sub_ne_zero {a b : ℕ} (h : a ≠ b) : ((b : ℂ) - (a : ℂ)) ≠ 0 := by
  intro heq
  have : (b : ℂ) = (a : ℂ) := sub_eq_zero.mp heq
  exact h (Nat.cast_injective this.symm)

/-- Explicit base point for `4 × m × m` at rank `r = 2m - 1`:
- Group 1 (`t < m`): `a_t = (1, t, t^2, t^3)`, `b_t = e_t`, `c_t = e_t`.
- Group 2 (`t = m + l`, `0 ≤ l ≤ m - 2`):
  `a_t = (1, m+l, (m+l)^2, (m+l)^3)`, `b_t = e_l + e_{m-1}`, `c_t = e_{l+1} + e_0`. -/
private def fourBase (m : ℕ) : ParamIdx 4 m m (2 * m - 1) → ℂ := fun
  | Sum.inl (t, s) => ((t.val : ℂ) ^ s.val)
  | Sum.inr (Sum.inl (t, i)) =>
      if t.val < m then
        if i.val = t.val then 1 else 0
      else
        (if i.val = t.val - m then (1 : ℂ) else 0) + (if i.val = m - 1 then 1 else 0)
  | Sum.inr (Sum.inr (t, j)) =>
      if t.val < m then
        if j.val = t.val then 1 else 0
      else
        (if j.val = t.val - m + 1 then (1 : ℂ) else 0) + (if j.val = 0 then 1 else 0)

private lemma rankParamDeriv_fourBase_surjective {m : ℕ} (hm : 3 ≤ m) :
    Function.Surjective (rankParamDeriv (fourBase m)) := by
  let r := 2 * m - 1
  let p₀ := fourBase m
  let D := rankParamDeriv p₀
  let L := rankParamDerivLin p₀
  have hD_eq : (D : (ParamIdx 4 m m r → ℂ) → (TensorIdx 4 m m → ℂ)) = L := rfl
  rw [hD_eq, ← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hK
    exact hne (by simpa using hK.sup_eq_top)
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  let projK : (TensorIdx 4 m m → ℂ) →ₗ[ℂ] K :=
    Submodule.projectionOnto K (LinearMap.range L) hK.symm
  have hprojK_L : ∀ v, projK (L v) = 0 := fun v =>
    Submodule.projectionOnto_apply_right hK.symm ⟨L v, ⟨v, rfl⟩⟩
  have hprojK_w : projK w = ⟨w, hwK⟩ :=
    Submodule.projectionOnto_apply_left hK.symm ⟨w, hwK⟩
  have hprojK_w_ne : projK w ≠ 0 := by
    intro h0
    rw [hprojK_w] at h0
    exact hw0 (congrArg Subtype.val h0)
  obtain ⟨φ, hφw⟩ : ∃ φ : K →ₗ[ℂ] ℂ, φ (projK w) ≠ 0 := by
    obtain ⟨idx, hidx⟩ : ∃ idx : TensorIdx 4 m m, w idx ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw0 (funext hall)
    refine ⟨(LinearMap.proj idx).comp K.subtype, ?_⟩
    simpa [hprojK_w] using hidx
  let ψ : (TensorIdx 4 m m → ℂ) →ₗ[ℂ] ℂ := φ.comp projK
  have hψ_L : ∀ v, ψ (L v) = 0 := fun v => by simp [ψ, hprojK_L v]
  have hψ_w : ψ w ≠ 0 := hφw
  let c : Fin 4 → Fin m → Fin m → ℂ := fun s i j =>
    ψ (Pi.single (s, i, j) (1 : ℂ))
  have hψ_eq : ∀ y : TensorIdx 4 m m → ℂ,
      ψ y = ∑ s : Fin 4, ∑ i : Fin m, ∑ j : Fin m, y (s, i, j) * c s i j := by
    intro y
    have hy : y = ∑ p : TensorIdx 4 m m, y p • Pi.single p (1 : ℂ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rfl
  -- Extract the three orthogonality families for every t ∈ Fin r
  have hortho_a : ∀ (t : Fin r) (s : Fin 4),
      ∑ i : Fin m, ∑ j : Fin m,
        p₀ (Sum.inr (Sum.inl (t, i))) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j = 0 := by
    intro t s
    have h0 := hψ_L (Pi.single (Sum.inl (t, s)) (1 : ℂ))
    rw [hψ_eq] at h0
    have hsimp : ∑ s' : Fin 4, ∑ i : Fin m, ∑ j : Fin m,
        L (Pi.single (Sum.inl (t, s)) (1 : ℂ)) (s', i, j) * c s' i j =
        ∑ i : Fin m, ∑ j : Fin m,
          p₀ (Sum.inr (Sum.inl (t, i))) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j := by
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'
          simp [ht']
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        have : ∑ t' : Fin r,
            ((Pi.single (Sum.inl (t, s)) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inl (t', s')) *
              p₀ (Sum.inr (Sum.inl (t', i))) * p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s')) *
              (Pi.single (Sum.inl (t, s)) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inl (t', i))) *
              p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s')) * p₀ (Sum.inr (Sum.inl (t', i))) *
              (Pi.single (Sum.inl (t, s)) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inr (t', j)))) = 0 := by
          refine Finset.sum_eq_zero fun t' _ => ?_
          simp [hs']
        rw [this, zero_mul]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [← hsimp]; exact h0
  have hortho_b : ∀ (t : Fin r) (i : Fin m),
      ∑ s : Fin 4, ∑ j : Fin m,
        p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j = 0 := by
    intro t i
    have h0 := hψ_L (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ))
    rw [hψ_eq] at h0
    have hsimp : ∑ s : Fin 4, ∑ i' : Fin m, ∑ j : Fin m,
        L (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ)) (s, i', j) * c s i' j =
        ∑ s : Fin 4, ∑ j : Fin m,
          p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inr (t, j))) * c s i j := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'
          simp [ht']
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        have : ∑ t' : Fin r,
            ((Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inl (t', s)) *
              p₀ (Sum.inr (Sum.inl (t', i'))) * p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s)) *
              (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inl (t', i'))) *
              p₀ (Sum.inr (Sum.inr (t', j))) +
             p₀ (Sum.inl (t', s)) * p₀ (Sum.inr (Sum.inl (t', i'))) *
              (Pi.single (Sum.inr (Sum.inl (t, i))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inr (t', j)))) = 0 := by
          refine Finset.sum_eq_zero fun t' _ => ?_
          simp [hi']
        rw [this, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hsimp]; exact h0
  have hortho_c : ∀ (t : Fin r) (j : Fin m),
      ∑ s : Fin 4, ∑ i : Fin m,
        p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inl (t, i))) * c s i j = 0 := by
    intro t j
    have h0 := hψ_L (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ))
    rw [hψ_eq] at h0
    have hsimp : ∑ s : Fin 4, ∑ i : Fin m, ∑ j' : Fin m,
        L (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ)) (s, i, j') * c s i j' =
        ∑ s : Fin 4, ∑ i : Fin m,
          p₀ (Sum.inl (t, s)) * p₀ (Sum.inr (Sum.inl (t, i))) * c s i j := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'
          simp [ht']
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · intro j' _ hj'
        simp only [L, rankParamDerivLin, LinearMap.coe_mk, AddHom.coe_mk]
        have : ∑ t' : Fin r,
            ((Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inl (t', s)) *
              p₀ (Sum.inr (Sum.inl (t', i))) * p₀ (Sum.inr (Sum.inr (t', j'))) +
             p₀ (Sum.inl (t', s)) *
              (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inl (t', i))) *
              p₀ (Sum.inr (Sum.inr (t', j'))) +
             p₀ (Sum.inl (t', s)) * p₀ (Sum.inr (Sum.inl (t', i))) *
              (Pi.single (Sum.inr (Sum.inr (t, j))) (1 : ℂ) : ParamIdx 4 m m r → ℂ) (Sum.inr (Sum.inr (t', j')))) = 0 := by
          refine Finset.sum_eq_zero fun t' _ => ?_
          simp [hj']
        rw [this, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hsimp]; exact h0
  -- Convenience shorthand: P i j x = eval4 (fun s => c s i j) x
  let P : Fin m → Fin m → ℂ → ℂ := fun i j x => eval4 (fun s => c s i j) x
  have hP_eq : ∀ (i j : Fin m) (x : ℂ),
      ∑ s : Fin 4, x ^ s.val * c s i j = P i j x := by
    intro i j x
    simp [P, eval4, Fin.sum_univ_four]
    ring
  -- Group 1 equations (k : Fin m):
  -- (1) Diagonal vanishes: c s k k = 0
  have hdiag : ∀ (k : Fin m) (s : Fin 4), c s k k = 0 := by
    intro k s
    have h := hortho_a ⟨k.val, by omega⟩ s
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (⟨k.val, by omega⟩, i))) =
        if i = k then 1 else 0 := by
      intro i; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (⟨k.val, by omega⟩, j))) =
        if j = k then 1 else 0 := by
      intro j; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    simp only [h1, h2] at h
    simpa using h
  have hPdiag : ∀ (k : Fin m) (x : ℂ), P k k x = 0 := by
    intro k x; simp [P, eval4, hdiag k]
  -- (2) Column root: P i k k = 0
  have hcol : ∀ (i k : Fin m), P i k (k.val : ℂ) = 0 := by
    intro i k
    have h := hortho_b ⟨k.val, by omega⟩ i
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (⟨k.val, by omega⟩, j))) =
        if j = k then 1 else 0 := by
      intro j; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    simp only [h2] at h
    have h' : ∑ s : Fin 4, (k.val : ℂ) ^ s.val * c s i k = 0 := by
      simpa [p₀, fourBase] using h
    rwa [hP_eq] at h'
  -- (3) Row root: P k j k = 0
  have hrow : ∀ (k j : Fin m), P k j (k.val : ℂ) = 0 := by
    intro k j
    have h := hortho_c ⟨k.val, by omega⟩ j
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (⟨k.val, by omega⟩, i))) =
        if i = k then 1 else 0 := by
      intro i; simp [p₀, fourBase, k.isLt, Fin.ext_iff]
    simp only [h1] at h
    have h' : ∑ s : Fin 4, (k.val : ℂ) ^ s.val * c s k j = 0 := by
      simpa [p₀, fourBase] using h
    rwa [hP_eq] at h'
  -- Group 2 equations (l : ℕ, hl : l + 1 < m):
  let i0 : Fin m := ⟨0, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  -- (4) Group 2 `da`: c s l (l+1) + c s l 0 + c s (m-1) (l+1) + c s (m-1) 0 = 0
  have hg2_a : ∀ (l : ℕ) (hl : l + 1 < m) (s : Fin 4),
      c s ⟨l, by omega⟩ ⟨l + 1, hl⟩ + c s ⟨l, by omega⟩ i0 +
      c s im1 ⟨l + 1, hl⟩ + c s im1 i0 = 0 := by
    intro l hl s
    let t : Fin r := ⟨m + l, by omega⟩
    have h := hortho_a t s
    have hnot : ¬(t.val < m) := by show ¬(m + l < m); omega
    have hsub : t.val - m = l := by show m + l - m = l; omega
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (t, i))) =
        (if i = ⟨l, by omega⟩ then (1 : ℂ) else 0) + (if i = im1 then 1 else 0) := by
      intro i; simp [p₀, fourBase, hnot, hsub, im1, Fin.ext_iff]
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (t, j))) =
        (if j = ⟨l + 1, hl⟩ then (1 : ℂ) else 0) + (if j = i0 then 1 else 0) := by
      intro j; simp [p₀, fourBase, hnot, hsub, i0, Fin.ext_iff]
    simp only [h1, h2] at h
    simp only [add_mul, mul_add, one_mul, mul_one, zero_mul, mul_zero, ite_mul, mul_ite,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination h
  -- (5) Group 2 `db`: P i (l+1) (m+l) + P i 0 (m+l) = 0
  have hg2_b : ∀ (l : ℕ) (hl : l + 1 < m) (i : Fin m),
      P i ⟨l + 1, hl⟩ ((m + l : ℕ) : ℂ) + P i i0 ((m + l : ℕ) : ℂ) = 0 := by
    intro l hl i
    let t : Fin r := ⟨m + l, by omega⟩
    have h := hortho_b t i
    have hnot : ¬(t.val < m) := by show ¬(m + l < m); omega
    have hsub : t.val - m = l := by show m + l - m = l; omega
    have h2 : ∀ j : Fin m, p₀ (Sum.inr (Sum.inr (t, j))) =
        (if j = ⟨l + 1, hl⟩ then (1 : ℂ) else 0) + (if j = i0 then 1 else 0) := by
      intro j; simp [p₀, fourBase, hnot, hsub, i0, Fin.ext_iff]
    simp only [h2] at h
    have h' : ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s i ⟨l + 1, hl⟩ +
        ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s i i0 = 0 := by
      simpa [p₀, fourBase, t, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ] using h
    rwa [hP_eq, hP_eq] at h'
  -- (6) Group 2 `dc`: P l j (m+l) + P (m-1) j (m+l) = 0
  have hg2_c : ∀ (l : ℕ) (hl : l + 1 < m) (j : Fin m),
      P ⟨l, by omega⟩ j ((m + l : ℕ) : ℂ) + P im1 j ((m + l : ℕ) : ℂ) = 0 := by
    intro l hl j
    let t : Fin r := ⟨m + l, by omega⟩
    have h := hortho_c t j
    have hnot : ¬(t.val < m) := by show ¬(m + l < m); omega
    have hsub : t.val - m = l := by show m + l - m = l; omega
    have h1 : ∀ i : Fin m, p₀ (Sum.inr (Sum.inl (t, i))) =
        (if i = ⟨l, by omega⟩ then (1 : ℂ) else 0) + (if i = im1 then 1 else 0) := by
      intro i; simp [p₀, fourBase, hnot, hsub, im1, Fin.ext_iff]
    simp only [h1] at h
    have h' : ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s ⟨l, by omega⟩ j +
        ∑ s : Fin 4, ((m + l : ℕ) : ℂ) ^ s.val * c s im1 j = 0 := by
      simpa [p₀, fourBase, t, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ] using h
    rwa [hP_eq, hP_eq] at h'
  -- Domino Step 1: c s (m-1) 0 = 0 via 4 roots {0, m-1, m, 2m-2}
  have hcorner : ∀ s : Fin 4, c s im1 i0 = 0 := by
    have e0 : P im1 i0 (0 : ℕ) = 0 := hcol im1 i0
    have e1 : P im1 i0 ((m - 1 : ℕ) : ℂ) = 0 := hrow im1 i0
    have e2 : P im1 i0 ((m + 0 : ℕ) : ℂ) = 0 := by
      have h := hg2_c 0 (by omega) i0
      have h00 : P ⟨0, by omega⟩ i0 ((m + 0 : ℕ) : ℂ) = 0 := hPdiag i0 _
      linear_combination h - h00
    have e3 : P im1 i0 ((m + (m - 2) : ℕ) : ℂ) = 0 := by
      have h := hg2_b (m - 2) (by omega) im1
      have h11 : P im1 ⟨m - 2 + 1, by omega⟩ ((m + (m - 2) : ℕ) : ℂ) = 0 := by
        have heq : (⟨m - 2 + 1, by omega⟩ : Fin m) = im1 := Fin.ext (by show m - 2 + 1 = m - 1; omega)
        rw [heq]; exact hPdiag im1 _
      linear_combination h - h11
    exact eq_zero_of_four_roots (fun s => c s im1 i0)
      (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
      (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
      (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
      e0 e1 e2 e3
  have hPcorner : ∀ x : ℂ, P im1 i0 x = 0 := fun x => by simp [P, eval4, hcorner]
  -- Domino Step 2: Column 0 vanishes: c s i 0 = 0 for all i
  have hcol0 : ∀ (i : Fin m) (s : Fin 4), c s i i0 = 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · have : i = i0 := Fin.ext hi0; rw [this]; exact hdiag i0
    · by_cases him1 : i.val = m - 1
      · have : i = im1 := Fin.ext him1; rw [this]; exact hcorner
      · have e0 : P i i0 ((0 : ℕ) : ℂ) = 0 := hcol i i0
        have e1 : P i i0 ((i.val : ℕ) : ℂ) = 0 := hrow i i0
        have e2 : P i i0 ((m + (i.val - 1) : ℕ) : ℂ) = 0 := by
          have h := hg2_b (i.val - 1) (by omega) i
          have hdiag_i : P i ⟨i.val - 1 + 1, by omega⟩ ((m + (i.val - 1) : ℕ) : ℂ) = 0 := by
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rw [heq]; exact hPdiag i _
          linear_combination h - hdiag_i
        have e3 : P i i0 ((m + i.val : ℕ) : ℂ) = 0 := by
          have h := hg2_c i.val (by omega) i0
          have heq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
          rw [heq, hPcorner] at h
          linear_combination h
        exact eq_zero_of_four_roots (fun s => c s i i0)
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          e0 e1 e2 e3
  have hPcol0 : ∀ (i : Fin m) (x : ℂ), P i i0 x = 0 := fun i x => by simp [P, eval4, hcol0 i]
  -- Domino Step 3: Row m-1 vanishes: c s (m-1) j = 0 for all j
  have hrowLast : ∀ (j : Fin m) (s : Fin 4), c s im1 j = 0 := by
    intro j
    by_cases hj0 : j.val = 0
    · have : j = i0 := Fin.ext hj0; rw [this]; exact hcorner
    · by_cases hjm1 : j.val = m - 1
      · have : j = im1 := Fin.ext hjm1; rw [this]; exact hdiag im1
      · have e0 : P im1 j ((j.val : ℕ) : ℂ) = 0 := hcol im1 j
        have e1 : P im1 j ((m - 1 : ℕ) : ℂ) = 0 := hrow im1 j
        have e2 : P im1 j ((m + (j.val - 1) : ℕ) : ℂ) = 0 := by
          have h := hg2_b (j.val - 1) (by omega) im1
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rw [heq, hPcorner] at h
          linear_combination h
        have e3 : P im1 j ((m + j.val : ℕ) : ℂ) = 0 := by
          have h := hg2_c j.val (by omega) j
          have hdiag_j : P ⟨j.val, by omega⟩ j ((m + j.val : ℕ) : ℂ) = 0 := by
            have heq : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
            rw [heq]; exact hPdiag j _
          linear_combination h - hdiag_j
        exact eq_zero_of_four_roots (fun s => c s im1 j)
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
          e0 e1 e2 e3
  have hProwLast : ∀ (j : Fin m) (x : ℂ), P im1 j x = 0 :=
    fun j x => by simp [P, eval4, hrowLast j]
  -- Domino Step 4: Every entry c s i j = 0
  have hc_zero : ∀ (s : Fin 4) (i j : Fin m), c s i j = 0 := by
    intro s i j
    by_cases hj0 : j.val = 0
    · have : j = i0 := Fin.ext hj0; rw [this]; exact hcol0 i s
    · by_cases him1 : i.val = m - 1
      · have : i = im1 := Fin.ext him1; rw [this]; exact hrowLast j s
      · by_cases hij : i = j
        · rw [hij]; exact hdiag j s
        · by_cases hstep : j.val = i.val + 1
          · have h := hg2_a i.val (by omega) s
            have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
            have hj_eq : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext hstep.symm
            rw [hi_eq, hj_eq, hcol0 i s, hrowLast j s, hcorner s] at h
            linear_combination h
          · have e0 : P i j ((i.val : ℕ) : ℂ) = 0 := hrow i j
            have e1 : P i j ((j.val : ℕ) : ℂ) = 0 := hcol i j
            have e2 : P i j ((m + i.val : ℕ) : ℂ) = 0 := by
              have h := hg2_c i.val (by omega) j
              have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
              rw [hi_eq, hProwLast] at h
              linear_combination h
            have e3 : P i j ((m + (j.val - 1) : ℕ) : ℂ) = 0 := by
              have h := hg2_b (j.val - 1) (by omega) i
              have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              rw [hj_eq, hPcol0] at h
              linear_combination h
            have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
            exact eq_zero_of_four_roots (fun s' => c s' i j)
              (natCast_sub_ne_zero hij_val) (natCast_sub_ne_zero (by omega))
              (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
              (natCast_sub_ne_zero (by omega)) (natCast_sub_ne_zero (by omega))
              e0 e1 e2 e3 s
  -- Contradiction with ψ w ≠ 0
  have hψw0 : ψ w = 0 := by
    rw [hψ_eq]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => by rw [hc_zero s i j, mul_zero]
  exact hψ_w hψw0

end FourSlices


end Helpers

/--
Above the critical range, a generic tensor of format $(m_1, m_2, m_3)$ has rank
$\min(m_3, m_1m_2)$ [Fri12, (5.1)].
-/
theorem isGenericRank_of_gt_critical {m₁ m₂ m₃ : ℕ} (h₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (h : (m₁ - 1) * (m₂ - 1) < m₃) :
    IsGenericRank [m₁, m₂, m₃] (min m₃ (m₁ * m₂)) := by
  have _ := h₁
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_ge⟩ := Mode3Lower.dense_open_cprank_ge_min m₁ m₂ m₃
  by_cases hle : m₁ * m₂ ≤ m₃
  · have hmin : min m₃ (m₁ * m₂) = m₁ * m₂ := min_eq_right hle
    rw [hmin]
    refine ⟨U₁, hU₁_open, hU₁_dense, fun T hT => ?_⟩
    exact le_antisymm (Mode3Lower.cprank_le_mul_first_two T) (hmin ▸ hU₁_ge T hT)
  · push Not at hle
    have hmin : min m₃ (m₁ * m₂) = m₃ := min_eq_left (le_of_lt hle)
    rw [hmin]
    have hm₁_ge2 : 2 ≤ m₁ := by nlinarith
    obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
      CriticalUpper.dense_open_cprank_le_of_gt_critical (r := m₃) hm₁_ge2 (le_trans hm₁_ge2 h₁₂) (le_refl m₃) h
    refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
      hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, fun T hT => ?_⟩
    exact le_antisymm (hU₂_le T hT.2) (by have := hU₁_ge T hT.1; omega)

/-- The generic rank of a $3 \times 2p \times 2p$ tensor is $\lceil 12p^2 / (4p + 1) \rceil$, the
value $r_0$ predicted by a dimension count [Fri12, (5.3)]. The hypothesis $2 \leq p$ is the
ordering $3 \leq 2p$ of the format. -/
theorem isGenericRank_three_even {p : ℕ} (hp : 2 ≤ p) :
    IsGenericRank [3, 2 * p, 2 * p] (12 * p ^ 2 ⌈/⌉ (4 * p + 1)) := by
  have hceil : 12 * p ^ 2 ⌈/⌉ (4 * p + 1) = 3 * p := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hdiv : 12 * p ^ 2 + (4 * p + 1) - 1 = (4 * p + 1) * (3 * p) + p := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ 4 * p + 1), Nat.add_sub_cancel]
      ring
    rw [hdiv, Nat.mul_add_div (by omega : 0 < 4 * p + 1),
      Nat.div_eq_of_lt (by omega : p < 4 * p + 1), add_zero]
  rw [hceil]
  -- Lower bound: `r = 3p - 1` cannot fill `3 × 2p × 2p`
  have hdim : (3 * p - 1) * (3 - 1 + (2 * p - 1) + 2 * p) < 3 * (2 * p) * (2 * p) := by
    have h1 : 3 - 1 + (2 * p - 1) + 2 * p = 4 * p + 1 := by omega
    rw [h1]
    zify [show 1 ≤ 3 * p by omega]
    nlinarith
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_ge⟩ :=
    dense_open_cprank_gt_of_dim_lt (m₁ := 3) (m₂ := 2 * p) (m₃ := 2 * p) (r := 3 * p - 1)
      (by omega) (by omega) hdim
  -- Upper bound: explicit block-decomposed base point at `r = 3p` has surjective Jacobian
  obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
    dense_open_cprank_le_of_surjective_deriv (threeEvenBase p)
      (rankParamDeriv_threeEven_surjective p)
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
    hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, fun T hT => ?_⟩
  have hge : 3 * p ≤ T.cprank := by
    have := hU₁_ge T hT.1
    omega
  exact le_antisymm (hU₂_le T hT.2) hge


/--
The generic rank of a $3 \times (2p+1) \times (2p+1)$ tensor is
$\lceil 3(2p+1)^2 / (4p + 3) \rceil + 1$, one more than the value $r_0$ predicted by a dimension
count [Fri12, (5.4)]. These are the only formats in the critical range known to exceed $r_0$. The
case $p = 1$ says that the generic rank of a $3 \times 3 \times 3$ tensor is `5`, not `4`.
-/
theorem isGenericRank_three_odd {p : ℕ} (hp : 1 ≤ p) :
    IsGenericRank [3, 2 * p + 1, 2 * p + 1] (3 * (2 * p + 1) ^ 2 ⌈/⌉ (4 * p + 3) + 1) := by
  have hceil : 3 * (2 * p + 1) ^ 2 ⌈/⌉ (4 * p + 3) = 3 * p + 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hdiv : 3 * (2 * p + 1) ^ 2 + (4 * p + 3) - 1 = (4 * p + 3) * (3 * p + 1) + (3 * p + 2) := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ 4 * p + 3)]
      have hsub : 4 * p + 3 - 1 = 4 * p + 2 := by omega
      rw [hsub]
      ring
    rw [hdiv, Nat.mul_add_div (by omega : 0 < 4 * p + 3),
      Nat.div_eq_of_lt (by omega : 3 * p + 2 < 4 * p + 3), add_zero]
  rw [hceil]
  -- Lower bound: Strassen's commutator equation gives `cprank ≥ 3p + 2` on a dense open set `U₁`
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_ge⟩ := StrassenLower.dense_open_cprank_ge_three_odd hp
  -- Upper bound: explicit `(2 × 2)`-block + corner base point at `r = 3p + 2` has surjective Jacobian
  obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
    dense_open_cprank_le_of_surjective_deriv (threeOddBase p)
      (rankParamDeriv_threeOdd_surjective p)
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
    hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, fun T hT => ?_⟩
  exact le_antisymm (hU₂_le T hT.2) (hU₁_ge T hT.1)


/-- The generic rank at the critical boundary is $(m_1-1)(m_2-1)+1$
[Fri12, Corollary 6.4(2)]. By `critical_ceilDiv`, this is the dimension-count value in
`isGenericRank_of_le_critical`. -/
theorem isGenericRank_of_eq_critical {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₁₂ : m₁ ≤ m₂) :
    IsGenericRank [m₁, m₂, (m₁ - 1) * (m₂ - 1)] ((m₁ - 1) * (m₂ - 1) + 1) := by
  set m₃ := (m₁ - 1) * (m₂ - 1)
  have hm₃_pos : 0 < m₃ := Nat.mul_pos (by omega) (by omega)
  have hdim : m₃ * (m₁ - 1 + (m₂ - 1) + m₃) < m₁ * m₂ * m₃ := by
    have hsum : m₁ - 1 + (m₂ - 1) + m₃ < m₁ * m₂ := by
      have ha : m₁ - 1 + 1 = m₁ := by omega
      have hb : m₂ - 1 + 1 = m₂ := by omega
      have hmul : (m₁ - 1) * (m₂ - 1) + (m₁ - 1) + (m₂ - 1) + 1 = m₁ * m₂ := by
        zify [show 1 ≤ m₁ by omega, show 1 ≤ m₂ by omega]
        ring
      dsimp [m₃]
      omega
    calc m₃ * (m₁ - 1 + (m₂ - 1) + m₃)
        < m₃ * (m₁ * m₂) := Nat.mul_lt_mul_of_pos_left hsum hm₃_pos
      _ = m₁ * m₂ * m₃ := by ring
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_ge⟩ :=
    dense_open_cprank_gt_of_dim_lt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (r := m₃)
      (by omega) (by omega) hdim
  obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
    CriticalUpper.dense_open_cprank_le_of_gt_critical (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (r := m₃ + 1)
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
    hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, fun T hT => ?_⟩
  exact le_antisymm (hU₂_le T hT.2) (hU₁_ge T hT.1)


/-- The generic rank of a $4 \times m \times m$ tensor is $\lceil 4m^2 / (2m + 2) \rceil$
[Fri12, (5.7)]. This is the case $(4, m, m)$ of `isGenericRank_of_le_critical`, settled in
[AOP09]; see [BFZ24, Section 4.5]. -/
theorem isGenericRank_four {m : ℕ} (hm : 3 ≤ m) :
    IsGenericRank [4, m, m] (4 * m ^ 2 ⌈/⌉ (2 * m + 2)) := by
  have hceil : 4 * m ^ 2 ⌈/⌉ (2 * m + 2) = 2 * m - 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hnum : 4 * m ^ 2 + (2 * m + 2) - 1 = (2 * m + 2) * (2 * m - 1) + 3 := by
      have : 4 * m ^ 2 + 2 * m + 1 = (2 * m + 2) * (2 * m - 1) + 3 := by
        zify [show 1 ≤ 2 * m by omega]
        ring
      omega
    rw [hnum, Nat.mul_add_div (by omega : 0 < 2 * m + 2)]
    have hrem : 3 / (2 * m + 2) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rw [hceil]
  have hdim : (2 * m - 2) * (4 - 1 + (m - 1) + m) < 4 * m * m := by
    zify [show 2 ≤ 2 * m by omega, show 1 ≤ m by omega]
    nlinarith
  obtain ⟨U₁, hU₁_open, hU₁_dense, hU₁_gt⟩ :=
    dense_open_cprank_gt_of_dim_lt (m₁ := 4) (m₂ := m) (m₃ := m) (r := 2 * m - 2)
      (by omega) (by omega) hdim
  obtain ⟨U₂, hU₂_open, hU₂_dense, hU₂_le⟩ :=
    dense_open_cprank_le_of_surjective_deriv (FourSlices.fourBase m) (FourSlices.rankParamDeriv_fourBase_surjective hm)
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open,
    hU₁_dense.inter_of_isOpen_left hU₂_dense hU₁_open, ?_⟩
  intro T ⟨hT1, hT2⟩
  have hgt := hU₁_gt T hT1
  have hle := hU₂_le T hT2
  omega


end Arxiv.Arxiv0805_3777
