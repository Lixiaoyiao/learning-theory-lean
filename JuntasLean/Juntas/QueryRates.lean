import Juntas.QueryScale

noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {k : ℕ → ℕ} {a b : ℝ} {f g : ℕ → ℝ}

theorem AtRate.le (h : AtRate k a f) (hn : ∀ᶠ u in atTop, 0 ≤ g u)
    (hf : ∀ᶠ u in atTop, g u ≤ f u) : AtRate k a g :=
  h.mono le_rfl (by
    filter_upwards [hn,hf] with u hu hh
    rw [abs_of_nonneg hu]; exact hh.trans (le_abs_self _))

theorem AtRate.weaken (h : AtRate k a f) (ha : a ≤ b) : AtRate k b f :=
  h.mono ha (Eventually.of_forall (fun _ => le_rfl))

theorem AtRate.mul_zero (hf : AtRate k a f) (hg : AtRate k 0 g) :
    AtRate k a (fun u => f u*g u) := by simpa only [add_zero] using hf.mul hg

theorem AtRate.zero_mul (hf : AtRate k 0 f) (hg : AtRate k a g) :
    AtRate k a (fun u => f u*g u) := by simpa only [zero_add] using hf.mul hg

theorem AtRate.squeeze (h : Regime k) (hf : AtRate k a f) (hg : AtRate k b g)
    (ha : a+b < 0) : Tendsto (fun u => f u*g u) atTop (𝓝 0) :=
  (hf.mul hg).vanish h ha

theorem Regime.constant (h : Regime k) (a : ℝ) : AtRate k 0 (fun _ => a) := by
  intro ε he
  simp only [zero_add]
  exact (tendsto_exp_atTop.comp (h.scale_tends.const_mul_atTop he)).eventually
    (eventually_ge_atTop |a|)

theorem Regime.population (h : Regime k) : AtRate k 0 (fun u => (Decoding.population u:ℝ)) := by
  intro ε he
  filter_upwards [(tendsto_natCast_atTop_atTop.comp h.grows).eventually
    (eventually_ge_atTop (1/ε))] with u hu
  change 1/ε ≤ (k u:ℝ) at hu
  have hn : 0 < Decoding.population u := by unfold Decoding.population; positivity
  rw [abs_of_nonneg (by positivity),zero_add,budget,← log_le_iff_le_exp (by positivity),
    scale,← mul_assoc]
  exact le_mul_of_one_le_left (sizeLog_nonneg u) (by
    rw [div_le_iff₀ he] at hu; linarith)

theorem budget_linear (r : ℝ) : AtRate k 0 (fun u => exp (r*k u)) := by
  intro ε he
  filter_upwards [sizeLog_tends.eventually (eventually_ge_atTop (r/ε))] with u hu
  rw [budget,scale,zero_add,abs_of_pos (exp_pos _),exp_le_exp,mul_left_comm]
  rw [div_le_iff₀ he] at hu
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem linear_power (q : ℕ) (hq : 0 < q) :
    AtRate k 0 (fun u => (q:ℝ)^(k u)) := by
  have hh := budget_linear (k := k) (log q)
  have he (u : ℕ) : exp (log q*k u) = (q:ℝ)^(k u) := by
    rw [mul_comm,exp_nat_mul,exp_log (by positivity)]
  simpa only [he] using hh

theorem Regime.k_rate (h : Regime k) : AtRate k 0 (fun u => (k u:ℝ)) :=
  h.population.le (Eventually.of_forall (fun _ => by positivity))
    (h.fits.mono (fun u hu => by exact_mod_cast hu.trans (population_size u)))

theorem rate_exact {k : ℕ → ℕ} (a : ℝ) :
    AtRate k a (fun u => budget u (k u) a) :=
  AtRate.of_bound (Eventually.of_forall (fun _ => (abs_of_pos (exp_pos _)).le))

theorem rate_param {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 a)) :
    AtRate k a (fun u => budget u (k u) (p u)) := by
  intro ε he
  filter_upwards [hp.eventually (gt_mem_nhds (show a < a+ε by linarith))] with u hu
  rw [abs_of_pos (show 0 < budget u (k u) (p u) from exp_pos _)]
  exact budget_mono _ _ (le_of_lt hu)

end Juntas.Decoding
