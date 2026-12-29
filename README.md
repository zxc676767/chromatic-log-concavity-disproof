# Disproof of the Chromatic Log-Derivative Conjecture of Dong–Ge–Gong–Ning–Ouyang–Tay and Exact Half-Plane Characterization

Research manuscript ([`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf)) and self-contained, zero-dependency, zero-`sorry` **Lean 4.16.0** formal verification ([`lean/`](lean/)) refuting the 2021 conjecture of Dong, Ge, Gong, Ning, Ouyang, and Tay (*J. Graph Theory* **96**, 343–359) for **every** derivative order $k \ge 2$ — including log-concavity ($k = 2$) itself.

## Main Results

1. **Universal Asymptotic Disproof for All $k \ge 2$ and All $p \ge 3$ (Theorem 1.1):** For every generalized theta graph $\Theta_{s,p}$ ($p \ge 3$, planar, $2$-connected, series-parallel, subcubic when $p=3$, bipartite when $s$ is even), as $s \to \infty$ with $x = -c/s$,
   $$\frac{1}{s^k}\frac{d^k}{dx^k}\ln\bigl[(-1)^n P(\Theta_{s,p}, x)\bigr]\Big|_{x=-c/s} \;\longrightarrow\; (-1)^k g_p^{(k)}(c) = \frac{(p-2)(k-1)!}{c^k} + O_{p,k}(e^{-c}) > 0$$
   for all sufficiently large $c$, where $g_p(c) = (2-p)\ln c + (p-1)\ln(e^c-1) + \ln(e^c+p-1)$. Thus **every** $k \ge 2$ fails on an infinite family of subcubic ($\Delta=3$) planar bipartite graphs.
2. **Explicit Small Counterexamples (Theorem 1.2):**
   - **$k = 2$ (Failure of log-concavity itself):** $\Theta_{19,4}$ ($n=74, \Delta=4$) at $x=-3/20$; bipartite $\Theta_{16,5}$ ($n=77, \Delta=5$) at $x=-1/6$; bipartite $\Theta_{14,6}$ ($n=80, \Delta=6$) at $x=-1/5$; subcubic $\Theta_{35,3}$ ($n=104, \Delta=3$) at $x=-2/25$.
   - **$k = 3$:** bipartite $\Theta_{8,5}$ ($n=37$) at $x=-1/2$.
   - **$k = 4$:** $\Theta_{7,4}$ ($n=26$) at $x=-4/5$.
   - **$k = 5$ at integer $x = -1$:** subcubic bipartite $\Theta_{8,3}$ ($n=23, \Delta=3$).
3. **Exact Half-Plane Characterization via Pringsheim's Theorem (Theorem 1.3):** Eventual negativity ($\forall x<0\ \exists K(x)\ \forall k\ge K(x),\ f_G^{(k)}(x)<0$) holds **if and only if** every chromatic root $r$ of $G$ satisfies $\operatorname{Re}(r)\ge 0$. Any graph with a root $r_*$ in $\{\operatorname{Re}(z)<0\}$ fails for infinitely many $k$ on the entire unbounded ray $(-\infty, |r_*|^2/(2\operatorname{Re}(r_*)))$, proving that the linear $k$-factor in Yang (`arXiv:2603.07510`) and Ning–Yang (`arXiv:2604.13221`) is unavoidable.

## Machine-Checked Verification (Lean 4.16.0)

| Module | Certified Theorems | Axioms |
|---|---|---|
| [`ThetaCertificates.lean`](lean/ChromaticDisproof/ThetaCertificates.lean) | `stanley_check_C4_C6`, `disproof_k2_theta19_4`, `disproof_k2_theta16_5_bipartite`, `disproof_k2_theta14_6_bipartite`, `disproof_k2_subcubic_theta35_3`, `disproof_k3_theta8_5`, `disproof_k4_theta7_4`, `disproof_k5_theta8_3_integer_x_neg1`, `asymptotic_g3_second_deriv_pos_at_2` | **Zero axioms** (`decide`) |
| [`HalfPlaneAlgebra.lean`](lean/ChromaticDisproof/HalfPlaneAlgebra.lean) | `mul_bTilde_eq`, `mul_aTilde_eq`, `complex_dist_sq_diff`, `pringsheim_disk_halfplane_iff`, `nonneg_real_part_strictly_farther` | Only `[propext]` (100% constructive, no `Classical.choice`) |

```bash
cd lean
lake build
```
