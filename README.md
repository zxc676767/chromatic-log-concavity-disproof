# Disproof of the Chromatic Log-Derivative Conjecture, Exact Half-Plane Characterization, and Bridge-Chain Amplification

[![Lean 4.16.0](https://img.shields.io/badge/Lean-4.16.0-blue)](lean/)
[![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](lean/ChromaticDisproof.lean)
[![Zero Classical.choice](https://img.shields.io/badge/Classical.choice-0-brightgreen)](lean/ChromaticDisproof.lean)
[![Paper PDF](https://img.shields.io/badge/PDF-9%20pages-red)](paper.pdf)

Complete top-journal manuscript (`paper.tex`, `paper.pdf`) and **zero-dependency, zero-`sorry`, zero-`Classical.choice` Lean 4.16.0 formalization** (`23` kernel-audited theorems, `22` literally zero-axiom!) refuting the 2021 chromatic log-derivative conjecture of Dong, Ge, Gong, Ning, Ouyang, and Tay (*J. Graph Theory* **96**, 343–360) for **every** derivative order $k \ge 2$ (including log-concavity $k=2$ itself).

## Main Results

1. **Theorem 1.1 (Universal Asymptotic Disproof for All $k \ge 2$ and All $p \ge 3$):**
   On generalized theta graphs $\Theta_{s,p}$ (subcubic $\Delta=3$, planar, 2-connected, bipartite, series-parallel), as $s\to\infty$ along $x=-c/s$, the rescaled log-chromatic polynomial converges in $C^\infty((0,\infty))$ to $g_p(c)=(2-p)\ln c + (p-1)\ln(e^c-1) + \ln(e^c+p-1)$ with $(-1)^k g_p^{(k)}(c) = \frac{(p-2)(k-1)!}{c^k} + O_k(e^{-c}) > 0$.

2. **Theorem 1.2 (Explicit Small Counterexamples for $k=2,3,4,5$):**
   Exact zero-axiom Lean-certified counterexamples: $k=2$ on $\Theta_{19,4}$ ($n=74$), bipartite $\Theta_{16,5}$ ($n=77$), bipartite $\Theta_{14,6}$ ($n=80$), subcubic $\Theta_{35,3}$ ($n=104$); $k=3$ on $\Theta_{8,5}$ ($n=37$); $k=4$ on $\Theta_{7,4}$ ($n=26$); and $k=5$ at the integer point $x=-1$ on subcubic bipartite $\Theta_{8,3}$ ($n=23$).

3. **Theorem 1.3 (Exact Half-Plane Characterization via Pringsheim's Theorem):**
   Fixed-$x$ eventual negativity ($\forall x<0\ \exists K(x)\ \forall k\ge K(x),\ f_G^{(k)}(x)<0$) holds **if and only if** every chromatic root of $G$ satisfies $\operatorname{Re}(r) \ge 0$.

4. **Theorem 1.4 (Chromatic Exponential Trace Law & Two-Regime Separation):**
   Along linear rays $x = -ck$, $\lim_{k\to\infty}\frac{-(ck)^k}{(k-1)!} f_G^{(k)}(-ck) = \mathcal{E}_G(1/c) := \sum_{j=1}^n e^{-r_j/c}$. On $14$-vertex planar $\Theta_{5,3}$ and $\Theta_{4,4}$, all $13$ nonzero roots lie strictly in $\{\operatorname{Re}(r)>0\}$ (Routh–Hurwitz certified), yet $\mathcal{E}_{\Theta_{5,3}}(3) < -\frac{1}{10} < 0$.

5. **Theorem 1.5 (Bridge-Chain Amplification, Outerplanar $k=2$ Failure, & $c_{\mathrm{opt}} > 20/87$):**
   Joining $m$ copies of $G$ in a chain by $m-1$ bridges preserves $\Delta(G)$, planarity, outerplanarity, and bipartiteness, replacing $\mathcal{E}_G(\tau)$ by the reduced trace $\widetilde{\mathcal{E}}_G(\tau) = \mathcal{E}_G(\tau) - (1-e^{-\tau})$:
   - **3-line elementary $k=2$ outerplanar disproof:** For every $s\ge 10$ (starting at $C_{10}$), bridge-chains $C_s^{(m)}$ (outerplanar, bipartite, $\Delta=3$, all roots on $|z-1|=1$ with $\operatorname{Re}(r) > 0.233$) violate $k=2$ log-concavity; and $\sup_{\Delta(G)=3,\,x<0} f_G^{(k)}(x) = +\infty$ within connected planar subcubic graphs.
   - **Sharp Lean-certified bounds on Ning–Yang's constant $c_{\mathrm{opt}}\le 3.01$:**
     - $c_{\mathrm{opt}}^{\mathrm{planar}} > \frac{2}{11} \approx 0.18181$ via $8$-vertex planar series-parallel $\Theta_{3,3}$;
     - $c_{\mathrm{opt}} > \frac{20}{87} \approx 0.22988$ via the $10$-vertex **Petersen graph minus one edge** $P_{10}-e$ (whose chromatic polynomial is verified directly from its $14$ edges by exact deletion-contraction in Lean 4!).

## Verification

```bash
cd lean
lake build
```
All `23` theorems in [`lean/ChromaticDisproof.lean`](lean/ChromaticDisproof.lean) pass `#print axioms` with `0 sorry`, `0 Classical.choice`, and `0` custom axioms.
