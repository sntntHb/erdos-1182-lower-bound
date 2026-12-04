#!/usr/bin/env python3
"""
Independent Pure-Stdlib Verification Suite for Erdős Problem #1182 Lower Bound (v3.0.0)
=======================================================================================

Verifies:
  Suite 1: Single-host core reduction (leaf stripping & adjacent degree-2 contraction,
           covering both x != y and x == y) across K3-free hosts.
  Suite 2: Constructive embedding algorithm (Cases 1, 2, 3_1, 3_2_free, 3_2_win with
           sliding window over I_rem and exact Kuhn bipartite matching) on minimal cores
           against adversarial K3-free hosts.
  Suite 3: Exact Abel A_+ Nat unit tests (16,800 cases), exhaustive k=1..20 discrete
           tuples (381,500 tuples with true D^2), exact 17-scale FastPoly cone certificates
           (RegA=27, RegB=73), and exact crossing checks (F(22) >= 26, n >= 56 beating 7/6 n,
           n >= 254 beating 13/11 n, n >= 1243 beating 32/27 n, n >= 2067 beating 639/539 n).
"""

from collections import deque
import math
import random


def is_triangle_free(adj):
    n = len(adj)
    for a in range(n):
        nbrs = [b for b in range(a + 1, n) if adj[a][b]]
        for i in range(len(nbrs)):
            b = nbrs[i]
            for j in range(i + 1, len(nbrs)):
                if adj[b][nbrs[j]]:
                    return False
    return True


def is_connected(n, edges):
    if n == 0:
        return False
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == n


def check_embedding(m, edges, R_adj, phi):
    assert len(phi) == m, f"expected length {m}, got {len(phi)}"
    assert len(set(phi)) == m, "embedding not injective"
    for u, v in edges:
        assert not R_adj[phi[u]][phi[v]], f"edge ({u},{v}) mapped to edge ({phi[u]},{phi[v]}) of R"


def max_independent_set(R_adj):
    """Exact max independent set for moderate p via Bron-Kerbosch on R^c, or greedy+swap for larger p."""
    p = len(R_adj)
    # Complement adjacency bitmasks
    comp = [0] * p
    for u in range(p):
        m = 0
        for v in range(p):
            if u != v and not R_adj[u][v]:
                m |= 1 << v
        comp[u] = m

    if p <= 45:
        best = []

        def bk(cand, cur):
            nonlocal best
            if len(cur) + cand.bit_count() <= len(best):
                return
            if cand == 0:
                if len(cur) > len(best):
                    best = list(cur)
                return
            # Pick pivot with max neighbors in cand to prune heavily
            best_u = -1
            best_deg = -1
            c = cand
            while c:
                lsb = c & -c
                u = lsb.bit_length() - 1
                c ^= lsb
                d = (cand & comp[u]).bit_count()
                if d > best_deg:
                    best_deg = d
                    best_u = u
            ext = cand & ~comp[best_u]
            while ext:
                lsb = ext & -ext
                v = lsb.bit_length() - 1
                ext ^= lsb
                bk(cand & comp[v], cur + [v])
                cand &= ~(1 << v)

        bk((1 << p) - 1, [])
        return best
    raise ValueError("Use explicit alpha construction for p > 45")


def build_blowup_C5(sizes):
    assert len(sizes) == 5
    p = sum(sizes)
    adj = [[False] * p for _ in range(p)]
    groups = []
    idx = 0
    for s in sizes:
        groups.append(list(range(idx, idx + s)))
        idx += s
    for i in range(5):
        j = (i + 1) % 5
        for u in groups[i]:
            for v in groups[j]:
                adj[u][v] = adj[v][u] = True
    return adj


def build_andrasfai(r):
    """Andrasfai graph And(r): vertices Z/(3r-1)Z, edge if diff = +-1 (mod 3) and diff != 0."""
    p = 3 * r - 1
    adj = [[False] * p for _ in range(p)]
    for u in range(p):
        for v in range(u + 1, p):
            d = abs(u - v)
            # Standard And(r): vertices on cycle, u~v iff |u-v| ≡ 1 (mod 3)? Wait: for And(2)=C5 (p=5): diffs 1,4 -> 1%3=1, 4%3=1.
            # Actually standard And(r) connects u,v iff (u - v) % (3r-1) is in {r, r+1, ..., 2r-1}?
            # Wait: for r=2, p=5: {2,3} has triangle-free Mobius ladder / C5! For r=3, p=8: diffs {3,4,5} -> Mobius ladder M8!
            dmin = min(d, p - d)
            if r <= dmin <= 2 * r - 1:
                adj[u][v] = adj[v][u] = True
    assert is_triangle_free(adj)
    return adj


def build_clebsch():
    """Clebsch graph on 16 vertices (4-regular? No, 5-regular triangle-free, alpha=5)."""
    # Halved 5-cube / Cayley on Z2^4? Easier: Z2^5 / {0,11111} -> 16 vertices, edge iff Hamming weight 1 or 4.
    verts = [v for v in range(16)]
    adj = [[False] * 16 for _ in range(16)]
    for u in range(16):
        for v in range(u + 1, 16):
            # Complement of folded 5-cube gives 5-regular triangle-free Clebsch:
            # Two cosets {x, x^31} adjacent iff x^y has weight 2 or 3? Weight 1 or 4 has triangles? Wait:
            # Folded 5-cube has weight 1 (deg 5), triangle-free, alpha = ? Let's check folded 5-cube!
            w = (u ^ v).bit_count()
            if w == 4: # Wait: in Z2^4, edges of weight 4? No, in Z2^4 subset of Z2^5 with even parity:
                pass
    # Direct standard Clebsch construction: 16 subsets of Z2^5 with even parity, modulo {0,1}^5:
    # Even simpler: 16 vertices in Z2^4; connect u,v iff (u^v) in {(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1)}!
    gens = [1, 2, 4, 8, 15]
    for u in range(16):
        for v in range(u + 1, 16):
            if (u ^ v) in gens:
                adj[u][v] = adj[v][u] = True
    assert is_triangle_free(adj)
    return adj


def random_maximal_k3_free(p, seed):
    rng = random.Random(seed)
    adj = [[False] * p for _ in range(p)]
    pairs = [(u, v) for u in range(p) for v in range(u + 1, p)]
    rng.shuffle(pairs)
    for u, v in pairs:
        # Check common neighbor
        ok = True
        for w in range(p):
            if adj[u][w] and adj[v][w]:
                ok = False
                break
        if ok:
            adj[u][v] = adj[v][u] = True
    assert is_triangle_free(adj)
    return adj


# ---------------------------------------------------------------------------
# Suite 1: Core reduction + single-host lifting
# ---------------------------------------------------------------------------
def lift_leaf(G_edges, v_leaf, x_nbr, G_sub_edges, phi_sub, R_adj):
    used = set(phi_sub.values())
    p = len(R_adj)
    ax = phi_sub[x_nbr]
    for cand in range(p):
        if cand not in used and not R_adj[ax][cand]:
            phi = dict(phi_sub)
            phi[v_leaf] = cand
            return phi
    raise AssertionError("Leaf lifting failed!")


def lift_adj_deg2(u1, u2, x, y, w_node, phi_sub, R_adj):
    used = set(phi_sub.values())
    p = len(R_adj)
    U = [z for z in range(p) if z not in used]
    a = phi_sub[x]
    b = phi_sub[y]
    c = phi_sub[w_node]
    S1 = [z for z in U if R_adj[c][z]]
    S2 = [z for z in U if not R_adj[c][z]]
    # B1
    for z in S2:
        if not R_adj[a][z]:
            phi = dict(phi_sub)
            del phi[w_node]
            phi[u1] = z
            phi[u2] = c
            return phi
    # B2
    for z in S2:
        if not R_adj[b][z]:
            phi = dict(phi_sub)
            del phi[w_node]
            phi[u1] = c
            phi[u2] = z
            return phi
    # B3
    W1 = [z for z in S1 if not R_adj[a][z]]
    W2 = [z for z in S1 if not R_adj[b][z]]
    for w1 in W1:
        for w2 in W2:
            if w1 != w2:
                assert not R_adj[w1][w2]
                phi = dict(phi_sub)
                del phi[w_node]
                phi[u1] = w1
                phi[u2] = w2
                return phi
    raise AssertionError("Adjacent deg-2 lifting failed!")


def suite_1_core_reduction():
    print("[Suite 1] Verifying leaf stripping & adjacent deg-2 contraction lifting...")
    rng = random.Random(2026)
    hosts = [
        ("And(4)", build_andrasfai(4)),
        ("And(6)", build_andrasfai(6)),
        ("C5(3,3,3,3,3)", build_blowup_C5([3, 3, 3, 3, 3])),
        ("C5(3,4,4,4,4)", build_blowup_C5([3, 4, 4, 4, 4])),
        ("MaxK3Free(15)", random_maximal_k3_free(15, 7)),
        ("MaxK3Free(19)", random_maximal_k3_free(19, 13)),
    ]
    tested = 0
    for name, R in hosts:
        p = len(R)
        assert p % 2 == 1
        n = (p + 1) // 2
        degs = [sum(R[v]) for v in range(p)]
        if max(degs) > n - 2:
            continue
        # Repeatedly generate random connected G' on m <= n - 1, embed into R^c, then attach
        # either a leaf OR an adjacent deg-2 pair (with both x != y and x == y) and lift!
        for trial in range(40):
            # Build random tree + small excess on n-1 vertices and embed via greedy/MIS
            m_sub = rng.randint(4, n - 1)
            edges_sub = [(i, rng.randint(0, i - 1)) for i in range(1, m_sub)]
            I = max_independent_set(R)
            if len(I) >= m_sub:
                phi_sub = {i: I[i] for i in range(m_sub)}
            else:
                # Try greedy / randomized embedding of G'
                phi_sub = None
                for _ in range(100):
                    cand = {}
                    verts = list(range(m_sub))
                    used = set()
                    ok = True
                    for v in verts:
                        nbrs = [u for a, b in edges_sub for u in ([b] if a == v else ([a] if b == v else []))]
                        choices = [z for z in range(p) if z not in used and all(not R[cand[u]][z] for u in nbrs if u in cand)]
                        if not choices:
                            ok = False
                            break
                        pick = rng.choice(choices)
                        cand[v] = pick
                        used.add(pick)
                    if ok:
                        phi_sub = cand
                        break
                if phi_sub is None:
                    continue

            # Test leaf attachment
            x = rng.randrange(m_sub)
            v_leaf = m_sub
            phi_leaf = lift_leaf(edges_sub + [(x, v_leaf)], v_leaf, x, edges_sub, phi_sub, R)
            check_embedding(m_sub + 1, edges_sub + [(x, v_leaf)], R, [phi_leaf[i] for i in range(m_sub + 1)])
            tested += 1

            # Test adjacent deg-2 contraction lifting (x == y case and x != y case if possible)
            w_node = rng.randrange(m_sub)
            w_nbrs = [u for a, b in edges_sub for u in ([b] if a == w_node else ([a] if b == w_node else []))]
            if len(w_nbrs) >= 1:
                x_n = w_nbrs[0]
                y_n = w_nbrs[1] if len(w_nbrs) >= 2 else w_nbrs[0]
                if x_n == y_n and len(w_nbrs) == 1:
                    # Contracted K3! Original had triangle (x_n, u1, u2) attached at x_n!
                    u1, u2 = w_node, m_sub
                    # Remaining edges of w_node other than x_n: none!
                    G_full = [e for e in edges_sub if w_node not in e] + [(x_n, u1), (u1, u2), (u2, x_n)]
                    phi_c = lift_adj_deg2(u1, u2, x_n, x_n, w_node, phi_sub, R)
                    check_embedding(m_sub + 1, G_full, R, [phi_c[i] for i in range(m_sub + 1)])
                    tested += 1
                else:
                    # Pick two distinct neighbors or partition w_nbrs; easiest: take a deg-2 vertex w_node with neighbors x_n != y_n
                    if len(w_nbrs) == 2 and w_nbrs[0] != w_nbrs[1]:
                        x_n, y_n = w_nbrs[0], w_nbrs[1]
                        u1, u2 = w_node, m_sub
                        G_full = [e for e in edges_sub if w_node not in e] + [(x_n, u1), (u1, u2), (u2, y_n)]
                        phi_c = lift_adj_deg2(u1, u2, x_n, y_n, w_node, phi_sub, R)
                        check_embedding(m_sub + 1, G_full, R, [phi_c[i] for i in range(m_sub + 1)])
                        tested += 1
    assert tested >= 50, f"Too few Suite 1 lifts tested: {tested}"
    print(f"  -> Passed ({tested} constructive leaf & adj-deg-2 lifts across K3-free hosts).")


# ---------------------------------------------------------------------------
# Suite 2: Full constructive core embedding algorithm (Cases 1, 2, 3a, 3b, 3c)
# ---------------------------------------------------------------------------
def kunh_max_matching(nL, adjL):
    """Exact maximum bipartite matching."""
    matchR = {}
    for u in range(nL):
        seen = set()

        def dfs(x):
            for y in adjL[x]:
                if y in seen:
                    continue
                seen.add(y)
                if y not in matchR or dfs(matchR[y]):
                    matchR[y] = x
                    return True
            return False

        dfs(u)
    return {u: y for y, u in matchR.items()}


def embed_v3_elementary(t, edges_V3, R_adj):
    """Elementary 5-line proof R(K3, F) <= |V(F)| + 2*e(F)."""
    p = len(R_adj)
    I = max_independent_set(R_adj)
    M = len(I)
    if M >= t:
        return {i: I[i] for i in range(t)}
    adjF = [set() for _ in range(t)]
    for u, v in edges_V3:
        adjF[u].add(v)
        adjF[v].add(u)
    order = sorted(range(t), key=lambda v: len(adjF[v]), reverse=True)
    phi = {}
    used = set()
    for idx in range(M):
        v = order[idx]
        phi[v] = I[idx]
        used.add(I[idx])
    for idx in range(M, t):
        v = order[idx]
        for cand in range(p):
            if cand not in used and all(not R_adj[cand][phi[u]] for u in adjF[v] if u in phi):
                phi[v] = cand
                used.add(cand)
                break
        assert v in phi, "ramsey_K3_le_v_add_two_e failed!"
    return phi


def embed_core_constructive(ell, V3, S2, edges_V3, S2_nbrs, R_adj, rng):
    """
    Constructively embed minimal core H on ell vertices into R^c
    using Cases 1, 2, 3_1, 3_2_free, 3_2_win whenever p >= 11*k.
    Mirrors core_embeds_of_p_ge_11k in Erdos1182LowerBound.lean.
    """
    p = len(R_adj)
    I = max_independent_set(R_adj)
    M = len(I)
    if M >= ell:
        return "Case1", {v: I[v] for v in range(ell)}

    if 2 * M <= p - ell:
        # Case 2
        idx_map = {v: i for i, v in enumerate(V3)}
        e_sub = [(idx_map[u], idx_map[v]) for u, v in edges_V3]
        phi_sub = embed_v3_elementary(len(V3), e_sub, R_adj)
        phi = {V3[i]: phi_sub[i] for i in range(len(V3))}
        used = set(phi.values())
        for u in S2:
            a, b = S2_nbrs[u]
            for cand in range(p):
                if cand not in used and not R_adj[cand][phi[a]] and not R_adj[cand][phi[b]]:
                    phi[u] = cand
                    used.add(cand)
                    break
            assert u in phi
        return "Case2", phi

    # Case 3: p - ell < 2 * M and M < ell
    r = ell - M
    I_set = set(I)
    W = [y for y in range(p) if y not in I_set]
    ufn = {x: sum(1 for y in W if not R_adj[x][y]) for x in I}
    I_free = [x for x in I if ufn[x] >= ell]
    I_rem = [x for x in I if ufn[x] < ell]
    m_f = len(I_free)
    t = len(V3)

    if m_f >= t - 1:
        # Subcase 3.1: embed at least t - 1 vertices of V3 into I_free
        k_f = min(t, m_f)
        phi = {V3[i]: I_free[i] for i in range(k_f)}
        for idx, v in enumerate(V3[k_f:]):
            phi[v] = I_rem[idx]
        adjL = []
        for u in S2:
            a, b = phi[S2_nbrs[u][0]], phi[S2_nbrs[u][1]]
            adjL.append([y for y in W if not R_adj[a][y] and not R_adj[b][y]])
        matching = kunh_max_matching(len(S2), adjL)
        assert len(matching) >= r, f"Matching size {len(matching)} < r={r} in Case3_1"
        chosen = list(matching.items())[:r]
        chosen_u = set()
        for idx_u, y in chosen:
            u = S2[idx_u]
            phi[u] = y
            chosen_u.add(u)
        rem_I = [x for x in I if x not in set(phi.values())]
        rem_S = [u for u in S2 if u not in chosen_u]
        assert len(rem_S) == len(rem_I)
        for u, x in zip(rem_S, rem_I):
            phi[u] = x
        return "Case3_1", phi

    # Subcase 3.2: m_f <= t - 2, j := t - m_f >= 2
    j = t - m_f
    dS2 = {v: sum(1 for u in S2 if v in S2_nbrs[u]) for v in V3}
    V3_s = sorted(V3, key=lambda v: dS2[v], reverse=True)
    H_free = V3_s[:m_f]
    H_rem = V3_s[m_f:]
    phi_free = {H_free[i]: I_free[i] for i in range(m_f)}
    H_rem_set = set(H_rem)
    S_in = [u for u in S2 if S2_nbrs[u][0] in H_rem_set and S2_nbrs[u][1] in H_rem_set]
    S_in_set = set(S_in)
    S_free = [u for u in S2 if u not in S_in_set]
    st = len(S_free)
    I_s = sorted(I_rem, key=lambda x: ufn[x], reverse=True)

    if st >= r:
        phi = dict(phi_free)
        for i, v in enumerate(H_rem):
            phi[v] = I_s[i]
        adjL = []
        for u in S_free:
            a, b = phi[S2_nbrs[u][0]], phi[S2_nbrs[u][1]]
            adjL.append([y for y in W if not R_adj[a][y] and not R_adj[b][y]])
        matching = kunh_max_matching(len(S_free), adjL)
        assert len(matching) >= r, f"Matching size {len(matching)} < r={r} in Case3_2_free"
        chosen = list(matching.items())[:r]
        chosen_u = set()
        for idx_u, y in chosen:
            u = S_free[idx_u]
            phi[u] = y
            chosen_u.add(u)
        rem_I = [x for x in I if x not in set(phi.values())]
        rem_S = [u for u in S2 if u not in chosen_u]
        assert len(rem_S) == len(rem_I)
        for u, x in zip(rem_S, rem_I):
            phi[u] = x
        return "Case3_2_free", phi

    # Sliding window search over I_s (r' = r - st >= 1)
    r_prime = r - st
    q = len(I_s)
    best_phi = None
    best_mat = None
    for a in range(q - j + 1):
        win = I_s[a : a + j]
        # Try identity, reversal, and random injections H_rem -> win
        cands = [list(win), list(reversed(win))]
        for _ in range(80):
            perm = list(win)
            rng.shuffle(perm)
            cands.append(perm)
        for perm in cands:
            phi_cand = dict(phi_free)
            for v, x in zip(H_rem, perm):
                phi_cand[v] = x
            adjL_in = []
            for u in S_in:
                a_v, b_v = phi_cand[S2_nbrs[u][0]], phi_cand[S2_nbrs[u][1]]
                adjL_in.append([y for y in W if not R_adj[a_v][y] and not R_adj[b_v][y]])
            mat_in = kunh_max_matching(len(S_in), adjL_in)
            if len(mat_in) >= r_prime:
                best_phi = phi_cand
                best_mat = mat_in
                break
        if best_phi is not None:
            break

    assert best_phi is not None, "Sliding window averaging guarantees embedding in Case3_2_win!"
    phi = best_phi
    chosen_u = set()
    used_W = set()
    for idx_u, y in list(best_mat.items())[:r_prime]:
        u = S_in[idx_u]
        phi[u] = y
        chosen_u.add(u)
        used_W.add(y)
    # Greedily extend over S_free (every u in S_free has W-deg >= r > len(used_W))
    for u in S_free:
        if len(chosen_u) >= r:
            break
        a_v, b_v = phi[S2_nbrs[u][0]], phi[S2_nbrs[u][1]]
        for y in W:
            if y not in used_W and not R_adj[a_v][y] and not R_adj[b_v][y]:
                phi[u] = y
                chosen_u.add(u)
                used_W.add(y)
                break
    assert len(chosen_u) == r
    rem_I = [x for x in I if x not in set(phi.values())]
    rem_S = [u for u in S2 if u not in chosen_u]
    assert len(rem_S) == len(rem_I)
    for u, x in zip(rem_S, rem_I):
        phi[u] = x
    return "Case3_2_win", phi


def suite_2_core_embedding():
    print("[Suite 2] Verifying constructive core embedding (Cases 1, 2, 3_1, 3_2_free, 3_2_win)...")
    rng = random.Random(1182)
    counts = {}

    # Build minimal core examples with k = 1, 2, 3 (e.g. K4 subdivisions, Petersen subdivisions, etc.)
    def make_minimal_core(t, edges_V3):
        # Subdivide EVERY edge of V3 once? Wait: in a minimal core, deg_H(v)>=3 for v in V3,
        # S2 has deg 2 with both neighbors in V3.
        # Easiest: start from a multigraph with deg >= 3 on V3 (e.g. triple edge on t=2 -> k=1, ell=5;
        # or K4 with all edges subdivided -> t=4, e3=0, s=6, k=2, ell=10;
        # or K4 with 2 non-subdivided edges + 4 subdivided + 1 extra subdivided -> t=4, k=3).
        S2_pairs = []
        # Ensure deg >= 3 on every v in V3
        adjV3_deg = [0] * t
        for u, v in edges_V3:
            adjV3_deg[u] += 1
            adjV3_deg[v] += 1
        S2_list = []
        # Add subdivided edges until all v in V3 have deg >= 3 and graph is connected
        base_pairs = list(edges_V3)
        # If no edges_V3, make a spanning path of subdivided edges
        if t == 2:
            S2_pairs = [(0, 1), (0, 1), (0, 1)]
        else:
            for i in range(t):
                for j in range(i + 1, t):
                    S2_pairs.append((i, j))
        V3 = list(range(t))
        S2 = list(range(t, t + len(S2_pairs)))
        S2_nbrs = {t + idx: pair for idx, pair in enumerate(S2_pairs)}
        ell = t + len(S2)
        all_edges = list(edges_V3)
        for u, (a, b) in S2_nbrs.items():
            all_edges.append((u, a))
            all_edges.append((u, b))
        k = len(all_edges) - ell
        return ell, V3, S2, edges_V3, S2_nbrs, all_edges, k

    cores = [
        make_minimal_core(2, []),     # Theta graph: ell=5, k=1, t=2, s=3
        make_minimal_core(3, []),     # K3 doubled edges: ell=6, k=1, wait K3 subdivided has S2=3, deg=2 -> add 2 more? Wait:
        make_minimal_core(4, []),     # K4 subdivided: ell=10, t=4, s=6, k=2
        make_minimal_core(4, [(0, 1), (2, 3)]),  # ell=10, t=4, s=6, e3=2, k=4
    ]
    # Test core (ell=5, k=1, p>=11) on p=11,12 C5 blowups, And(4), Clebsch, and random K3-free
    ell, V3, S2, eV3, s2n, all_e, k = cores[0]
    p_min = 11 * k
    assert p_min == 11
    # Construct a Case3_1 host for k=1 (ell=5, t=2, p=11, alpha=4):
    # Blowup of C5 [1, 3, 2, 3, 2] has alpha = 6 -> no; instead And(4) with one vertex's degree lowered
    # Actually C5 [2, 2, 2, 2, 3] has alpha=5 (Case1). Random K3-free on p=11..12 or bipartite+edge:
    # Take disjoint K_{4,7}? alpha=7. Wait: take C5([2, 2, 2, 2, 3]) + delete 2 edges? Better: check random hosts on 11, 12, 22, 33!
    hosts_k1 = [
        build_blowup_C5([2, 2, 2, 2, 3]),  # p=11, alpha=5 (Case1)
        build_blowup_C5([2, 2, 3, 2, 2]),  # p=11, alpha=5 (Case1)
        build_andrasfai(4),                # p=11, alpha=4 (Case3_2_win)
        build_andrasfai(5),                # p=14, alpha=5
        build_clebsch(),                   # p=16, alpha=5 (Case2: 2*5 <= 16-5!)
    ]
    for seed in range(15):
        hosts_k1.append(random_maximal_k3_free(11, 90 + seed))
        hosts_k1.append(random_maximal_k3_free(12, 120 + seed))
    for R in hosts_k1:
        tag, phi = embed_core_constructive(ell, V3, S2, eV3, s2n, R, rng)
        check_embedding(ell, all_e, R, [phi[v] for v in range(ell)])
        counts[tag] = counts.get(tag, 0) + 1

    # Targeted Case3_1 host for k=1 (ell=5, t=2, p=11, M=4, W=7):
    # Start with And(4) (p=11, alpha=4) where I=[0, 1, 2, 3]? Wait: check a K3-free graph with alpha=4, max deg in I <= 2:
    # C5 blowup [1, 2, 2, 3, 3] has alpha=6; [2,2,2,2,3] alpha=5.
    # For k=2 (ell=10, t=4, s=6, p=22), a vertex x in I with ufn(x) >= 10 when M=9, W=13 needs deg_R(x) <= 3.
    ell2, V3_2, S2_2, eV3_2, s2n_2, all_e2, k2 = cores[2]  # ell=10, k=2, p>=22
    assert k2 == 2 and 11 * k2 == 22
    for p_host, base_seed, n_trials in [(22, 0, 35), (23, 300, 15)]:
        for seed in range(n_trials):
            R = random_maximal_k3_free(p_host, base_seed + seed)
            tag, phi = embed_core_constructive(ell2, V3_2, S2_2, eV3_2, s2n_2, R, rng)
            check_embedding(ell2, all_e2, R, [phi[v] for v in range(ell2)])
            counts[tag] = counts.get(tag, 0) + 1

    # Also test a k=3 core (K3,3 subdivided: ell=15, t=6, s=9, k=3 => p>=33) on p=33 random maximal K3-free graphs!
    S2_pairs_3 = [(i, (i + 1) % 6) for i in range(6)] + [(0, 3), (1, 4), (2, 5)]
    S2_3 = list(range(6, 15))
    s2n_3 = {6 + idx: pr for idx, pr in enumerate(S2_pairs_3)}
    all_e3 = []
    for u, (a, b) in s2n_3.items():
        all_e3.extend([(u, a), (u, b)])
    for seed in range(15):
        R = random_maximal_k3_free(33, seed + 500)
        tag, phi = embed_core_constructive(15, list(range(6)), S2_3, [], s2n_3, R, rng)
        check_embedding(15, all_e3, R, [phi[v] for v in range(15)])
        counts[tag] = counts.get(tag, 0) + 1

    # Targeted Case2 (disjoint Clebsch + Clebsch + And(4), p=43, alpha=14, ell=15, k=3)
    R_case2 = [[False] * 43 for _ in range(43)]
    for off, G_blk in [(0, build_clebsch()), (16, build_clebsch()), (32, build_andrasfai(4))]:
        for i in range(len(G_blk)):
            for j in range(len(G_blk)):
                R_case2[off + i][off + j] = G_blk[i][j]
    assert is_triangle_free(R_case2)
    tag2, phi2 = embed_core_constructive(15, list(range(6)), S2_3, [], s2n_3, R_case2, rng)
    assert tag2 == "Case2", f"Expected Case2, got {tag2}"
    check_embedding(15, all_e3, R_case2, [phi2[v] for v in range(15)])
    counts[tag2] = counts.get(tag2, 0) + 1

    # Targeted Case3_1 host for k=1 (ell=5, t=2, p=11): And(4) minus edges (0,5) and (0,6) -> alpha=4, ufn(0)=5 >= ell
    R_31 = [row[:] for row in build_andrasfai(4)]
    R_31[0][5] = R_31[5][0] = False
    R_31[0][6] = R_31[6][0] = False
    assert is_triangle_free(R_31)
    tag31, phi31 = embed_core_constructive(ell, V3, S2, eV3, s2n, R_31, rng)
    assert tag31 == "Case3_1", f"Expected Case3_1, got {tag31}"
    check_embedding(ell, all_e, R_31, [phi31[v] for v in range(ell)])
    counts[tag31] = counts.get(tag31, 0) + 1

    for req_tag in ["Case1", "Case2", "Case3_1", "Case3_2_free", "Case3_2_win"]:
        assert counts.get(req_tag, 0) > 0, f"Missing branch coverage for {req_tag} (counts={counts})"
    print(f"  -> Passed (all 5 branches covered: {counts}).")


# ---------------------------------------------------------------------------
# Suite 3: Exact Integer Verification of Abel A_+, Discrete Nat, 17-Scale FastPoly Cones & Crossings
# ---------------------------------------------------------------------------
def _p_add(a, b, sign=1):
    out = dict(a)
    for m, c in b.items():
        v = out.get(m, 0) + sign * c
        if v:
            out[m] = v
        else:
            out.pop(m, None)
    return out


def _p_sub(a, b):
    return _p_add(a, b, -1)


def _p_mul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            v = out.get(m, 0) + c1 * c2
            if v:
                out[m] = v
            else:
                out.pop(m, None)
    return out


def _p_const(c, nvars=5):
    return {(0,) * nvars: c} if c else {}


def _p_var(idx, nvars=5):
    t = [0] * nvars
    t[idx] = 1
    return {tuple(t): 1}


def _p_scale(c, a):
    return {m: c * v for m, v in a.items()} if c else {}


def _p_eval(p, vals):
    s = 0
    for e, c in p.items():
        t = c
        for ei, vi in zip(e, vals):
            if ei:
                t *= vi ** ei
        s += t
    return s


def _shift1(p, idx, delta):
    res = {}
    for e, c in p.items():
        ei = e[idx]
        if ei == 0:
            res[e] = res.get(e, 0) + c
        else:
            for k in range(ei + 1):
                coeff = c * math.comb(ei, k) * (delta ** (ei - k))
                ne = list(e)
                ne[idx] = k
                ne = tuple(ne)
                v = res.get(ne, 0) + coeff
                if v:
                    res[ne] = v
                else:
                    res.pop(ne, None)
    return res


def _restrict_zero(p, idx):
    return {e[:idx] + (0,) + e[idx + 1 :]: c for e, c in p.items() if e[idx] == 0}


def _neg_count(poly):
    return sum(1 for v in poly.values() if v < 0)


def suite_3_polynomials_and_bounds():
    print("[Suite 3] Verifying Abel A_+ bounds, exhaustive k=1..20 (43k<=4p), 17-scale FastPoly cones, and crossings...")

    # 3A. Exact unit test of Abel A_+ bounds across all (D, S_num, alpha, dt)
    unit_cases = 0
    for D in [1, 2, 3, 5, 7, 11]:
        for S_num in range(1, 2 * D + 3):
            for alpha in range(1, 16):
                for dt in range(0, 16):
                    unit_cases += 1
                    A_plus = 0
                    for m in range(1, (D * alpha) // S_num + 2):
                        Pm1 = 0 if m == 1 else min(alpha, (3 * m + dt) // 2)
                        val = D * Pm1 - S_num * m
                        if val > 0:
                            A_plus += val
                    if 2 * S_num >= 3 * D:
                        assert 2 * S_num * A_plus <= D * D * dt * alpha
                    else:
                        rhs = (6 * D * D - 4 * D * S_num) * alpha * alpha + 2 * D * S_num * alpha * (2 * dt + 3)
                        assert 12 * S_num * A_plus <= rhs

    # 3B. Exhaustive discrete Nat verification k = 1..20 (TRUE D^2)
    f_b1 = f_base = f_tail = f_i3 = 0
    checked_tuples = 0
    for k in range(1, 21):
        p = (43 * k + 3) // 4
        for dt in range(0, 2 * k - 1):
            t = 2 * k - dt
            if t < 2:
                continue
            for e3 in range(0, 3 * k - dt + 1):
                s = 3 * k - dt - e3
                ell = t + s
                M_lo = max(t + 1, (p - ell) // 2 + 1)
                M_hi = ell - 1
                for M in range(M_lo, M_hi + 1):
                    r = ell - M
                    w = p - M
                    dm = p - 2 * M
                    if dm <= 0:
                        continue
                    regB = 3 * M > p
                    d0 = 0 if regB else (p - 3 * M)
                    for st in range(0, r):
                        rp = r - st
                        sp = s - st
                        if rp <= d0 or sp < rp or rp < 2:
                            continue
                        j_min = max(2, (t * sp + s - 1) // s) if s > 0 else 2
                        for j in range(j_min, t + 1):
                            checked_tuples += 1
                            if regB:
                                m0 = (dm + 1) // 2
                                eps = 2 * m0 - dm
                                b2 = M - eps
                                D = 4 * b2 * j * (j - 1)
                                lhs0_num = sp * (j * j * (b2 * (dm + eps) + (dm - eps) ** 2) - 4 * b2 * j * dm)
                                S_num = 4 * sp * (j * (dm - eps) - b2)
                            else:
                                D = w * j * (j - 1)
                                lhs0_num = sp * (j * j * dm * dm - w * j * dm)
                                S_num = sp * (2 * j * dm - w)
                            Q0 = sp * (rp - 1)
                            if lhs0_num <= Q0 * D:
                                f_b1 += 1
                            if rp <= d0 + 1:
                                continue
                            alpha = rp - 1 - d0
                            beta = (M - t + 1 + d0) * d0
                            Qa = alpha * dm + beta
                            B0_num = lhs0_num - max(Q0, Qa) * D
                            if B0_num <= 0:
                                f_base += 1
                            if S_num * j < D * alpha:
                                f_tail += 1
                            d_slide = M - t
                            U_gap = ell - 1 - dm
                            if 2 * S_num >= 3 * D:
                                if D * dt * alpha * U_gap >= 3 * (d_slide + 1) * B0_num:
                                    f_i3 += 1
                            else:
                                lhs_i3 = U_gap * ((6 * D * D - 4 * D * S_num) * alpha * alpha + 2 * D * S_num * alpha * (2 * dt + 3))
                                rhs_i3 = 12 * S_num * (d_slide + 1) * B0_num
                                if lhs_i3 >= rhs_i3:
                                    f_i3 += 1
    assert f_b1 == 0 and f_base == 0 and f_tail == 0 and f_i3 == 0 and checked_tuples > 0

    # 3C. 17-scale FastPoly cone checks (c = 43/4, S = 17)
    S = 17
    c_den = 4
    C = lambda c: _p_const(c, 5)
    V = lambda i: _p_var(i, 5)

    uB0, dtB0, e3B0, zpB0, _ = [V(i) for i in range(5)]
    MB0 = _p_add(_p_add(_p_scale(20, uB0), _p_scale(86, dtB0)), _p_add(_p_scale(43, e3B0), _p_add(_p_scale(5, zpB0), C(63))))
    dmB0 = _p_add(_p_add(_p_scale(3, uB0), _p_scale(86, dtB0)), _p_add(_p_scale(43, e3B0), _p_add(_p_scale(5, zpB0), C(46))))
    wB0 = _p_add(MB0, dmB0)
    tB0 = _p_add(_p_add(_p_scale(8, uB0), _p_scale(31, dtB0)), _p_add(_p_scale(24, e3B0), _p_add(_p_scale(2, zpB0), C(32))))
    Mt2B0 = _p_add(_p_sub(MB0, tB0), C(2 * S))
    r1B0_poly = _p_sub(_p_mul(Mt2B0, dmB0), _p_scale(S, wB0))
    assert _neg_count(r1B0_poly) == 0 and min(r1B0_poly.values()) > 0

    d0, v1, dt, e3, zp = [V(i) for i in range(5)]
    kA = _p_add(_p_add(_p_scale(2 * c_den, d0), _p_scale(3 * c_den, v1)),
                _p_add(_p_scale(6 * c_den, dt), _p_add(_p_scale(3 * c_den, e3), _p_add(zp, C(6 * c_den)))))
    tA = _p_sub(_p_scale(2, kA), _p_scale(S, dt))
    sA = _p_sub(_p_sub(_p_scale(3, kA), _p_scale(S, dt)), _p_scale(S, e3))
    MA = _p_sub(_p_add(tA, sA), _p_scale(S, _p_add(d0, _p_add(v1, C(2)))))
    dmA = _p_add(MA, _p_scale(S, d0))
    wA = _p_add(dmA, MA)
    MtA = _p_sub(MA, tA)
    Mt1A = _p_add(MtA, C(S))
    M0A = _p_add(Mt1A, _p_scale(S, d0))
    YA = _p_add(M0A, C(S))
    vA = _p_add(v1, C(1))
    UA = _p_add(v1, C(1))
    rAm1 = _p_add(d0, _p_add(v1, C(1)))
    sMA = _p_add(sA, M0A)
    dt3A = _p_add(_p_scale(2, dt), C(3))

    remA = _p_eval(kA, (1, 1, 1, 1, 0)) % S
    ptA = (1, 1, 1, 1, (S - remA) % S)
    kkA, ttA, ssA = [_p_eval(x, ptA) // S for x in [kA, tA, sA]]
    assert 2 * kkA - ptA[2] == ttA and 3 * kkA - ptA[2] - ptA[3] == ssA

    def checkA_shifts(poly):
        if _neg_count(poly) == 0:
            return True
        return all(_neg_count(_shift1(poly, i, d)) == 0 for i, d in [(0, 1), (1, 1), (2, 1), (3, 1), (4, 10)])

    assert checkA_shifts(_p_sub(_p_mul(_p_add(MtA, C(2 * S)), dmA), _p_scale(S, wA)))

    dcA, d0A = wA, _p_scale(S, wA)
    sc1A, s0A = _p_scale(2, dmA), _p_scale(S, wA)
    lcA, l0A = _p_mul(dmA, dmA), _p_scale(S, _p_mul(dmA, wA))
    bqcA = _p_sub(lcA, _p_scale(S, _p_mul(dcA, rAm1)))
    bq0A = _p_sub(l0A, _p_scale(S, _p_mul(d0A, rAm1)))

    ga_t = _p_sub(_p_mul(tA, _p_mul(M0A, _p_mul(wA, _p_sub(tA, C(S))))), _p_mul(sA, _p_mul(dmA, _p_mul(tA, tA))))
    D1tA = _p_sub(_p_mul(dcA, tA), d0A)
    hs_ga_t = _p_sub(_p_scale(3, _p_mul(Mt1A, _p_mul(MA, ga_t))),
                     _p_scale(S ** 3, _p_mul(tA, _p_mul(D1tA, _p_mul(dt, _p_mul(vA, UA))))))
    assert checkA_shifts(ga_t) and checkA_shifts(hs_ga_t)

    regA_cert_cnt = 0
    for Zp, rden, jn, jd in [(_p_scale(2, M0A), sMA, _p_mul(tA, YA), sA),
                             (sMA, sA, _p_mul(tA, sMA), _p_scale(2, sA))]:
        Wn = _p_sub(_p_mul(tA, jd), jn)
        Wn2 = _p_mul(Wn, Wn)
        D1t, S1t = D1tA, _p_sub(_p_mul(sc1A, tA), s0A)
        D1, S1 = _p_sub(_p_mul(dcA, jn), _p_mul(d0A, jd)), _p_sub(_p_mul(sc1A, jn), _p_mul(s0A, jd))
        bq_t, bq_lo = _p_sub(_p_mul(bqcA, tA), bq0A), _p_sub(_p_mul(bqcA, jn), _p_mul(bq0A, jd))
        assert checkA_shifts(bq_t) and checkA_shifts(bq_lo)
        assert checkA_shifts(_p_sub(_p_mul(sA, S1t), _p_scale(S, _p_mul(D1t, vA))))
        assert checkA_shifts(_p_sub(_p_mul(sA, S1), _p_scale(S, _p_mul(D1, vA))))
        assert checkA_shifts(_p_sub(_p_scale(3, _p_mul(sA, _p_mul(Mt1A, bq_t))), _p_scale(S ** 3, _p_mul(D1t, _p_mul(dt, _p_mul(vA, UA))))))
        assert checkA_shifts(_p_sub(_p_scale(3, _p_mul(sA, _p_mul(Mt1A, bq_lo))), _p_scale(S ** 3, _p_mul(D1, _p_mul(dt, _p_mul(vA, UA))))))

        t_j_m2 = _p_sub(_p_add(_p_mul(tA, jd), jn), _p_scale(2 * S, jd))
        lhs_q2q = _p_scale(S ** 3, _p_mul(UA, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(_p_mul(dcA, dcA), t_j_m2)),
                                                                  _p_scale(2, _p_mul(jd, _p_mul(Zp, _p_mul(dcA, sc1A))))),
                                                            _p_mul(vA, vA)),
                                                      _p_scale(2, _p_mul(jd, _p_mul(rden, _p_mul(dt3A, _p_mul(vA, _p_mul(dcA, sc1A)))))))))
        Q2q = _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(Mt1A, _p_mul(sc1A, bqcA))))), lhs_q2q)
        lhs_loq = _p_scale(S ** 3, _p_mul(UA, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(jn, _p_mul(D1, D1))),
                                                                  _p_scale(2, _p_mul(jd, _p_mul(D1, _p_mul(S1, Zp))))),
                                                            _p_mul(vA, vA)),
                                                      _p_scale(2, _p_mul(jd, _p_mul(D1, _p_mul(S1, _p_mul(dt3A, _p_mul(vA, rden)))))))))
        fq_lo = _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(S1, _p_mul(Mt1A, bq_lo))))), lhs_loq)
        lhstq = _p_scale(S ** 3, _p_mul(UA, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(tA, _p_mul(D1t, D1t))),
                                                                _p_scale(2, _p_mul(D1t, _p_mul(S1t, Zp)))),
                                                          _p_mul(vA, vA)),
                                                    _p_scale(2, _p_mul(D1t, _p_mul(S1t, _p_mul(dt3A, _p_mul(vA, rden))))))))
        jd3 = _p_mul(jd, _p_mul(jd, jd))
        fq_t = _p_mul(jd3, _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(S1t, _p_mul(Mt1A, bq_t)))), lhstq))
        assert checkA_shifts(fq_lo) and checkA_shifts(fq_t)
        assert checkA_shifts(_p_sub(_p_scale(4, fq_lo), _p_mul(Q2q, Wn2)))
        assert checkA_shifts(_p_sub(_p_scale(4, fq_t), _p_mul(Q2q, Wn2)))

        la_c = _p_sub(_p_mul(jd, _p_mul(tA, _p_mul(M0A, wA))), _p_mul(sA, _p_mul(dmA, _p_add(_p_mul(tA, jd), jn))))
        ld_c = _p_mul(wA, _p_sub(_p_add(_p_mul(tA, jd), jn), _p_scale(S, jd)))
        lhs_q2a = _p_scale(S ** 3, _p_mul(sA, _p_mul(UA, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(ld_c, ld_c)),
                                                                            _p_scale(2, _p_mul(jn, _p_mul(wA, _p_mul(jd, _p_mul(sc1A, Zp)))))),
                                                                      _p_mul(vA, vA)),
                                                                _p_scale(2, _p_mul(ld_c, _p_mul(jd, _p_mul(sc1A, _p_mul(dt3A, _p_mul(vA, rden))))))))))
        Q2a = _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(sc1A, _p_mul(Mt1A, _p_mul(MA, la_c)))))), lhs_q2a)
        gab = _p_sub(_p_mul(tA, _p_mul(M0A, _p_mul(wA, _p_mul(jd, _p_sub(jn, _p_scale(S, jd)))))), _p_mul(sA, _p_mul(dmA, _p_mul(jn, jn))))
        assert checkA_shifts(gab)
        assert checkA_shifts(_p_sub(_p_scale(3, _p_mul(Mt1A, _p_mul(MA, gab))),
                                    _p_scale(S ** 3, _p_mul(jn, _p_mul(D1, _p_mul(dt, _p_mul(vA, UA)))))))
        lhs_loa = _p_scale(S ** 3, _p_mul(sA, _p_mul(jn, _p_mul(UA, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(jn, _p_mul(D1, D1))),
                                                                                      _p_scale(2, _p_mul(jd, _p_mul(D1, _p_mul(S1, Zp))))),
                                                                                _p_mul(vA, vA)),
                                                                          _p_scale(2, _p_mul(jd, _p_mul(D1, _p_mul(S1, _p_mul(dt3A, _p_mul(vA, rden)))))))))))
        fa_lo = _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(S1, _p_mul(Mt1A, _p_mul(MA, gab)))))), lhs_loa)
        lhsta = _p_scale(S ** 3, _p_mul(sA, _p_mul(UA, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(jd, _p_mul(_p_mul(tA, tA), _p_mul(D1t, D1t)))),
                                                                         _p_scale(2, _p_mul(jn, _p_mul(D1t, _p_mul(S1t, Zp))))),
                                                                    _p_mul(vA, vA)),
                                                              _p_scale(2, _p_mul(jd, _p_mul(tA, _p_mul(D1t, _p_mul(S1t, _p_mul(dt3A, _p_mul(vA, rden)))))))))))
        fa_t = _p_mul(jd3, _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(S1t, _p_mul(Mt1A, _p_mul(MA, ga_t)))))), lhsta))
        assert checkA_shifts(fa_lo) and checkA_shifts(fa_t)
        assert checkA_shifts(_p_sub(_p_scale(4, fa_lo), _p_mul(Q2a, Wn2)))
        assert checkA_shifts(_p_sub(_p_scale(4, fa_t), _p_mul(Q2a, Wn2)))
        regA_cert_cnt += 12

    r1, u1, dtB, e3B, zpB = [V(i) for i in range(5)]
    kB = _p_add(_p_add(_p_scale(3 * c_den, r1), _p_scale(c_den, u1)),
                _p_add(_p_scale(6 * c_den, dtB), _p_add(_p_scale(3 * c_den, e3B), _p_add(zpB, C(7 * c_den)))))
    tB = _p_sub(_p_scale(2, kB), _p_scale(S, dtB))
    sB = _p_sub(_p_sub(_p_scale(3, kB), _p_scale(S, dtB)), _p_scale(S, e3B))
    MB = _p_sub(_p_add(tB, sB), _p_scale(S, _p_add(r1, C(2))))
    pB = _p_sub(_p_scale(3, MB), _p_scale(S, _p_add(u1, C(1))))
    dmB = _p_sub(pB, _p_scale(2, MB))
    MtB = _p_sub(MB, tB)
    Mt1B = _p_add(MtB, C(S))
    YB = _p_add(MtB, C(2 * S))
    vB = _p_add(r1, C(1))
    UB = _p_add(r1, _p_add(u1, C(2)))
    sMB = _p_add(sB, Mt1B)
    dt3B = _p_add(_p_scale(2, dtB), C(3))

    def checkB_shifts(poly):
        if _neg_count(poly) == 0:
            return True
        if not all(_neg_count(_shift1(poly, i, d)) == 0 for i, d in [(0, 2), (2, 1), (3, 1), (4, 6)]):
            return False
        if _neg_count(_shift1(poly, 1, 2)) != 0:
            return False
        if _neg_count(_shift1(_shift1(poly, 0, 1), 1, 1)) != 0:
            return False
        p1z = _restrict_zero(_restrict_zero(_restrict_zero(poly, 1), 2), 3)
        if _neg_count(_shift1(p1z, 4, 11)) != 0:
            return False
        p01 = _restrict_zero(_restrict_zero(_restrict_zero(poly, 0), 2), 3)
        if _neg_count(_shift1(p01, 4, 2)) != 0:
            return False
        return True

    regB_cert_cnt = 0
    for eps in [0, 1]:
        b2B = _p_sub(MB, C(S * eps))
        dp = _p_add(dmB, C(S * eps))
        dm_m = _p_sub(dmB, C(S * eps))
        qfac = _p_add(_p_mul(b2B, dp), _p_mul(dm_m, dm_m))
        dc, d0B = _p_scale(4, b2B), _p_scale(4 * S, b2B)
        sc1, s0B = _p_scale(4, dm_m), _p_scale(4 * S, b2B)
        lc, l0B = qfac, _p_scale(4 * S, _p_mul(b2B, dmB))
        bqc = _p_sub(lc, _p_scale(S, _p_mul(dc, vB)))
        bq0 = _p_sub(l0B, _p_scale(S, _p_mul(d0B, vB)))
        bac = _p_sub(_p_mul(sB, lc), _p_scale(S, _p_mul(dc, _p_mul(vB, dmB))))
        ba0 = _p_sub(_p_mul(sB, l0B), _p_scale(S, _p_mul(d0B, _p_mul(vB, dmB))))

        for br, Zp, rden, jn, jd in [("BrL", _p_scale(2, Mt1B), sMB, _p_mul(tB, YB), sB),
                                     ("BrR", sMB, sB, _p_mul(tB, sMB), _p_scale(2, sB))]:
            Wn = _p_sub(_p_mul(tB, jd), jn)
            Wn2 = _p_mul(Wn, Wn)
            D1t, S1t = _p_sub(_p_mul(dc, tB), d0B), _p_sub(_p_mul(sc1, tB), s0B)
            D1, S1 = _p_sub(_p_mul(dc, jn), _p_mul(d0B, jd)), _p_sub(_p_mul(sc1, jn), _p_mul(s0B, jd))
            bqt, bat = _p_sub(_p_mul(bqc, tB), bq0), _p_sub(_p_mul(bac, tB), ba0)
            bq_lo, ba_lo = _p_sub(_p_mul(bqc, jn), _p_mul(bq0, jd)), _p_sub(_p_mul(bac, jn), _p_mul(ba0, jd))
            assert checkB_shifts(bqt) and checkB_shifts(bat) and checkB_shifts(bq_lo) and checkB_shifts(ba_lo)
            assert checkB_shifts(_p_sub(_p_mul(sB, S1t), _p_scale(S, _p_mul(D1t, vB))))
            assert checkB_shifts(_p_sub(_p_mul(sB, S1), _p_scale(S, _p_mul(D1, vB))))
            assert checkB_shifts(_p_sub(_p_scale(3, _p_mul(sB, _p_mul(Mt1B, bqt))), _p_scale(S ** 3, _p_mul(D1t, _p_mul(dtB, _p_mul(vB, UB))))))
            assert checkB_shifts(_p_sub(_p_scale(3, _p_mul(Mt1B, bat)), _p_scale(S ** 3, _p_mul(D1t, _p_mul(dtB, _p_mul(vB, UB))))))
            assert checkB_shifts(_p_sub(_p_scale(3, _p_mul(sB, _p_mul(Mt1B, bq_lo))), _p_scale(S ** 3, _p_mul(D1, _p_mul(dtB, _p_mul(vB, UB))))))
            assert checkB_shifts(_p_sub(_p_scale(3, _p_mul(Mt1B, ba_lo)), _p_scale(S ** 3, _p_mul(D1, _p_mul(dtB, _p_mul(vB, UB))))))

            t_j_m2 = _p_sub(_p_add(_p_mul(tB, jd), jn), _p_scale(2 * S, jd))
            lhs_q2 = _p_scale(S ** 3, _p_mul(UB, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(_p_mul(dc, dc), t_j_m2)),
                                                                      _p_scale(2, _p_mul(jd, _p_mul(Zp, _p_mul(dc, sc1))))),
                                                                _p_mul(vB, vB)),
                                                          _p_scale(2, _p_mul(jd, _p_mul(rden, _p_mul(dt3B, _p_mul(vB, _p_mul(dc, sc1)))))))))
            Q2q = _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(Mt1B, _p_mul(sc1, bqc))))), lhs_q2)
            Q2a = (_p_sub(_p_scale(12, _p_mul(sB, _p_mul(jd, _p_mul(Mt1B, _p_mul(sc1, bac))))), lhs_q2) if br == "BrR"
                   else _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(Mt1B, _p_mul(sc1, bac))))), _p_mul(sB, lhs_q2)))
            lhs_lo = _p_scale(S ** 3, _p_mul(UB, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(jn, _p_mul(D1, D1))),
                                                                      _p_scale(2, _p_mul(jd, _p_mul(D1, _p_mul(S1, Zp))))),
                                                                _p_mul(vB, vB)),
                                                          _p_scale(2, _p_mul(jd, _p_mul(D1, _p_mul(S1, _p_mul(dt3B, _p_mul(vB, rden)))))))))
            fq_lo = _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(S1, _p_mul(Mt1B, bq_lo))))), lhs_lo)
            fa_lo = (_p_sub(_p_scale(12, _p_mul(sB, _p_mul(jd, _p_mul(S1, _p_mul(Mt1B, ba_lo))))), lhs_lo) if br == "BrR"
                     else _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(jd, _p_mul(S1, _p_mul(Mt1B, ba_lo))))), _p_mul(sB, lhs_lo)))
            lhst = _p_scale(S ** 3, _p_mul(UB, _p_add(_p_mul(_p_sub(_p_scale(6, _p_mul(tB, _p_mul(D1t, D1t))),
                                                                    _p_scale(2, _p_mul(D1t, _p_mul(S1t, Zp)))),
                                                              _p_mul(vB, vB)),
                                                        _p_scale(2, _p_mul(D1t, _p_mul(S1t, _p_mul(dt3B, _p_mul(vB, rden))))))))
            jd3 = _p_mul(jd, _p_mul(jd, jd))
            fq_t = _p_mul(jd3, _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(S1t, _p_mul(Mt1B, bqt)))), lhst))
            fa_t = (_p_mul(jd3, _p_sub(_p_scale(12, _p_mul(sB, _p_mul(S1t, _p_mul(Mt1B, bat)))), lhst)) if br == "BrR"
                    else _p_mul(jd3, _p_sub(_p_scale(12, _p_mul(_p_mul(rden, rden), _p_mul(S1t, _p_mul(Mt1B, bat)))), _p_mul(sB, lhst))))
            for poly in [fq_lo, fa_lo, fq_t, fa_t,
                         _p_sub(_p_scale(4, fq_lo), _p_mul(Q2q, Wn2)),
                         _p_sub(_p_scale(4, fa_lo), _p_mul(Q2a, Wn2)),
                         _p_sub(_p_scale(4, fq_t), _p_mul(Q2q, Wn2)),
                         _p_sub(_p_scale(4, fa_t), _p_mul(Q2a, Wn2))]:
                assert checkB_shifts(poly)
            regB_cert_cnt += 18

    # 3D. Exact crossings: F(22)>=26, n>=56 > 7/6 n, n>=254 > 13/11 n, n>=1243 > 32/27 n, n>=2067 > 639/539 n
    def lb_v5(n):
        return (51 * n - 4) // 43

    assert lb_v5(22) == 26 and (639 * 22 - 50) // 539 == 25
    assert 6 * (51 * 55 - 46) <= 43 * 7 * 55 and 6 * (51 * 56 - 46) > 43 * 7 * 56
    for n in range(56, 3000):
        assert 6 * lb_v5(n) > 7 * n
    for n in range(254, 3000):
        assert 11 * lb_v5(n) > 13 * n
    for n in range(1243, 3000):
        assert 27 * lb_v5(n) > 32 * n
    for n in range(2067, 3000):
        assert 539 * lb_v5(n) > 639 * n

    print(
        f"  -> Passed ({unit_cases} Abel cases, {checked_tuples} discrete k=1..20 tuples, "
        f"RegA={regA_cert_cnt + 3}/RegB={regB_cert_cnt + 1} FastPoly cones, "
        "n=22 F>=26, n>=56 > 7/6 n, n>=254 > 13/11 n, n>=1243 > 32/27 n, n>=2067 > 639/539 n)."
    )


def main():
    suite_1_core_reduction()
    suite_2_core_embedding()
    suite_3_polynomials_and_bounds()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
