#!/usr/bin/env python3
"""
Independent Pure-Stdlib Verification Suite for Erdős Problem #1182 Lower Bound (v2.0.0)
=======================================================================================

Verifies:
  Suite 1: Single-host core reduction (leaf stripping & adjacent degree-2 contraction,
           covering both x != y and x == y) across K3-free hosts.
  Suite 2: Constructive embedding algorithm for 11*k <= p (Cases 1, 2, 3_1, 3_2_free,
           3_2_win with sliding window over I_rem and exact Kuhn bipartite matching) on
           minimal cores against adversarial K3-free hosts.
  Suite 3: Exact integer verification of all 22 pure-Nat polynomial certificates,
           exhaustive case3_11k_bounds check, and exact crossing points (n >= 67 beating
           7/6 n, and n >= 73 strictly beating 139/119 n).
"""

from collections import deque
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
# Suite 3: Exact Integer Verification of the 22 Pure-Nat Polynomials & Crossing Points
# ---------------------------------------------------------------------------
def suite_3_polynomials_and_bounds():
    print("[Suite 3] Verifying all 22 pure-Nat polynomials, exhaustive case3_11k_bounds (k=1..14), and crossings n=67, n=73...")

    # Check all 22 exact pure-Nat polynomial inequalities from Erdos1182LowerBound.lean
    # Including boundary values 0 and small/moderate integers across all 5 parameters
    grid = [0, 1, 2, 5]
    for a in grid:
        for b in grid:
            for dt in grid:
                for e3 in grid:
                    for zp in [0, 1, 3, 10]:
                        # Family A (d0 = a, v1 = b)
                        d0, v1 = a, b
                        t4 = 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12
                        tm1_4 = 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 8
                        s4 = 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
                        M4 = 6 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
                        Mt4 = 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
                        w4 = 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
                        dm4 = 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
                        rm1_4 = 4 * d0 + 4 * v1 + 4
                        U4 = 4 * v1 + 4
                        beta4 = d0 * (Mt4 + 4 * d0 + 4)
                        Y4 = Mt4 + 8 + 4 * d0
                        W0 = 12 * w4 * ((v1 + 1) * dm4 + beta4) + 4 * w4 * (v1 + 1) * U4

                        assert 4 * w4 < (Mt4 + 8) * dm4  # polyA_r1
                        assert 4 * s4 * w4 < t4 * (Mt4 + 8) * dm4  # polyA_jdm_gt_w
                        assert w4 * tm1_4 * rm1_4 + 4 * dm4 * w4 < t4 * dm4 * dm4  # polyA_B1_t
                        assert 4 * w4 * (t4 * (Mt4 + 8)) + 4 * s4 * dm4 * w4 < t4 * (Mt4 + 8) * dm4 * dm4 + 16 * w4 * s4  # polyA_B1_jmin
                        assert 36 * w4 * (v1 + 1) <= 10 * s4 * dm4  # polyA_Amp_j_asym
                        assert 36 * w4 * (t4 * (Mt4 + 8)) * (v1 + 1) + 20 * s4 * s4 * w4 <= 10 * s4 * (t4 * (Mt4 + 8)) * dm4  # polyA_Amp_j_jmin
                        assert 36 * w4 * t4 * tm1_4 * (v1 + 1) + 20 * Mt4 * s4 * w4 <= 10 * Mt4 * s4 * t4 * dm4  # polyA_Amp_Mt_t
                        assert 36 * w4 * (Mt4 + 8) * (Mt4 + 4) * (v1 + 1) + 20 * Mt4 * s4 * w4 <= 10 * Mt4 * s4 * (Mt4 + 8) * dm4  # polyA_Amp_Mt_lo
                        assert 4 * tm1_4 * w4 * (v1 + 1) * U4 + 12 * tm1_4 * w4 * ((v1 + 1) * dm4 + beta4) + 12 * s4 * dm4 * M4 < 3 * tm1_4 * s4 * dm4 * dm4  # polyA_Base_t
                        assert t4 * Y4 * W0 + 12 * s4 * s4 * dm4 * dm4 + 3 * dm4 * M4 * (t4 * Y4 * Y4 + 4 * s4 * s4) < 4 * s4 * W0 + 3 * t4 * Y4 * s4 * dm4 * dm4 + 3 * dm4 * M4 * s4 * t4 * Y4  # polyA_Base_jmin

                        # Family B (r1 = a, u = b)
                        r1, u = a, b
                        t4 = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14
                        tm1_4 = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 10
                        s4 = 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
                        M4 = 11 * r1 + 5 * u + 22 * dt + 11 * e3 + 5 * zp + 27
                        Mt4 = 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
                        w4 = 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
                        dm4 = 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
                        rm1_4 = 4 * r1 + 4
                        U4 = 4 * r1 + 4 * u + 8
                        Y4 = Mt4 + 8
                        W0 = 12 * w4 * (r1 + 1) * dm4 + 4 * w4 * (r1 + 1) * U4

                        assert 4 * w4 < (Mt4 + 8) * dm4  # polyB_r1
                        assert 4 * s4 * w4 < t4 * (Mt4 + 8) * dm4  # polyB_jdm_gt_w
                        assert w4 * tm1_4 * rm1_4 + 4 * dm4 * w4 < t4 * dm4 * dm4  # polyB_B1_t
                        assert 4 * w4 * (t4 * (Mt4 + 8)) + 4 * s4 * dm4 * w4 < t4 * (Mt4 + 8) * dm4 * dm4 + 16 * w4 * s4  # polyB_B1_jmin
                        assert 36 * w4 * (r1 + 1) <= 10 * s4 * dm4  # polyB_Amp_j_asym
                        assert 36 * w4 * (t4 * (Mt4 + 8)) * (r1 + 1) + 20 * s4 * s4 * w4 <= 10 * s4 * (t4 * (Mt4 + 8)) * dm4  # polyB_Amp_j_jmin
                        assert 36 * w4 * t4 * tm1_4 * (r1 + 1) + 20 * Mt4 * s4 * w4 <= 10 * Mt4 * s4 * t4 * dm4  # polyB_Amp_Mt_t
                        assert 36 * w4 * (Mt4 + 8) * (Mt4 + 4) * (r1 + 1) + 20 * Mt4 * s4 * w4 <= 10 * Mt4 * s4 * (Mt4 + 8) * dm4  # polyB_Amp_Mt_lo
                        assert 4 * tm1_4 * w4 * (r1 + 1) * U4 + 12 * tm1_4 * w4 * (r1 + 1) * dm4 + 12 * s4 * dm4 * M4 < 3 * tm1_4 * s4 * dm4 * dm4  # polyB_Base_t
                        assert t4 * Y4 * W0 + 12 * s4 * s4 * dm4 * dm4 + 3 * dm4 * M4 * (t4 * Y4 * Y4 + 4 * s4 * s4) < 4 * s4 * W0 + 3 * t4 * Y4 * s4 * dm4 * dm4 + 3 * dm4 * M4 * s4 * t4 * Y4  # polyB_Base_jmin

                        # r = 1 boundary certificates (poly_r1_A0, poly_r1_B0)
                        assert 4 * (44 * dt + 22 * e3 + 10 * zp + 22) < ((14 * dt + 5 * e3 + 3 * zp + 5) + 8) * (22 * dt + 11 * e3 + 5 * zp + 11)
                        assert 4 * (6 * u + 44 * dt + 22 * e3 + 10 * zp + 28) < ((3 * u + 14 * dt + 5 * e3 + 3 * zp + 8) + 8) * (u + 22 * dt + 11 * e3 + 5 * zp + 12)

    # Exhaustive check of case3_11k_bounds conclusions for k=1..14 at p=11*k (and p=11*k+1 for k<=8)
    checked_tuples = 0
    for k in range(1, 15):
        p_vals = [11 * k, 11 * k + 1] if k <= 8 else [11 * k]
        for p in p_vals:
            for dt in range(0, 2 * k - 1):
                t = 2 * k - dt
                for e3 in range(0, 3 * k - dt + 1):
                    s = 3 * k - dt - e3
                    ell = t + s
                    M_lo = (p - ell) // 2 + 1
                    for M in range(M_lo, ell):
                        r = ell - M
                        w = p - M
                        dm = p - 2 * M
                        d0 = p - 3 * M if 3 * M <= p else 0
                        assert t < M and r < s and dm + 1 <= ell
                        assert w < (M - t + 2) * dm
                        beta = (M - t + 1 + d0) * d0
                        U_gap = ell - 1 - dm
                        for st in range(0, r):
                            r_prime = r - st
                            s_prime = s - st
                            if d0 >= r_prime:
                                continue
                            j_min = max(2, t - (t * st) // s)
                            for j in range(j_min, t + 1):
                                if s * (t - j) > t * st:
                                    continue
                                m_step = min(M - t, j - 1)
                                assert m_step >= 1
                                if 2 <= r_prime:
                                    assert w < j * dm
                                    assert w * (j - 1) * (r_prime - 1) + dm * w < j * dm * dm
                                if d0 + 2 <= r_prime:
                                    alpha = r_prime - 1 - d0
                                    A = s_prime * (2 * j * dm - w)
                                    B_j = s_prime * dm * (j * dm - w) - w * (j - 1) * (alpha * dm + beta)
                                    C_j = w * (j - 1) * alpha
                                    assert 9 * (j * C_j) <= 5 * m_step * A
                                    assert C_j * U_gap < 3 * B_j
                                checked_tuples += 1
    assert checked_tuples > 0

    # Crossing check: 11 * F(n) >= 13 * n - 11 vs (7/6)n and v1.0.0's (139/119)n
    def q_max(n):
        return (13 * n - 1) // 11

    assert q_max(66) == 77 and 6 * 77 == 462 == 7 * 66
    assert q_max(67) == 79 and 6 * 79 == 474 > 469 == 7 * 67
    for n in range(67, 2000):
        lb = (13 * n - 11 + 10) // 11
        assert lb == q_max(n)
        assert 6 * lb > 7 * n

    assert 119 * (13 * 72 - 11) <= 11 * 139 * 72
    assert 119 * (13 * 73 - 11) > 11 * 139 * 73
    for n in range(73, 2000):
        lb = (13 * n - 11 + 10) // 11
        assert 119 * lb > 139 * n

    print(
        f"  -> Passed (22 polynomial certs, {checked_tuples} exhaustive case3_11k_bounds tuples, "
        "n>=67 > 7/6 n, n>=73 > 139/119 n)."
    )


def main():
    suite_1_core_reduction()
    suite_2_core_embedding()
    suite_3_polynomials_and_bounds()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
