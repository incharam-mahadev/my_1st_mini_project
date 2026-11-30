/*
 * =====================================================================
 *  CAMPUS NAVIGATION OPTIMIZATION                      (Data Structures)
 * =====================================================================
 *  A university campus is modelled as a weighted, undirected graph:
 *        node   = building
 *        edge   = walking pathway, weight = distance in metres
 *
 *  What this program demonstrates
 *    1. Graph stored as an ADJACENCY LIST and as an ADJACENCY MATRIX
 *    2. Memory comparison (formulas + measured sizes, 1000-3000 nodes)
 *    3. QUEUE -> BFS traversal and the tour planner (visit stops in order)
 *       STACK -> DFS traversal, path reversal and the "Back" history
 *    4. Shortest route (Dijkstra) on both representations
 *    5. Insert / delete of buildings and pathways as the campus changes
 *    6. Performance + scalability benchmark (1000, 2000, 3000 buildings)
 *
 *  Build :  gcc -O2 -Wall -Wextra -o campus campus_navigation.c
 *  Run   :  ./campus
 * =====================================================================
 */
#define _POSIX_C_SOURCE 199309L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define INF       1000000000
#define NAME_LEN  24
#define DEMO_CAP  16          /* max buildings in the small demo campus */

/* ===================================================================
 *  PART 1 : QUEUE, STACK and MIN-HEAP  (all array based)
 * =================================================================== */

/* ---- Queue : circular array, FIFO ---- */
typedef struct { int *a; int cap, head, tail, size; } Queue;

static void q_init(Queue *q, int cap) {
    q->a = (int *)malloc(sizeof(int) * (size_t)(cap + 1));
    q->cap = cap + 1; q->head = q->tail = q->size = 0;
}
static void q_free(Queue *q)        { free(q->a); }
static int  q_empty(const Queue *q) { return q->size == 0; }
static void q_push(Queue *q, int x) {                       /* enqueue */
    if (q->size == q->cap) { fprintf(stderr, "queue overflow\n"); exit(1); }
    q->a[q->tail] = x;
    q->tail = (q->tail + 1) % q->cap;
    q->size++;
}
static int q_pop(Queue *q) {                                /* dequeue */
    int x = q->a[q->head];
    q->head = (q->head + 1) % q->cap;
    q->size--;
    return x;
}

/* ---- Stack : array, LIFO ---- */
typedef struct { int *a; int top, cap; } Stack;

static void s_init(Stack *s, int cap) {
    s->a = (int *)malloc(sizeof(int) * (size_t)(cap + 1));
    s->cap = cap + 1; s->top = 0;
}
static void s_free(Stack *s)        { free(s->a); }
static int  s_empty(const Stack *s) { return s->top == 0; }
static void s_push(Stack *s, int x) {
    if (s->top == s->cap) { fprintf(stderr, "stack overflow\n"); exit(1); }
    s->a[s->top++] = x;
}
static int s_pop(Stack *s)          { return s->a[--s->top]; }

/* ---- Min-heap of (distance, vertex) : priority queue for Dijkstra ---- */
typedef struct { int d, v; } HNode;
typedef struct { HNode *a; int size; } Heap;

static void h_init(Heap *h, int cap) {
    h->a = (HNode *)malloc(sizeof(HNode) * (size_t)(cap + 1));
    h->size = 0;
}
static void h_free(Heap *h) { free(h->a); }
static void h_push(Heap *h, int d, int v) {
    int i = h->size++;
    while (i > 0) {
        int p = (i - 1) / 2;
        if (h->a[p].d <= d) break;
        h->a[i] = h->a[p];
        i = p;
    }
    h->a[i].d = d; h->a[i].v = v;
}
static HNode h_pop(Heap *h) {
    HNode top = h->a[0], last = h->a[--h->size];
    int i = 0;
    for (;;) {
        int c = 2 * i + 1;
        if (c >= h->size) break;
        if (c + 1 < h->size && h->a[c + 1].d < h->a[c].d) c++;
        if (h->a[c].d >= last.d) break;
        h->a[i] = h->a[c];
        i = c;
    }
    h->a[i] = last;
    return top;
}

/* ===================================================================
 *  PART 2 : THE GRAPH  (one struct, two representations)
 * =================================================================== */
enum { REP_LIST = 0, REP_MATRIX = 1 };

typedef struct Edge {               /* one node of a neighbour list     */
    int to, w;                      /* neighbour id, distance in metres */
    struct Edge *next;
} Edge;

typedef struct {
    int    kind;                    /* REP_LIST or REP_MATRIX           */
    int    cap;                     /* maximum number of buildings      */
    int    n;                       /* ids 0..n-1 have been handed out  */
    int    nedges;                  /* number of undirected pathways    */
    Edge **head;                    /* LIST  : head[i] -> sorted list   */
    int   *mat;                     /* MATRIX: cap*cap weights, 0 = none*/
    char  *alive;                   /* alive[i]=1 if building exists    */
    Stack  freeIds;                 /* recycled ids of deleted buildings*/
} Graph;

#define MAT(g, i, j) ((g)->mat[(size_t)(i) * (size_t)(g)->cap + (size_t)(j)])

static void graph_init(Graph *g, int cap, int kind) {
    g->kind = kind; g->cap = cap; g->n = 0; g->nedges = 0;
    g->head = NULL; g->mat = NULL;
    if (kind == REP_LIST) g->head = (Edge **)calloc((size_t)cap, sizeof(Edge *));
    else                  g->mat  = (int *)calloc((size_t)cap * (size_t)cap, sizeof(int));
    g->alive = (char *)calloc((size_t)cap, 1);
    s_init(&g->freeIds, cap);
}

static void graph_destroy(Graph *g) {
    if (g->kind == REP_LIST) {
        for (int i = 0; i < g->n; i++) {
            Edge *e = g->head[i];
            while (e) { Edge *nx = e->next; free(e); e = nx; }
        }
        free(g->head);
    } else {
        free(g->mat);
    }
    free(g->alive);
    s_free(&g->freeIds);
}

static int graph_valid(const Graph *g, int u) { return u >= 0 && u < g->n && g->alive[u]; }

/* Insert a building: O(1). Re-uses an id freed earlier (stack) if any. */
static int graph_add_vertex(Graph *g) {
    int id;
    if (!s_empty(&g->freeIds)) id = s_pop(&g->freeIds);
    else if (g->n < g->cap)    id = g->n++;
    else                       return -1;
    g->alive[id] = 1;
    if (g->kind == REP_LIST) g->head[id] = NULL;
    return id;
}

/* ---------- adjacency LIST : neighbour lists kept sorted by id ---------- */
static int list_insert_sorted(Graph *g, int u, int v, int w) {   /* 1 = new, 0 = updated */
    Edge **pp = &g->head[u];
    while (*pp && (*pp)->to < v) pp = &(*pp)->next;
    if (*pp && (*pp)->to == v) { (*pp)->w = w; return 0; }
    Edge *e = (Edge *)malloc(sizeof(Edge));
    e->to = v; e->w = w; e->next = *pp; *pp = e;
    return 1;
}
static int list_unlink(Graph *g, int u, int v) {                 /* remove v from u's list */
    Edge **pp = &g->head[u];
    while (*pp && (*pp)->to < v) pp = &(*pp)->next;
    if (*pp && (*pp)->to == v) { Edge *d = *pp; *pp = d->next; free(d); return 1; }
    return 0;
}
static int list_add_edge(Graph *g, int u, int v, int w) {
    int added = list_insert_sorted(g, u, v, w);
    list_insert_sorted(g, v, u, w);
    if (added) g->nedges++;
    return added;
}
static int list_remove_edge(Graph *g, int u, int v) {
    if (!list_unlink(g, u, v)) return 0;
    list_unlink(g, v, u);
    g->nedges--;
    return 1;
}
static int list_has_edge(const Graph *g, int u, int v) {
    for (const Edge *e = g->head[u]; e && e->to <= v; e = e->next)
        if (e->to == v) return e->w;
    return 0;
}
static void list_remove_vertex(Graph *g, int v) {
    Edge *e = g->head[v];
    while (e) {                                  /* erase v from every neighbour */
        Edge *nx = e->next;
        list_unlink(g, e->to, v);
        g->nedges--;
        free(e);
        e = nx;
    }
    g->head[v] = NULL;
}

/* ---------- adjacency MATRIX ---------- */
static int mat_add_edge(Graph *g, int u, int v, int w) {
    int added = (MAT(g, u, v) == 0);
    MAT(g, u, v) = MAT(g, v, u) = w;
    if (added) g->nedges++;
    return added;
}
static int mat_remove_edge(Graph *g, int u, int v) {
    if (MAT(g, u, v) == 0) return 0;
    MAT(g, u, v) = MAT(g, v, u) = 0;
    g->nedges--;
    return 1;
}
static int mat_has_edge(const Graph *g, int u, int v) { return MAT(g, u, v); }
static void mat_remove_vertex(Graph *g, int v) {
    for (int j = 0; j < g->n; j++)
        if (MAT(g, v, j)) { MAT(g, v, j) = MAT(g, j, v) = 0; g->nedges--; }
}

/* ---------- dispatchers: same API for both representations ---------- */
static int graph_add_edge(Graph *g, int u, int v, int w) {      /* 1 if a NEW pathway was created */
    if (u == v || w <= 0 || !graph_valid(g, u) || !graph_valid(g, v)) return 0;
    return g->kind == REP_LIST ? list_add_edge(g, u, v, w) : mat_add_edge(g, u, v, w);
}
static int graph_remove_edge(Graph *g, int u, int v) {
    if (!graph_valid(g, u) || !graph_valid(g, v)) return 0;
    return g->kind == REP_LIST ? list_remove_edge(g, u, v) : mat_remove_edge(g, u, v);
}
static int graph_has_edge(const Graph *g, int u, int v) {       /* weight, or 0 if no pathway */
    if (!graph_valid(g, u) || !graph_valid(g, v)) return 0;
    return g->kind == REP_LIST ? list_has_edge(g, u, v) : mat_has_edge(g, u, v);
}
static int graph_remove_vertex(Graph *g, int v) {
    if (!graph_valid(g, v)) return 0;
    if (g->kind == REP_LIST) list_remove_vertex(g, v); else mat_remove_vertex(g, v);
    g->alive[v] = 0;
    s_push(&g->freeIds, v);                      /* id can be recycled */
    return 1;
}

/* ===================================================================
 *  PART 3 : TRAVERSALS AND SHORTEST PATH
 * =================================================================== */

/* ---- BFS uses a QUEUE : visits buildings level by level (fewest hops) ---- */
static int list_bfs(const Graph *g, int src, int *order, int *hop) {
    char *vis = (char *)calloc((size_t)g->n, 1);
    Queue q; q_init(&q, g->n);
    int cnt = 0;
    vis[src] = 1; if (hop) hop[src] = 0;
    q_push(&q, src);
    while (!q_empty(&q)) {
        int u = q_pop(&q);
        if (order) order[cnt] = u;
        cnt++;
        for (const Edge *e = g->head[u]; e; e = e->next)
            if (!vis[e->to]) { vis[e->to] = 1; if (hop) hop[e->to] = hop[u] + 1; q_push(&q, e->to); }
    }
    free(vis); q_free(&q);
    return cnt;
}
static int mat_bfs(const Graph *g, int src, int *order, int *hop) {
    char *vis = (char *)calloc((size_t)g->n, 1);
    Queue q; q_init(&q, g->n);
    int cnt = 0;
    vis[src] = 1; if (hop) hop[src] = 0;
    q_push(&q, src);
    while (!q_empty(&q)) {
        int u = q_pop(&q);
        if (order) order[cnt] = u;
        cnt++;
        for (int j = 0; j < g->n; j++)
            if (MAT(g, u, j) && !vis[j]) { vis[j] = 1; if (hop) hop[j] = hop[u] + 1; q_push(&q, j); }
    }
    free(vis); q_free(&q);
    return cnt;
}
static int graph_bfs(const Graph *g, int src, int *order, int *hop) {
    return g->kind == REP_LIST ? list_bfs(g, src, order, hop) : mat_bfs(g, src, order, hop);
}

/* ---- DFS uses a STACK : goes as deep as possible before backing up ---- */
static int list_dfs(const Graph *g, int src, int *order) {
    char *vis = (char *)calloc((size_t)g->n, 1);
    Stack s; s_init(&s, 2 * g->nedges + 2);
    int cnt = 0;
    s_push(&s, src);
    while (!s_empty(&s)) {
        int u = s_pop(&s);
        if (vis[u]) continue;
        vis[u] = 1;
        if (order) order[cnt] = u;
        cnt++;
        for (const Edge *e = g->head[u]; e; e = e->next)
            if (!vis[e->to]) s_push(&s, e->to);
    }
    free(vis); s_free(&s);
    return cnt;
}
static int mat_dfs(const Graph *g, int src, int *order) {
    char *vis = (char *)calloc((size_t)g->n, 1);
    Stack s; s_init(&s, 2 * g->nedges + 2);
    int cnt = 0;
    s_push(&s, src);
    while (!s_empty(&s)) {
        int u = s_pop(&s);
        if (vis[u]) continue;
        vis[u] = 1;
        if (order) order[cnt] = u;
        cnt++;
        for (int j = 0; j < g->n; j++)
            if (MAT(g, u, j) && !vis[j]) s_push(&s, j);
    }
    free(vis); s_free(&s);
    return cnt;
}
static int graph_dfs(const Graph *g, int src, int *order) {
    return g->kind == REP_LIST ? list_dfs(g, src, order) : mat_dfs(g, src, order);
}

/* ---- Dijkstra : shortest walking distance from src to every building ---- */
static void list_dijkstra(const Graph *g, int src, int *dist, int *prev) {
    Heap h; h_init(&h, 2 * g->nedges + 2);
    for (int i = 0; i < g->n; i++) { dist[i] = INF; prev[i] = -1; }
    dist[src] = 0;
    h_push(&h, 0, src);
    while (h.size > 0) {
        HNode top = h_pop(&h);
        int u = top.v;
        if (top.d > dist[u]) continue;                 /* stale heap entry */
        for (const Edge *e = g->head[u]; e; e = e->next) {
            int nd = top.d + e->w;
            if (nd < dist[e->to]) { dist[e->to] = nd; prev[e->to] = u; h_push(&h, nd, e->to); }
        }
    }
    h_free(&h);
}
static void mat_dijkstra(const Graph *g, int src, int *dist, int *prev) {
    char *done = (char *)calloc((size_t)g->n, 1);
    for (int i = 0; i < g->n; i++) { dist[i] = INF; prev[i] = -1; }
    dist[src] = 0;
    for (int iter = 0; iter < g->n; iter++) {
        int u = -1;
        for (int i = 0; i < g->n; i++)                 /* closest unfinished building */
            if (!done[i] && dist[i] < INF && (u < 0 || dist[i] < dist[u])) u = i;
        if (u < 0) break;
        done[u] = 1;
        for (int j = 0; j < g->n; j++) {
            int w = MAT(g, u, j);
            if (w && dist[u] + w < dist[j]) { dist[j] = dist[u] + w; prev[j] = u; }
        }
    }
    free(done);
}
static void graph_dijkstra(const Graph *g, int src, int *dist, int *prev) {
    if (g->kind == REP_LIST) list_dijkstra(g, src, dist, prev);
    else                     mat_dijkstra(g, src, dist, prev);
}

/* ===================================================================
 *  PART 4 : MEMORY FORMULAS
 * =================================================================== */
static size_t list_bytes(long V, long E) { return (size_t)V * sizeof(Edge *) + 2 * (size_t)E * sizeof(Edge); }
static size_t mat_bytes(long V)          { return (size_t)V * (size_t)V * sizeof(int); }
static double kb(size_t b)               { return (double)b / 1024.0; }

/* ===================================================================
 *  PART 5 : CAMPUS LAYER (names + both representations kept in sync)
 * =================================================================== */
typedef struct {
    Graph L;                                  /* adjacency list   */
    Graph M;                                  /* adjacency matrix */
    char  name[DEMO_CAP][NAME_LEN];
} Campus;

static void heading(const char *t) {
    printf("\n==============================================================\n"
           " %s\n"
           "==============================================================\n", t);
}

static void campus_init(Campus *c) {
    graph_init(&c->L, DEMO_CAP, REP_LIST);
    graph_init(&c->M, DEMO_CAP, REP_MATRIX);
    memset(c->name, 0, sizeof c->name);
}
static void campus_destroy(Campus *c) { graph_destroy(&c->L); graph_destroy(&c->M); }

static int campus_add_building(Campus *c, const char *nm) {
    int a = graph_add_vertex(&c->L), b = graph_add_vertex(&c->M);
    if (a < 0 || a != b) { fprintf(stderr, "cannot add building\n"); exit(1); }
    snprintf(c->name[a], NAME_LEN, "%s", nm);
    return a;
}
static int campus_add_path(Campus *c, int u, int v, int w) {
    int a = graph_add_edge(&c->L, u, v, w);
    graph_add_edge(&c->M, u, v, w);
    return a;
}
static int campus_remove_path(Campus *c, int u, int v) {
    int a = graph_remove_edge(&c->L, u, v);
    graph_remove_edge(&c->M, u, v);
    return a;
}
static int campus_remove_building(Campus *c, int v) {
    int a = graph_remove_vertex(&c->L, v);
    graph_remove_vertex(&c->M, v);
    return a;
}
static int find_building(const Campus *c, const char *nm) {
    for (int i = 0; i < c->L.n; i++)
        if (c->L.alive[i] && strcmp(c->name[i], nm) == 0) return i;
    fprintf(stderr, "unknown building: %s\n", nm);
    exit(1);
}
static int count_buildings(const Graph *g) {
    int k = 0;
    for (int i = 0; i < g->n; i++) k += g->alive[i];
    return k;
}

static void print_list(const Campus *c) {
    for (int i = 0; i < c->L.n; i++) {
        if (!c->L.alive[i]) continue;
        printf("  [%2d] %-15s", i, c->name[i]);
        for (const Edge *e = c->L.head[i]; e; e = e->next) printf(" -> [%d|%d]", e->to, e->w);
        printf(" -> NULL\n");
    }
}
static void print_matrix(const Campus *c) {
    printf("        ");
    for (int j = 0; j < c->M.n; j++) if (c->M.alive[j]) printf("%5d", j);
    printf("\n");
    for (int i = 0; i < c->M.n; i++) {
        if (!c->M.alive[i]) continue;
        printf("   [%2d] ", i);
        for (int j = 0; j < c->M.n; j++) {
            if (!c->M.alive[j]) continue;
            if (MAT(&c->M, i, j)) printf("%5d", MAT(&c->M, i, j)); else printf("    .");
        }
        printf("\n");
    }
}

/* Print the route src -> ... -> dst. A STACK reverses the prev[] chain. */
static void print_path(const Campus *c, const int *prev, int dst) {
    Stack s; s_init(&s, c->L.n);
    for (int v = dst; v != -1; v = prev[v]) s_push(&s, v);     /* dst ... src */
    int first = 1;
    while (!s_empty(&s)) {                                      /* src ... dst */
        printf("%s%s", first ? "" : " -> ", c->name[s_pop(&s)]);
        first = 0;
    }
    s_free(&s);
}

static void route_report(const Campus *c, int s, int t) {
    int n = c->L.n;
    int *dl = (int *)malloc(sizeof(int) * (size_t)n), *pl = (int *)malloc(sizeof(int) * (size_t)n);
    int *dm = (int *)malloc(sizeof(int) * (size_t)n), *pm = (int *)malloc(sizeof(int) * (size_t)n);
    graph_dijkstra(&c->L, s, dl, pl);
    graph_dijkstra(&c->M, s, dm, pm);
    printf("    Route %s -> %s\n", c->name[s], c->name[t]);
    if (dl[t] >= INF) {
        printf("      no route available (unreachable)\n");
    } else {
        printf("      list   + min-heap : %4d m   ", dl[t]); print_path(c, pl, t); printf("\n");
        printf("      matrix + O(V^2)   : %4d m   ", dm[t]); print_path(c, pm, t);
        printf("   [%s]\n", dl[t] == dm[t] ? "distances agree" : "MISMATCH");
    }
    free(dl); free(pl); free(dm); free(pm);
}

/* ===================================================================
 *  PART 6 : DEMO SECTIONS
 * =================================================================== */
static void build_demo_campus(Campus *c) {
    const char *b[] = { "Main Gate", "Admin Block", "Library", "CS Department", "Cafeteria",
                        "Auditorium", "Hostel A", "Sports Complex", "Lab Block", "Medical Center" };
    for (int i = 0; i < 10; i++) campus_add_building(c, b[i]);
    static const int p[][3] = {
        {0, 1, 150}, {0, 6, 400}, {1, 2, 200}, {1, 3, 250}, {2, 3, 120}, {2, 4, 180}, {3, 8, 100},
        {4, 5, 220}, {4, 6, 300}, {5, 7, 350}, {6, 7, 450}, {8, 9, 160}, {5, 9, 260}
    };
    for (size_t i = 0; i < sizeof p / sizeof p[0]; i++) campus_add_path(c, p[i][0], p[i][1], p[i][2]);
}

static void show_representations(const Campus *c) {
    heading("1. CAMPUS GRAPH AS AN ADJACENCY LIST   ( [neighbour|metres] )");
    print_list(c);
    heading("2. CAMPUS GRAPH AS AN ADJACENCY MATRIX   ( '.' = no direct pathway )");
    print_matrix(c);

    long V = count_buildings(&c->L), E = c->L.nedges;
    size_t lb = list_bytes(V, E), mb = mat_bytes(V);
    printf("\n  Memory for this campus (%ld buildings, %ld pathways):\n", V, E);
    printf("    adjacency list   : %zu bytes   = V*%zu + 2E*%zu\n", lb, sizeof(Edge *), sizeof(Edge));
    printf("    adjacency matrix : %zu bytes   = V*V*%zu\n", mb, sizeof(int));
    printf("    -> for this tiny, fairly dense graph the %s is smaller.\n", mb < lb ? "matrix" : "list");
}

static void show_traversals(const Campus *c) {
    int src = find_building(c, "Main Gate");
    int order[DEMO_CAP], hop[DEMO_CAP], order2[DEMO_CAP];

    heading("3. TRAVERSAL WITH A QUEUE (BFS) AND A STACK (DFS)  from Main Gate");
    int n1 = graph_bfs(&c->L, src, order, hop);
    int n2 = graph_bfs(&c->M, src, order2, NULL);
    printf("\n  BFS - queue, nearest buildings first   ( [k] = hops from Main Gate )\n    ");
    for (int i = 0; i < n1; i++) printf("%s%s[%d]", i ? " -> " : "", c->name[order[i]], hop[order[i]]);
    printf("\n    list and matrix give the same visiting order: %s\n",
           (n1 == n2 && memcmp(order, order2, sizeof(int) * (size_t)n1) == 0) ? "yes" : "NO");

    n1 = graph_dfs(&c->L, src, order);
    n2 = graph_dfs(&c->M, src, order2);
    printf("\n  DFS - stack, goes deep before backing up\n    ");
    for (int i = 0; i < n1; i++) printf("%s%s", i ? " -> " : "", c->name[order[i]]);
    printf("\n    list and matrix give the same visiting order: %s\n",
           (n1 == n2 && memcmp(order, order2, sizeof(int) * (size_t)n1) == 0) ? "yes" : "NO");
}

static void show_shortest_paths(const Campus *c) {
    heading("4. SHORTEST ROUTES  (Dijkstra, both representations)");
    printf("\n");
    route_report(c, find_building(c, "Main Gate"), find_building(c, "Auditorium"));
    printf("\n");
    route_report(c, find_building(c, "Hostel A"), find_building(c, "Medical Center"));
}

/* Tour planner: stops wait in a QUEUE, the "Back" history is a STACK. */
static void show_navigation(const Campus *c) {
    heading("5. NAVIGATION: tour planner (QUEUE) + Back button (STACK)");
    const char *stops[] = { "Library", "Cafeteria", "Sports Complex" };
    const int k = 3;
    int n = c->L.n;
    int *dist = (int *)malloc(sizeof(int) * (size_t)n), *prev = (int *)malloc(sizeof(int) * (size_t)n);
    Queue tour; q_init(&tour, k);
    Stack history; s_init(&history, k + 1);
    for (int i = 0; i < k; i++) q_push(&tour, find_building(c, stops[i]));

    int cur = find_building(c, "Main Gate"), total = 0, leg = 0;
    printf("\n  Start at %s. Tour queue: Library, Cafeteria, Sports Complex\n\n", c->name[cur]);
    while (!q_empty(&tour)) {
        int nxt = q_pop(&tour);                       /* next destination (dequeue) */
        graph_dijkstra(&c->L, cur, dist, prev);
        printf("  Leg %d  %4d m   ", ++leg, dist[nxt]);
        print_path(c, prev, nxt);
        printf("\n");
        total += dist[nxt];
        s_push(&history, cur);                        /* remember where we came from */
        cur = nxt;
    }
    printf("\n  Tour finished at %s, total walking distance = %d m\n\n", c->name[cur], total);
    for (int b = 0; b < 2 && !s_empty(&history); b++) {
        cur = s_pop(&history);                        /* Back button */
        printf("  [Back]  -> %s\n", c->name[cur]);
    }
    q_free(&tour); s_free(&history); free(dist); free(prev);
}

static void status_line(const Campus *c) {
    printf("    campus now: %d buildings, %d pathways (matrix agrees: %s)\n",
           count_buildings(&c->L), c->L.nedges, c->L.nedges == c->M.nedges ? "yes" : "NO");
}

static void show_updates(Campus *c) {
    int mg = find_building(c, "Main Gate"), au = find_building(c, "Auditorium");
    heading("6. DYNAMIC UPDATES - the campus infrastructure changes");

    printf("\n  Baseline\n");
    status_line(c);
    route_report(c, mg, au);

    printf("\n  Step A  INSERT building 'Innovation Hub' + pathways to Admin Block (100 m) and Auditorium (300 m)\n");
    int hub = campus_add_building(c, "Innovation Hub");
    campus_add_path(c, find_building(c, "Admin Block"), hub, 100);
    campus_add_path(c, hub, au, 300);
    printf("    new building got id %d\n", hub);
    status_line(c);
    route_report(c, mg, au);

    printf("\n  Step B  DELETE pathway Admin Block <-> Innovation Hub (closed for repairs)\n");
    campus_remove_path(c, find_building(c, "Admin Block"), hub);
    status_line(c);
    route_report(c, mg, au);

    printf("\n  Step C  DELETE building 'Cafeteria' (demolished; its pathways disappear with it)\n");
    int caf = find_building(c, "Cafeteria");
    campus_remove_building(c, caf);
    status_line(c);
    route_report(c, mg, au);

    printf("\n  Step D  INSERT building 'Food Court' (re-uses the freed id) + pathways to Library (150 m), Auditorium (200 m)\n");
    int fc = campus_add_building(c, "Food Court");
    campus_add_path(c, find_building(c, "Library"), fc, 150);
    campus_add_path(c, fc, au, 200);
    printf("    new building got id %d  (Cafeteria had id %d)\n", fc, caf);
    status_line(c);
    route_report(c, mg, au);

    heading("7. FINAL CAMPUS  (adjacency list after all updates)");
    print_list(c);
    int reach = graph_bfs(&c->L, mg, NULL, NULL);
    printf("\n  BFS from Main Gate reaches %d of %d buildings -> campus is %s\n",
           reach, count_buildings(&c->L), reach == count_buildings(&c->L) ? "still fully connected" : "now disconnected");
}

/* ===================================================================
 *  PART 7 : PERFORMANCE / SCALABILITY STUDY  (1000 - 3000 buildings)
 * =================================================================== */
#define NOPS 8
static const char *OPNAME[NOPS] = {
    "Build graph (insert 3V pathways)",
    "BFS traversal   (queue, avg of 10)",
    "DFS traversal   (stack, avg of 10)",
    "Dijkstra        (avg of 10 runs)",
    "100,000 'is there a pathway?' queries",
    "Insert 1,000 new pathways",
    "Delete 1,000 pathways",
    "Delete 50 buildings"
};

typedef struct { int u, v, w; } Pair;
typedef struct {
    int V, M, NQ, NI, ND, NVD;
    Pair *edges, *queries, *ins, *del;
    int  *vdel;
} Workload;
typedef struct { double ms[NOPS]; long long check[NOPS]; int edges; } Result;

static unsigned long long rng_state = 88172645463325252ULL;
static unsigned rnd(void) {                       /* xorshift64: same numbers on every machine */
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
    return (unsigned)(rng_state >> 16);
}
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}
static long long hash_order(const int *a, int n) {
    unsigned long long h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) h = (h ^ (unsigned)a[i]) * 1099511628211ULL;
    return (long long)(h >> 1) + n;
}

static void make_workload(Workload *w, int V) {
    w->V = V; w->M = 3 * V; w->NQ = 100000; w->NI = 1000; w->ND = 1000; w->NVD = 50;
    w->edges   = (Pair *)malloc(sizeof(Pair) * (size_t)w->M);
    w->queries = (Pair *)malloc(sizeof(Pair) * (size_t)w->NQ);
    w->ins     = (Pair *)malloc(sizeof(Pair) * (size_t)w->NI);
    w->del     = (Pair *)malloc(sizeof(Pair) * (size_t)w->ND);
    w->vdel    = (int  *)malloc(sizeof(int)  * (size_t)w->NVD);
    rng_state = 88172645463325252ULL ^ (unsigned long long)V;
    unsigned uV = (unsigned)V;

    for (int i = 0; i < w->M; i++) {              /* random spanning tree first => connected campus */
        int u, v;
        if (i < V - 1) { u = i + 1; v = (int)(rnd() % (unsigned)u); }
        else { do { u = (int)(rnd() % uV); v = (int)(rnd() % uV); } while (u == v); }
        w->edges[i].u = u; w->edges[i].v = v; w->edges[i].w = 1 + (int)(rnd() % 100);
    }
    for (int i = 0; i < w->NQ; i++) { w->queries[i].u = (int)(rnd() % uV); w->queries[i].v = (int)(rnd() % uV); w->queries[i].w = 0; }
    for (int i = 0; i < w->NI; i++) {
        int u, v;
        do { u = (int)(rnd() % uV); v = (int)(rnd() % uV); } while (u == v);
        w->ins[i].u = u; w->ins[i].v = v; w->ins[i].w = 1 + (int)(rnd() % 100);
    }
    for (int i = 0; i < w->ND; i++) w->del[i] = w->edges[rnd() % (unsigned)w->M];
    for (int i = 0; i < w->NVD; i++) w->vdel[i] = (int)(rnd() % uV);
}
static void free_workload(Workload *w) {
    free(w->edges); free(w->queries); free(w->ins); free(w->del); free(w->vdel);
}

static void bench_run(const Workload *w, int kind, Result *r) {
    const int V = w->V, REPS = 10;
    Graph g; graph_init(&g, V, kind);
    for (int i = 0; i < V; i++) graph_add_vertex(&g);
    int *order = (int *)malloc(sizeof(int) * (size_t)V);
    int *dist  = (int *)malloc(sizeof(int) * (size_t)V);
    int *prev  = (int *)malloc(sizeof(int) * (size_t)V);
    double t0;
    int cnt = 0;

    /* 0: build */
    t0 = now_ms();
    for (int i = 0; i < w->M; i++) graph_add_edge(&g, w->edges[i].u, w->edges[i].v, w->edges[i].w);
    r->ms[0] = now_ms() - t0;  r->check[0] = g.nedges;  r->edges = g.nedges;

    /* 1: BFS (queue) */
    t0 = now_ms();
    for (int k = 0; k < REPS; k++) cnt = graph_bfs(&g, 0, order, NULL);
    r->ms[1] = (now_ms() - t0) / REPS;  r->check[1] = hash_order(order, cnt);

    /* 2: DFS (stack) */
    t0 = now_ms();
    for (int k = 0; k < REPS; k++) cnt = graph_dfs(&g, 0, order);
    r->ms[2] = (now_ms() - t0) / REPS;  r->check[2] = hash_order(order, cnt);

    /* 3: Dijkstra */
    t0 = now_ms();
    for (int k = 0; k < REPS; k++) graph_dijkstra(&g, 0, dist, prev);
    r->ms[3] = (now_ms() - t0) / REPS;
    { long long s = 0; for (int i = 0; i < V; i++) if (dist[i] < INF) s += dist[i]; r->check[3] = s; }

    /* 4: pathway queries */
    long long found = 0;
    t0 = now_ms();
    for (int i = 0; i < w->NQ; i++) if (graph_has_edge(&g, w->queries[i].u, w->queries[i].v)) found++;
    r->ms[4] = now_ms() - t0;  r->check[4] = found;

    /* 5: insert pathways */
    long long added = 0;
    t0 = now_ms();
    for (int i = 0; i < w->NI; i++) added += graph_add_edge(&g, w->ins[i].u, w->ins[i].v, w->ins[i].w);
    r->ms[5] = now_ms() - t0;  r->check[5] = added * 1000000LL + g.nedges;

    /* 6: delete pathways */
    long long removed = 0;
    t0 = now_ms();
    for (int i = 0; i < w->ND; i++) removed += graph_remove_edge(&g, w->del[i].u, w->del[i].v);
    r->ms[6] = now_ms() - t0;  r->check[6] = removed * 1000000LL + g.nedges;

    /* 7: delete buildings */
    long long gone = 0;
    t0 = now_ms();
    for (int i = 0; i < w->NVD; i++) gone += graph_remove_vertex(&g, w->vdel[i]);
    r->ms[7] = now_ms() - t0;  r->check[7] = gone * 1000000LL + g.nedges;

    free(order); free(dist); free(prev);
    graph_destroy(&g);
}

static void run_scalability_study(void) {
    const int sizes[3] = { 1000, 2000, 3000 };
    Result res[3][2];                                   /* [size][0=list, 1=matrix] */
    int same = 1;

    heading("8. SCALABILITY STUDY - random campuses with 1000, 2000 and 3000 buildings");
    printf("\n  Each campus: random spanning tree + extra pathways = 3V pathways (average degree about 6)\n"
           "  Running (a few seconds)...\n");
    fflush(stdout);
    for (int s = 0; s < 3; s++) {
        Workload w; make_workload(&w, sizes[s]);
        for (int k = 0; k < 2; k++) bench_run(&w, k, &res[s][k]);
        for (int op = 0; op < NOPS; op++) if (res[s][0].check[op] != res[s][1].check[op]) same = 0;
        free_workload(&w);
    }

    printf("\n  MEMORY  (core structure only, 64-bit: pointer = 8 B, int = 4 B, list node = %zu B)\n", sizeof(Edge));
    printf("  %6s %9s | %12s %14s %9s | %12s | %16s\n",
           "V", "E built", "List (KB)", "Matrix (KB)", "Mat/List", "Break-even E", "List @50% dense");
    for (int s = 0; s < 3; s++) {
        long V = sizes[s], E = res[s][0].edges;
        size_t lb = list_bytes(V, E), mb = mat_bytes(V);
        long breakEven = V * (V - 2) / 8;
        size_t dense = list_bytes(V, V * (V - 1) / 4);
        printf("  %6ld %9ld | %12.1f %14.1f %8.1fx | %12ld | %13.1f KB\n",
               V, E, kb(lb), kb(mb), (double)mb / (double)lb, breakEven, kb(dense));
    }
    printf("  (break-even: matrix becomes the smaller structure once E > V(V-2)/8)\n");

    printf("\n  TIME in milliseconds   (L = adjacency list, M = adjacency matrix)\n");
    printf("  %-38s | %19s | %19s | %19s\n", "Operation", "V = 1000", "V = 2000", "V = 3000");
    printf("  %-38s | %9s %9s | %9s %9s | %9s %9s\n", "", "L", "M", "L", "M", "L", "M");
    for (int op = 0; op < NOPS; op++) {
        printf("  %-38s", OPNAME[op]);
        for (int s = 0; s < 3; s++) printf(" | %9.4f %9.4f", res[s][0].ms[op], res[s][1].ms[op]);
        printf("\n");
    }
    printf("\n  Verification: list and matrix returned identical answers for all %d operations at every size -> %s\n",
           NOPS, same ? "PASS" : "FAIL");
}

static void show_complexity_table(void) {
    heading("9. COMPLEXITY SUMMARY  (V buildings, E pathways, deg = pathways at one building)");
    printf("\n  %-26s %-26s %-22s\n", "Operation", "Adjacency list", "Adjacency matrix");
    printf("  %-26s %-26s %-22s\n", "--------------------------", "--------------------------", "----------------------");
    printf("  %-26s %-26s %-22s\n", "Memory",                 "O(V + E)",                   "O(V^2)");
    printf("  %-26s %-26s %-22s\n", "Is there a pathway u-v?", "O(deg)",                     "O(1)");
    printf("  %-26s %-26s %-22s\n", "Insert pathway",         "O(deg)  (sorted insert)",    "O(1)");
    printf("  %-26s %-26s %-22s\n", "Delete pathway",         "O(deg)",                     "O(1)");
    printf("  %-26s %-26s %-22s\n", "Insert building",        "O(1)  (free-id stack)",      "O(1)  (free-id stack)");
    printf("  %-26s %-26s %-22s\n", "Delete building",        "O(deg * avg deg)",           "O(V)");
    printf("  %-26s %-26s %-22s\n", "BFS / DFS",              "O(V + E)",                   "O(V^2)");
    printf("  %-26s %-26s %-22s\n", "Dijkstra",               "O((V + E) log V)",           "O(V^2)");
    printf("\n");
}

/* =================================================================== */
int main(void) {
    Campus c;
    campus_init(&c);
    build_demo_campus(&c);

    printf("CAMPUS NAVIGATION OPTIMIZATION  -  weighted graph, queues and stacks in C\n");
    show_representations(&c);
    show_traversals(&c);
    show_shortest_paths(&c);
    show_navigation(&c);
    show_updates(&c);
    run_scalability_study();
    show_complexity_table();

    campus_destroy(&c);
    return 0;
}
