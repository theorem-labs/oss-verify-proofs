(*           (side-2 MODEL-OK, piece MokInvA; DRAFT r0           , DEV, definitions and statement shapes only): the
   invariant between the ASan allocator's model state (Spec/AsanCtrl.astate) and lps's kernel model along main's run,
   and the per-call statements AllocSafeA proves against it. Read against lps (scratch/lps-src2): a contained rw
   MAP_FIXED (mmap_fixed_rw_next) keeps vm_maps and cuts the range out of vm_noaccess; with_mmap_replacement forgets the
   range's lazy entries (re-adding them only for MAP_NORESERVE); nonlazy_bytes = live_bytes of (vm_maps minus
   vm_noaccess) minus the lazy list (LibA/AcctCore).
   The kernel side ([mok_kinv]):
   - K1: the allocator's reserved space (the start-up's F_NORES map B6 / L6, AsanCtrl.v:240) and its pointer-array
     reserve (B8, AsanCtrl.v:243) are vm_maps entries;
   - K2: inside the space, an address is accessible (not in vm_noaccess) exactly when the allocator has carved it
     (a class's user bytes or free array, or the start-up's extra page), and a carved address is not lazy;
   - K3: likewise the pointer array's committed prefix;
   - K4: every large chunk the allocator holds (live or quarantined: asec_ranges) is its own accessible, non-lazy
     vm_maps entry;
   - K5: nonlazy bytes at most the start's plus what the allocator has carved, committed and holds in large chunks.
   The footprint side ([mok_finv]): footprint_ok over the lazy list, and A's size at most the start's allowed pages,
   the shadow of K2-K4's accessible bytes, and two edge pages for each large mapping made so far ([k]).
   The allocator's own invariants ride along: AsanQTotM.akeep, HighWaterA.ahw / hw_ok.
   r3 (          ): mmap-port's        proposal adopted word for word from its MokInvXA r0 (        ): [mok_kext]
   (K6-K12) and [mok_finvy] (one more A page per pointer-array commit); the Calls now carry both, and a malloc's k grows
   by [kinc n] (0 for a primary request,        's        point), not by 1.
   r4 (          ): mmap-port's        r4 block adopted word for word from its env-mok text (        ): mok_finvy counts
   A outside the held ranges' shadows (sec_page), mx_band -> mx_place, mx_count over all entries, the gap map, K13 / K14.
   r5 (                   ): CAPH; the Calls take HighWaterA's request premises, and their posts drop [within st'].
   r6 (                   ): mx_place says a held large range is at least two pages (ROOM_MAX counts them so).
   r7 (note room-design       ): ROOM_MAX's third inequality, row 3's gap, at a new Calls variable RMAP_MAX.
   r8 (                   ): AMALLOC_SAFE takes `is_primary n = false -> sec_map_size n <= RMAP_MAX`.
   r9 (mmap-port       ): its r6 field block word for word (env-mok         ): mx_place's two-page conjunct last,
   K15 mx_secs_sep, K16 mx_lazy_al, K17 my_nw.
   r10 (              ): CAPH bounds carved_total only (r5's form was false); AMALLOC_SAFE / AFREE_SAFE take the
   pointer-array and large-bytes bounds as premises.
   r11 (              ): CAPH also takes        's HwFaA.fa_ok (the free arrays' bound); the Calls take it too.
   r12 (                   ): the Calls take `minvA mo /\ m_halted mo = None` (OWNA_A has them) *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanPlan.
Import ListNotations.
Open Scope Z_scope.

Definition in_rng (a lo n : Z) : Prop := lo <= a < lo + n.

(** the bytes the allocator has made accessible inside its reserved space *)
Definition carved (st : astate) (a : Z) : Prop :=
  (exists c, 1 <= c <= 31 /\
     (in_rng a (region_beg st c) (c_mapped_user (get_cls st c)) \/
      in_rng a (region_beg st c + K_FREEARR_OFF) (c_mapped_free_array (get_cls st c))))
  \/ in_rng a (a_space_beg st + K_SPACE_SIZE) 0x1000.

(** the pointer array's committed prefix (each commit maps K_PTRARR_COMMIT = 8 * K_CHUNKS_BLOCK bytes) *)
Definition ptr_committed (st : astate) (a : Z) : Prop := in_rng a (a_ptr_array st) (8 * a_nres st).

(** what those cost in backed bytes *)
Definition carved_total (st : astate) : Z :=
  fold_right Z.add 0
    (map (fun c => c_mapped_user (get_cls st c) + c_mapped_free_array (get_cls st c)) (map Z.of_nat (seq 1 31)))
  + 0x1000.
(** r2: the large ranges the kernel holds for the allocator: the held chunks' (asec_ranges) and [xs], the IN-FLIGHT ones
    - mapped by large_alloc but not yet in a_live (until finish), or popped from the quarantine and not yet unmapped
    (between recycle and large_dealloc's munmap);        's HighWaterA.ahwx carries the same idea for chunks *)
Definition secs (st : astate) (xs : list (Z * Z)) : list (Z * Z) := asec_ranges st ++ xs.
Definition sec_totalx (st : astate) (xs : list (Z * Z)) : Z :=
  fold_right Z.add 0 (map (fun iv => snd iv - fst iv) (secs st xs)).
Definition sec_total (st : astate) : Z := sec_totalx st [].

(** the kernel side *)
Record mok_kinvx (B6 L6 B8 NL0 : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) : Prop := MKINV {
  mk_space_map : In (Z_to_bv 64 B6, Z_to_bv 64 L6) (vm_maps (m_vmmaps mo));
  mk_space_in : B6 <= a_space_beg st /\ a_space_beg st + K_SPACE_SIZE + 0x1000 <= B6 + L6;
  mk_ptr_map : In (Z_to_bv 64 B8, Z_to_bv 64 K_PTRARR_RESERVE) (vm_maps (m_vmmaps mo)) /\ a_ptr_array st = B8;
  mk_carved : forall a, B6 <= a < B6 + L6 ->
      (carved st a <-> ~ MainExport.in_ivs a (vm_noaccess (m_vmmaps mo)));
  mk_ptr : forall a, B8 <= a < B8 + K_PTRARR_RESERVE ->
      (ptr_committed st a <-> ~ MainExport.in_ivs a (vm_noaccess (m_vmmaps mo)));
  mk_nolazy : forall a, (carved st a \/ ptr_committed st a) ->
      page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false;
  mk_sec : forall mb e, In (mb, e) (secs st xs) ->
      In (Z_to_bv 64 mb, Z_to_bv 64 (e - mb)) (vm_maps (m_vmmaps mo))
      /\ (forall a, mb <= a < e -> ~ MainExport.in_ivs a (vm_noaccess (m_vmmaps mo))
                               /\ page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false);
  mk_nonlazy : nonlazy_bytes mo <= NL0 + carved_total st + 8 * a_nres st + sec_totalx st xs
}.
Definition mok_kinv (B6 L6 B8 NL0 : Z) (st : astate) (mo : Model) : Prop := mok_kinvx B6 L6 B8 NL0 st [] mo.

(** the footprint side: k = the large mappings made so far on this path (AllocCountA's (N1) bounds it) *)
Definition shadow_pages_boundx (st : astate) (xs : list (Z * Z)) : Z :=
  (carved_total st + 8 * a_nres st + sec_totalx st xs) / 8 / page_size
  + 2 * (31 + 1 + Z.of_nat (length (secs st xs))).
Definition shadow_pages_bound (st : astate) : Z := shadow_pages_boundx st [].

Record mok_finvx (NA0 : Z) (k : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) (RNG : footprint) (A : alw)
    : Prop := MFINV {
  mf_fp : footprint_ok (m_vm_lazy mo) A RNG;
  mf_fin : exists L, List.NoDup L /\ (forall p, A p -> In p L) /\
             Z.of_nat (length L) <= NA0 + shadow_pages_boundx st xs + 2 * k
}.
Definition mok_finv (NA0 k : Z) (st : astate) (mo : Model) (RNG : footprint) (A : alw) : Prop :=
  mok_finvx NA0 k st [] mo RNG A.

(** r3: mmap-port's MokInvXA r0 (        ), word for word but for the module paths (APS = AsanPlanSound.APS):
    K6 the space's alignment (a carve's shadow then starts on a page); K7 separate vm_maps entries (a commit raises
    nonlazy_bytes by at most its length; NodesA.nslack's hypothetical replacements likewise); K8 the reserved list
    misses the space and the pointer-array reserve, both below alloc_top (the commit's nsafeA0); K9 the two shadow
    mappings (release_shadow's DONTNEED is modeled only over a mapped, unprotected, unreserved range) and each large
    range in Spec/Gap's band; K10 the band's entry count and the mapped bytes (row 3's gap); K11 the model's interval
    lists well formed, nothing materialized; K12 a commit starts on a page *)
Record mok_kext (B6 L6 B8 N0 Y0 : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) : Prop := MKEXT {
  mx_align : a_space_beg st mod K_ALIGN = 0;
  mx_seps : AsanPlanSound.APS.seps (vm_maps (m_vmmaps mo));
  mx_resv : 0 <= B6 /\ 0 <= B8
            /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 B6) (Z_to_bv 64 L6) = true
            /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 B8) (Z_to_bv 64 K_PTRARR_RESERVE) = true
            /\ B6 + L6 <= alloc_top (m_vmmaps mo) /\ B8 + K_PTRARR_RESERVE <= alloc_top (m_vmmaps mo)
            /\ AsanPlan.AP.MBASE_MIN <= bv_unsigned (vm_mmap_base (m_vmmaps mo))   (*     (           ): the mmap base's floor (T's am_mbase), BEFORE the CEIL conjunct *)
            /\ Gap.CEIL <= alloc_top (m_vmmaps mo) <= 2 ^ 47;    (* r4 proposal: the top's place (sp window) *)
  mx_shadow : (forall ib, In ib [(LOW_SHADOW_ADDR, LOW_SHADOW_LEN); (HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN)] ->
                In (Z_to_bv 64 (fst ib), Z_to_bv 64 (snd ib)) (vm_maps (m_vmmaps mo))
                /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 (fst ib)) (Z_to_bv 64 (snd ib)) = true
                /\ region_free (vm_noaccess (m_vmmaps mo)) (Z_to_bv 64 (fst ib)) (Z_to_bv 64 (snd ib)) = true)
              /\ In (Z_to_bv 64 GAP_ADDR, Z_to_bv 64 GAP_LEN) (vm_maps (m_vmmaps mo));   (* r4 proposal: the gap map *)
  (* r4 proposal: a large range lies wholly below the low shadow or above the high one (lps grants any free range
     below alloc_top, not only Spec/Gap's band), so its shadow is inside one shadow mapping *)
  mx_place : forall mb e, In (mb, e) (secs st xs) ->
               0 < mb < e /\ mb mod 4096 = 0 /\ e mod 4096 = 0 /\ e <= alloc_top (m_vmmaps mo)
               /\ (e <= LOW_SHADOW_ADDR \/ HIGH_SHADOW_ADDR + HIGH_SHADOW_LEN <= mb)
               /\ mb + 8192 <= e;   (* r6 proposal (                   ): two pages at least, as ROOM_MAX counts *)
  (* r4 proposal: ALL entries counted, so an unmap of an out-of-band range still lowers the count *)
  mx_count : Z.of_nat (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo))) <= N0 + Z.of_nat (length (secs st xs))
             /\ live_bytes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= Y0 + sec_totalx st xs;
  mx_wf : BackingAlgebra.model_ivs_wf mo /\ m_vm_materialized mo = [];
  mx_nres : a_nres st mod K_CHUNKS_BLOCK = 0;
  (* r4 proposal, K13: lps's own ledger invariant (State.v noaccess_pages_owned): every protected byte lies on a page a
     vm_maps entry touches, so a fresh grant (free of vm_maps, page aligned) holds no protected byte *)
  mx_owned : noaccess_pages_owned (m_vmmaps mo);
  (* r4 proposal, K14: the same for the lazy list: a lazy page is touched by a vm_maps entry, so a fresh grant holds no
     lazy page *)
  mx_lazy_owned : forall p, page_in_ranges p (m_vm_lazy mo) = true ->
                    exists b s, In (b, s) (vm_maps (m_vmmaps mo))
                      /\ bv_unsigned b < bv_unsigned p + page_size /\ bv_unsigned p < bv_unsigned b + bv_unsigned s;
  (* r6 proposal, K15: the held large ranges start apart and miss the space and the pointer-array reserve (an unmap
     removes exactly its own vm_maps entry; the space's protection is untouched by it) *)
  mx_secs_sep : List.NoDup (map fst (secs st xs))
                /\ forall mb e, In (mb, e) (secs st xs) ->
                     (e <= B6 \/ B6 + L6 <= mb) /\ (e <= B8 \/ B8 + K_PTRARR_RESERVE <= mb);
  (* r6 proposal, K16: the lazy list is page aligned (K4's page-level "not lazy" is then byte-level, which an unmap's
     backed-bytes count needs) *)
  mx_lazy_al : forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0
}.

Definition shadow_pages_boundy (st : astate) (xs : list (Z * Z)) : Z :=
  shadow_pages_boundx st xs + a_nres st / K_CHUNKS_BLOCK.

(** r4 proposal: a page of a held large range's shadow *)
Definition sec_page (st : astate) (xs : list (Z * Z)) (p : word) : Prop :=
  exists mb e y, In (mb, e) (secs st xs) /\ shad mb <= y < shad e /\ p = page_base_of y.

(** r4 proposal: A outside the held ranges' shadows is counted on its own, with the carving, the commits and two edge
    pages per large mapping made and no longer held; a held range's shadow pages are free (they are paid back at its
    unmap, after release_shadow gave the inside back). MokInvXA.finvy_coarse gives back r3's bound. *)
Record mok_finvy (NA0 k : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) (RNG : footprint) (A : alw) : Prop := MFINVY {
  my_fp : footprint_ok (m_vm_lazy mo) A RNG;
  my_fin : exists L, List.NoDup L /\ (forall p, A p -> In p L \/ sec_page st xs p) /\
             Z.of_nat (length L) + 2 * Z.of_nat (length (secs st xs))
               <= NA0 + (carved_total st + 8 * a_nres st) / 8 / page_size + 2 * (31 + 1)
                  + a_nres st / K_CHUNKS_BLOCK + 2 * k;
  (* r6 proposal, K17: no footprint item wraps past 2^64 (a DONTNEED keeps what lies outside its range; a wrapping
     item could lie outside and still touch it) *)
  my_nw : forall b j, RNG b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64
}.

(** r3: the large mappings a malloc of [n] makes: none for a primary request, one for a large one *)
Definition kinc (n : Z) : Z := if AsanCtrl.is_primary n then 0 else 1.

(** the per-call statements AllocSafeA proves (shapes; NMAX fixed by the room budget, RESV / ATOP the instance's) *)
Section Calls.
  Variables (NMAX : nat) (ATOP : Z) (RESV : list (Z * Z)) (B6 L6 B8 NL0 NA0 N0 Y0 : Z) (H : Z -> Z).
  (** the run's maxima (                    carving, pointer array, large chunks held; K_SEC = AllocCountA's (N1)) *)
  Variables (CARVE_MAX PTR_MAX SEC_MAX K_SEC : Z).
  (** r7: the largest length a large map asks (sec_map_size of the largest request; read_all's 64 MiB buffer) *)
  Variable RMAP_MAX : Z.
  (** r7 (         , option (3)): the Calls are walks at ROOM_A's node predicate PhiA (minvA, halted, nsafeA, NF, noNR,
      roomA at every event), as MokLogicA's *)
  Local Notation TSQ := (tsafeQ node nstepA (MokA.PhiA NMAX) MokA.fstepS2 MokA.alw_stepA (acct_ok NMAX)).

  (** the room, as two inequalities on the maxima: backed bytes with NMAX pages to spare fit the limit, and A's bound
      fits NMAX. r3: + one A page per pointer-array commit (shadow_pages_boundy). Row 3's gap (Spec/Gap's
      (N + 1) * (R + 4095) + T <= CEIL - FLOOR at mx_count's N / T) adds a third inequality once mmap-port's row-3
      check names R; it is not in r3. *)
  Definition ROOM_MAX (lim : Z) : Prop :=
    NL0 + CARVE_MAX + PTR_MAX + SEC_MAX + Z.of_nat NMAX * page_size <= lim
    /\ NA0 + (CARVE_MAX + PTR_MAX + SEC_MAX) / 8 / page_size + 2 * (32 + SEC_MAX / (2 * page_size))
         + PTR_MAX / (8 * K_CHUNKS_BLOCK) + 2 * K_SEC <= Z.of_nat NMAX
    (* r7 (note room-design       ): row 3's gap, for ROOM_A's NF at the large map (MmNodeA.secmap_no_errno via
       Spec/Gap): N = mx_count's N0 + the held ranges (each >= 2 pages, mx_place) + one in flight, T = Y0 + their
       bytes + the one in flight, R = RMAP_MAX *)
    /\ (N0 + SEC_MAX / (2 * page_size) + 2) * (RMAP_MAX + 4095) + Y0 + SEC_MAX + RMAP_MAX <= Gap.CEIL - Gap.FLOOR.

  (** a state within the maxima *)
  Definition within (st : astate) : Prop :=
    carved_total st <= CARVE_MAX /\ 8 * a_nres st <= PTR_MAX /\ sec_total st <= SEC_MAX.

  (** r3: the kernel side the Calls keep: K1-K5 and K6-K12, with no range in flight *)
  Definition kall (st : astate) (mo : Model) : Prop :=
    mok_kinv B6 L6 B8 NL0 st mo /\ mok_kext B6 L6 B8 N0 Y0 st [] mo.

  (** r5 (                   ): the caps the high water gives. A state with hw_ok H (and the allocator's invariants)
      is within the maxima (the per-class sum                     computes), so every intermediate state of a call is,
      and a carve has its room at the moment it happens. AMALLOC_SAFE / AFREE_SAFE take it, and HighWaterA's
      HW_MALLOC / HW_FREE request premises in place of [within st]; their posts no longer ask [within st'] *)
  (** r10 (              ): CAPH bounds the primary carving only; the r5 form (all of [within]) was false, since the
      three premises bound neither the large chunks, nor the pointer array, nor (until HighWaterA's free-array clause)
      the free arrays. The large and pointer-array parts are the Calls' own premises below *)
  Definition CAPH : Prop := forall st, akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st ->
    HwFaA.fa_ok st -> carved_total st <= CARVE_MAX.

  (** malloc: at most [kinc n] more large mappings *)
  Definition AMALLOC_SAFE : Prop :=
    CAPH ->
    forall lim st mo RNG A k n,
      ROOM_MAX lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k -> k + kinc n <= K_SEC ->
      akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st -> 0 <= n ->
      minvA mo -> m_halted mo = None ->   (* r12 (                   ): PhiA's state half at the walk's start *)
      (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))
                              /\ held st [] 0 (class_id (needed_size n)) <= H (class_id (needed_size n))) ->
      (is_primary n = false -> sec_room st) ->
      (is_primary n = false -> sec_map_size n <= RMAP_MAX) ->   (* r8,                      row 3's gap *)
      (* r10 (              ): the pointer array's one possible commit and the large range's bytes fit the maxima *)
      8 * (a_nres st + K_CHUNKS_BLOCK) <= PTR_MAX ->
      sec_total st + (if is_primary n then 0 else sec_map_size n) <= SEC_MAX ->
      kall st mo -> mok_finvy NA0 k st [] mo RNG A ->
      TSQ RNG A (aembed ATOP (amalloc ATOP RESV st n)) mo
        (eQ (fun '(st', _) RNG' A' mo' =>
               exists k', k <= k' <= k + kinc n /\ kall st' mo' /\ mok_finvy NA0 k' st' [] mo' RNG' A')).

  (** free (r1): the same shape; free makes no large mapping, so k stays. Its tree is afree's (recycle, drain,
      cache_dealloc / ensure_free_array, large_dealloc's release_shadow + munmap). r5: HW_FREE's premises *)
  Definition AFREE_SAFE : Prop :=
    CAPH ->
    forall lim st mo RNG A k p ch,
      ROOM_MAX lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k <= K_SEC ->
      akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st ->
      minvA mo -> m_halted mo = None ->   (* r12: PhiA's state half at the walk's start *)
      (a_live st) !! p = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
      cls_room (get_cls st K_BATCH_CLASS) -> held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS ->
      8 * a_nres st <= PTR_MAX -> sec_total st <= SEC_MAX ->   (* r10 (              ): free never grows them *)
      kall st mo -> mok_finvy NA0 k st [] mo RNG A ->
      TSQ RNG A (aembed ATOP (afree st (Some p))) mo
        (eQ (fun st' RNG' A' mo' => kall st' mo' /\ mok_finvy NA0 k st' [] mo' RNG' A')).
End Calls.
