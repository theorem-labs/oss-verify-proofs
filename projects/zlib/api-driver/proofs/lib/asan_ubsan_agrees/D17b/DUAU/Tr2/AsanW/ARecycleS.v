(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/ARecycleS.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                md5
                                     paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: REVIEW-DEC: values, kept: 1048576 (the node region's length), 65536 (a 64 KiB length; its image-low uses are AddrAU.img_lo, fix 3), 262144 / 262143 (the 2^18 mapping granularity and its mask); REVIEW-HEX: values, kept: the ASan runtime layout constants 0x10007fff8000 / 0x10007fef8000 / 0x2008fff7000 / 0x7fff8000 (high memory / shadow bounds, the same runtime on AU),         (the offset of the internal allocator placeholder's end; the same symbol size on AU, AU AQConst row),         (a 64 KiB object-size floor), 0xCC6E96B9CC6E96B9 (a magic value).
   Hand fixes: none.
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(*                          (                     ,           's W3-refill bundle       ,                           
           , layer 2; api r2          ASAN, pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecycleS.v = the r2 port of tree
   a1 D17b/AsanW/ARecycleS.v (replay 0), names and statements kept. Base:           's               (2 LIT by symbol +
   offset, 2 BIGLIT left as they are) then              (10 From lines), run by my                     No hand edit: the
                  rows are sizes (65536, 1048576), kept. Symbol plus offset only. *)
(* reloc14 b98f1db43667532181866f0dbdf148d3 *)
(*           (the reuse code; r0, scope note reusescope
            ): the machine contracts of the runtime's recycle path on the set-16 dsl ASan image, one per piece, each
   against the Spec/AsanCtrl function it implements, in the relocated F_* form (AsanW/F_adrain, F_afree_tail):
   | piece | runtime function | model |
   |---|---|---|
   | W1 | Quarantine::Drain's Recycle branch (extends F_adrain) | drain (M2) |
   | W2 | Quarantine::Recycle | recycle |
   | W3 | QuarantineCache::MergeBatches | merge_batches |
   | W4 | Quarantine::DoRecycle | do_recycle |
   | W5 | QuarantineCallback::Recycle (per chunk) | recycle_chunk |
   | W6 | SizeClassAllocator64LocalCache::Deallocate + DrainHalfMax | cache_dealloc |
   | W7 | SizeClassAllocator64::ReturnToAllocator | ensure_free_array's give-back half |
   | W8 | LargeMmapAllocator::Deallocate (+ the shadow's madvise, UnmapOrDie) | large_dealloc (M1) |
   r0 states W3, the leaf every other piece's batch bookkeeping follows. The pcs are AddrA's symbols, so S17's AddrA
   moves them (the runtime code moved +0x30 at S17, so my scope note's "these addresses should not move" was wrong).
   r1 (          ): W7 (ReturnToAllocator) and W6 (LocalCache::Deallocate with DrainHalfMax), in F_aensure.ensure_spec's
   continuation form over ARep's acache_cells / aregion_cells / afreearray (the cache-side half of cache_dealloc); W5p
   (QuarantineCallback::Recycle on a primary chunk).
   r2 (          ): W4 (DoRecycle), W2 (Recycle) and W1 (Drain's recycle branch), over the whole heap representation:
   AREP with the quarantine hole off ([hq_off]) while batches sit in the recycler's tmp cache, and the quarantine with
   the recycle mutex held ([AQUARr_at]) between Drain's TryLock and Recycle's Unlock. W1 states the model piece as
   drain's recycle branch itself, so it does not wait for (M2)'s drain.
   r3 (          ): W8 (LargeMmapAllocator::Deallocate) over ASec's secondary-chunk representation, against (M1)'s
   large_dealloc (poison0, release_shadow's madvise, munmap). Its madvise point means what it should only once
   Spec/AsanEmbed maps AMadvise to Lib/Nodes' NMadvise (LN1); with the provisional `Ret Unr` it is vacuous there, so W8
   is not to be walked before LN1 lays. r3 lays with or after (M1).
   r4 (          , mmap-port's (Q) fit points, note qshape): qnumR's global bound is 2 * Q_MAX + Q_CACHE +
   Q_BATCH_BYTES (a free appends up to its chunk and a fresh batch after the local cache already sits at Q_CACHE);
   W4's continuation names the busy list it leaves ([xrec] over the recycled keys) and W2's says no live entry
   went; W6 / W5p / W4 / W2's continuations see the model's success-path state (Spec/AsanCtrlSt, mmap-port's
         ); W1 is DROPPED: its AREP premise bounds the local cache by Q_CACHE, which Drain's entry exceeds (the free
   path reaches Recycle through F_afreeC_iface.put_torec_stmt, then W2). drain_r stays, as (M2)'s text.
   r5 (          , mmap-port's FINAL list of       , after the walks of W3 / W5p / W6): W3 merge_stmtA is
   F_amerge.merge_stmtA2 (ATOP <= lo, the batches between AIMG_HI and ATOP, batches_bytes bs < 2^63, T at or above
   sp in place of r4's three disjunctions); W5p qcrp_stmtA is F_aqcr.qcrp_stmtA2 (the callback object in the frame
   and the footprint, the slot inside its class's mapped user area below the free array, the size a nonzero u32);
   lcd_pre gains al_t L mod 4096 = 0 (Deallocate's amoadd.d on the stat word) and W6 lcd_stmtA gains
   (ki + 1) * size_of_class c <= K_FREEARR_OFF (the compact pointer); W2 / W4 / W8 / W5s's continuations gain a
   footprint clause like W6's (mmap-port 10-31       ): recy_W for a recycle, lda_W for the large free; both
   name every secondary chunk's header, which W8's swap-remove may write. (f) (mmap-port's        addendum to the same
   list): W5s / W8 take rng_aimg RNG (both read and write the allocator instance in the image), and W5s's comment no
   longer says Recycle clears or poisons a secondary chunk.
   r6 (          , W4's FINAL list: mmap-port closed W4 at        against these texts, word for word; and W2's filed
   items): (g) W5s / W8 take rng RNG (al_ctx L) 4096 (GetCurrentThreadStats reads ctx + 152); W2 and W4 take
   `ah_sec H <-> ASEC_of`, and W4's entry turns the secondary hole off (hqs_off) and states ASec at qplus st bs,
   because recycle_st has already taken T's batches out of a_qglob while the array still lists their secondary
   chunks; (h) W8 names its stats object, S = AINSTANCE + 688; (i) W5s / W8 take RSEC cs RNG; (j) W5s / W8's
   continuations no longer say the chunk's pages read None (the munmap decoder keeps both RgDone answers, and nothing
   downstream reads the clause); (k) W5s / W8 take arelro m (release_shadow's madvise); (p) their continuations give
   the thread's 46 stats words; (o) (o') (v) W6 / W5p's continuations take lcd_retB; W4 takes (s) bytes =
   batches_bytes bs, (t) the entries' primary keys distinct, (w) ATOP <= T; W4 and W2 take (l) arng (at qplus st bs
   for W4, at st for W2), (n) a_cinit st = true, (q) ahole_laws H and (r) adepot_mframe H (NEW), and (m) their
   continuations drop wmono (W8 unmaps); (x) W7's rta_ret states EnsureFreeArraySpace's ensure_ret from m0, the
   memory after ReturnToAllocator's own frame stores and its taking of the region mutex (RI + 0), not from W7's entry
   memory (mmap-port         the r1 text was false at RI + 0). The W8 / W5s / W6 / W5p / W4 texts are
   F_aldaB.lda_stmtB,
   ADorecC.qcrs_stmtA6, F_adorecB.lcd_stmtB / qcrp_stmtB and ADorecS.dorec_stmtA2, renamed.
   r7 (          , mmap-port's W7 walk, notes                 /              ): W7's rta_stmtA takes (y1) / (y2)
   the chunk array apart from the thread's stats words and the free array's shadow (EnsureFreeArraySpace writes
   both before the copy) and (y3) 4 * num_freed <= mapped_free_array (its growth case zeroes the pages past
   mapped_free_array, under the old entries otherwise); (y3') lcd_pre carries the same, from awf.
   r8 (          , mmap-port's AFreeRec look, note r8-arng       ): (z1) / (z2) W4's and W2's continuations
   give arng at the end footprint (afree_post's AHEAP_P needs it after a recycle; a free array EnsureFreeArraySpace
   grows enters RNG' only through this chain).
   r9 (          , the release path after NodesA's DONTNEED step,           item 1; ASysUnmapS r4): W8 releases the
   chunk's shadow pages, which leave the footprint, so W8's (lda_stmtA) and W5s's (qcrs_stmtA) continuations get
   AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' in place of fp_le.
   r10 (       , the release path,          ;                            ): W4's (dorec_stmtA) and W2's (rec_stmtA)
   continuations get AFpZone.fpk L (every range apart from the secondary-chunk zone's shadow is kept) in place of
   fp_le. Each chunk's own release stays exact (W5s / W8: fp_keep over its shadow, which DREC needs for the other
   chunks); above it nothing carries a zone range, and the heap's footprint comes back through arng.
   Statements only, with the one helper lemma the statement needs. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_aensure AFpKeep AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.   (* r4: the success-path states *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ARecycleS.
Context {rc : runConstT}.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W3: QuarantineCache::MergeBatches(to_deallocate)                                                               *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_MERGE : Z := AddrAU.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_.
(** its frame: 16 bytes (ra only); CheckFailed is reached only on a broken cache (a batch below sizeof, an empty list) *)
Definition MERGE_STK : Z := 16.

(** merge_batches over the batches AND their slots / chunk-header slots (ARepQ.qbatchc): the machine moves the next
    batch's header array behind the current one's (the merged batch keeps the current slot, its chunk slots are the
    next's then the current's, as b_chunks), and the emptied next batch keeps its own slot *)
Fixpoint merge_bq (cur : abatch * qbatchc) (rest : list (abatch * qbatchc)) {struct rest}
    : list (abatch * qbatchc) * list (abatch * qbatchc) * Z :=
  match rest with
  | [] => ([cur], [], 0)
  | nx :: rest' =>
      if b_count (fst cur) + b_count (fst nx) <=? Q_BATCH then
        let cur' := (mkABatch (b_count (fst cur) + b_count (fst nx))
                              (b_size (fst cur) + (b_size (fst nx) - Q_BATCH_BYTES))
                              (b_chunks (fst nx) ++ b_chunks (fst cur)),
                     mkQB (qb_slot (snd cur)) (qb_ks (snd nx) ++ qb_ks (snd cur))) in
        let '(l, ex, exb) := merge_bq cur' rest' in
        (l, (mkABatch 0 Q_BATCH_BYTES [], mkQB (qb_slot (snd nx)) []) :: ex, exb + Q_BATCH_BYTES)
      else
        let '(l, ex, exb) := merge_bq nx rest' in
        (cur :: l, ex, exb)
  end.

(** the batch half of merge_bq is merge_batches *)
Lemma merge_bq_fst : forall rest cur,
  let '(l, ex, exb) := merge_bq cur rest in
  merge_batches (fst cur) (map fst rest) = (map fst l, map fst ex, exb).
Proof.
  induction rest as [|nx rest IH]; intros cur; cbn [merge_bq merge_batches map].
  - reflexivity.
  - destruct (_ <=? _) eqn:E.
    + match goal with |- context [merge_bq ?c rest] => specialize (IH c) end.
      destruct (merge_bq _ rest) as [[l ex] exb]. cbn [fst] in IH |- *. rewrite IH. reflexivity.
    + specialize (IH nx). destruct (merge_bq nx rest) as [[l ex] exb]. rewrite IH. reflexivity.
Qed.

(** MergeBatches' post: back at ra, callee-saved kept; the cache at AQ_GCACHE holds the merged list with its size less
    the extracted batches' bytes, the empty cache [T] (the caller's tmp) holds the extracted batches in extraction
    order with their bytes; the memory changed only in the frame, the two cache headers and the batches *)
Definition merge_post (L : alayout) (T : Z) (bs : list abatch) (qs : list qbatchc) (bytes : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : amem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (m' : amem) (gl ex : list (abatch * qbatchc)) (exb : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ (match combine bs qs with [] => gl = [] /\ ex = [] /\ exb = 0
                                 | c :: rest => merge_bq c rest = (gl, ex, exb) end)
    /\ munch ((bv_unsigned sp - MERGE_STK, bv_unsigned sp) :: (AQ_GCACHE, AQ_GCACHE + 32) :: (T, T + 32)
              :: map (fun q => (abatch_addr L (qb_slot q), abatch_addr L (qb_slot q) + Q_BATCH_BYTES)) qs) m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ aqcache L m' AQ_GCACHE (map fst gl) (map snd gl) (bytes - exb)
    /\ aqcache L m' T (map fst ex) (map snd ex) exb.

(** W3: MergeBatches entered from Recycle with this = &quarantine.cache_ (AQ_GCACHE) and to_deallocate = an empty
    cache [T] in the caller's frame; every batch at least sizeof(QuarantineBatch) (ARepQ.qnum gives it), the batch
    slots distinct; r5: the stack above ATOP, every batch between AIMG_HI and ATOP, the batches' bytes below 2^63 (the
    size check and the counts), T at or above sp (in place of r4's three disjunctions) *)
Definition merge_stmtA : Prop :=
  forall (L : alayout) (RNG : footprint) (bs : list abatch) (qs : list qbatchc) (bytes T lo : Z) (m : amem)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
    ATOP <= lo ->
    Forall (fun q => AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP) qs ->
    batches_bytes bs < 2^63 ->
    aqcache L m AQ_GCACHE bs qs bytes ->
    Forall (fun b => Q_BATCH_BYTES <= b_size b) bs -> List.NoDup (map qb_slot qs) -> Forall (fun q => 0 <= qb_slot q) qs ->
    rw_cells asegs m T [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
    bv_unsigned sp <= T ->
    mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - MERGE_STK ->
    a0 = Z_to_bv 64 AQ_GCACHE -> a1 = Z_to_bv 64 T ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AQ_GCACHE 32 -> rng RNG T 32 ->
    Forall (fun q => rng RNG (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) qs ->
    evtF asegs RNG (merge_post L T bs qs bytes ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_MERGE) fc None m (seg_rom asegs)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the class lists of the representation (ARep.aconc) as the give-back moves them                                 *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** class [c]'s free list gains [ks] at its end (ReturnToAllocator appends to the free array) *)
Definition x_free_app (X : aconc) (c : Z) (ks : list Z) : aconc :=
  mkAConc (fun c' => if c' =? c then mkXClass (xc_free (x_cls X c) ++ ks) (xc_cache (x_cls X c)) else x_cls X c')
          (x_busy X).

(** class [c]'s cached list becomes [l] (Deallocate's store, DrainHalfMax's cut) *)
Definition x_cache_set (X : aconc) (c : Z) (l : list Z) : aconc :=
  mkAConc (fun c' => if c' =? c then mkXClass (xc_free (x_cls X c)) l else x_cls X c') (x_busy X).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W7: SizeClassAllocator64::ReturnToAllocator(mapper, stat, class_id, chunks, n_chunks)                           *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_RTA : Z :=
  AddrAU.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17ReturnToAllocatorEPNS_12MemoryMapperIS5_EEPNS_14AllocatorStatsEmPKjm.
(** its frame (128), EnsureFreeArraySpace's (F_aensure.ENSURE_STACK) and MaybeReleaseToOS's early return, with room *)
Definition RTA_STK : Z := 1024.

(** what ReturnToAllocator leaves, the free array's own region already grown by EnsureFreeArraySpace to the model's
    [st2] (F_aensure.ensure_ret's two cases): the region's num_freed raised by n, the free array holding the chunks at
    its end, the region's mutex released; the memory changed only in the frames, the region info, the free array's
    entries and new mapping with its shadow, and the thread's stats words *)
Definition rta_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (X : aconc) (c : Z) (ks : list Z)
    (lo : Z) (sj : list word) (m : amem) (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let n := Z.of_nat (length ks) in
  let r := get_cls st c in
  let st2' := put_cls c (cls_set_num_freed (c_num_freed r + n) (get_cls st2 c)) st2 in
  (* r6 (x): ReturnToAllocator's frame and the region mutex's word (taken) first, from m to m0; then
     EnsureFreeArraySpace from m0 (ensure_ret at its frame, 128 below sp), to mE; then ReturnToAllocator's stores *)
  exists m0 mE,
     munch [(bv_unsigned sp - 128, bv_unsigned sp); (aregion_info L c, aregion_info L c + 8)] m m0
  /\ wmono asegs m m0
  /\ F_aensure.ensure_ret L RNG (Z_to_bv 64 (bv_unsigned sp - 128)) st c (c_num_freed r + n) lo sj m0 st2 RNG' mE
  /\ munch [(bv_unsigned sp - RTA_STK, bv_unsigned sp); (aregion_info L c, aregion_info L c + ARI_STRIDE);
            (afreearr L c + 4 * c_num_freed r, afreearr L c + 4 * (c_num_freed r + n))] mE m'
  /\ wmono asegs mE m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
  /\ aregion_cells L st2' m' c /\ afreearray L st2' (x_free_app X c ks) m' c
  /\ F_aensure.m3_cells L m'.

(** W7: entered from DrainHalfMax with this = the allocator (AINSTANCE), class c, the chunks at CH (the cache's
    compact pointers of [ks]); EnsureFreeArraySpace's premises (F_aensure.ensure_spec's, at num_freed + n); the
    region's mutex free (aregion_cells' first two words); the free array as the representation says; the release
    interval off (m3_cells' release_to_os_interval_ms_ = -1, so MaybeReleaseToOS returns at once). The model piece
    is ensure_free_array at num_freed + n; the continuation takes the state ReturnToAllocator returns with *)
Definition rta_stmtA : Prop :=
  forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate) (X : aconc) (c lo CH : Z) (ks : list Z)
    (sj : list word),
    let r := get_cls st c in let n := Z.of_nat (length ks) in let mfa := c_mapped_free_array r in
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RTA_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 AINSTANCE -> a3 = Z_to_bv 64 c -> a4 = Z_to_bv 64 CH -> a5 = Z_to_bv 64 n -> 0 < n ->
    F_aensure.m3_cells L m -> aregion_cells L st m c -> afreearray L st X m c ->
    Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed r ->
    u32arr asegs m CH (map (fun k0 => Z_to_bv 64 (acompact c k0)) ks) ->
    (CH + 4 * n <= afreearr L c \/ afreearr L c + K_FREEARR_MAX <= CH) ->
    (CH + 4 * n <= aregion_info L c \/ aregion_info L c + ARI_STRIDE <= CH) ->
    (CH + 4 * n <= bv_unsigned sp - RTA_STK \/ bv_unsigned sp <= CH) ->
    (CH + 4 * n <= al_t L + 2800 \/ al_t L + 3168 <= CH) ->
    (CH + 4 * n <= shad (afreearr L c) \/ shad (afreearr L c) + shlen K_FREEARR_MAX <= CH) ->
    u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
    azero m (shad (afreearr L c + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
    a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
    0 <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 -> 4 * (c_num_freed r + n) <= K_FREEARR_MAX ->
    4 * c_num_freed r <= mfa ->
    0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP ->
    al_space_beg L mod K_ALIGN = 0 ->
    sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
    (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
    (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
    (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 ->
    rng RNG (aregion_info L c) ARI_STRIDE -> rng RNG (afreearr L c) mfa -> rng RNG CH (4 * n) ->
    AIMG_HI <= al_ctx L -> iclr (al_t L) 4096 ->
    (forall st2 RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        rta_ret L RNG sp st X c ks lo sj m st2 RNG' m' ->
        implS asegs RNG' (aembed ATOP (k st2 true)) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (ensure_free_array st c (c_num_freed r + n) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_RTA) fc None m (seg_rom asegs)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W6: SizeClassAllocator64LocalCache::Deallocate(allocator, class_id, p), with DrainHalfMax                       *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_LCDEALLOC : Z :=
  AddrAU.f__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv.
(** Deallocate's frame (48), DrainHalfMax's (64, the MemoryMapper on it), then ReturnToAllocator's *)
Definition LCD_STK : Z := 48 + 64 + RTA_STK.

(** what Deallocate leaves at the model's state [st'] (the one cache_dealloc hands its continuation): the class's count
    and cached list with the chunk [ki] stored at the end; on the full path the cached list's upper half went to the
    free array first (DrainHalfMax -> W7); the allocator stats word less the class size *)
Definition lcd_ret (L : alayout) (st : astate) (X : aconc) (c ki : Z) (m : amem) (st' : astate) (X' : aconc)
    (m' : amem) : Prop :=
  let xc := xc_cache (x_cls X c) in
  let cnt := c_count (get_cls st c) in let mc := max_count st c in
     ((cnt < mc /\ X' = x_cache_set X c (xc ++ [ki]))
      \/ (cnt = mc /\ X' = x_cache_set (x_free_app X c (skipn (Z.to_nat (cnt - mc / 2)) xc)) c
                                      (firstn (Z.to_nat (cnt - mc / 2)) xc ++ [ki])))
  /\ acache_cells L st' X' m' c /\ aregion_cells L st' m' c /\ afreearray L st' X' m' c.

(** what Deallocate (and so W5's primary path, which ends in it) needs of the memory and the layout: the class's cache
    record and lists, its region info and free array, EnsureFreeArraySpace's cells (m3_cells, the stats words, the free
    array's zero shadow) and the layout facts F_aensure.ensure_spec takes; the cache initialized *)
Definition lcd_pre (RNG : footprint) (L : alayout) (st : astate) (X : aconc) (c : Z) (sj : list word) (m : amem)
    : Prop :=
  let r := get_cls st c in let mfa := c_mapped_free_array r in
     a_cinit st = true /\ 1 <= c < K_NUM_CLASSES
  /\ acache_cells L st X m c /\ Z.of_nat (length (xc_cache (x_cls X c))) = c_count r
  /\ 0 < max_count st c /\ c_count r <= max_count st c
  /\ (exists stj, rw_cells asegs m (acache_addr L 0 + 2576) [C8 stj])
  /\ F_aensure.m3_cells L m /\ aregion_cells L st m c /\ afreearray L st X m c
  /\ Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed r
  /\ u64arr asegs m (al_t L + 2800) sj /\ length sj = 46%nat
  /\ azero m (shad (afreearr L c + mfa)) (shlen (K_FREEARR_MAX - mfa))
  /\ a_space_beg st = al_space_beg L
  /\ 0 <= mfa <= K_FREEARR_MAX /\ 4 * c_num_freed r <= mfa
  /\ mfa mod K_FREEARR_MAP = 0 /\ 4 * (c_num_freed r + max_count st c / 2) <= K_FREEARR_MAX
  /\ 0x10007fff8000 <= al_space_beg L /\ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP
  /\ al_space_beg L mod K_ALIGN = 0
  /\ sclr (al_ctx L) 65536 /\ al_ctx L + 4096 <= ATOP /\ sclr (al_t L) 4096 /\ al_t L + 4096 <= ATOP
  /\ (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L)
  /\ (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L)
  /\ (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L)
  /\ rng_aimg RNG /\ rng RNG (al_ctx L) 4096 /\ rng RNG (al_t L) 4096
  /\ rng RNG (aregion_info L c) ARI_STRIDE /\ rng RNG (afreearr L c) mfa
  /\ AIMG_HI <= al_ctx L /\ iclr (al_t L) 4096
  (* r5: the thread block page-aligned (Deallocate's amoadd.d on the stat word needs 8; alayout_ok's aobj gives it) *)
  /\ al_t L mod 4096 = 0.

(** the ranges Deallocate may change *)
Definition lcd_W (L : alayout) (c : Z) (sp : word) (STK : Z) : list (Z * Z) :=
  [(bv_unsigned sp - STK, bv_unsigned sp); (acache_addr L c, acache_addr L c + 80);
   (acache_addr L 0 + 2576, acache_addr L 0 + 2584); (aregion_info L c, aregion_info L c + ARI_STRIDE);
   (afreearr L c, afreearr L c + K_FREEARR_MAX);
   (shad (afreearr L c), shad (afreearr L c) + shlen K_FREEARR_MAX); (al_t L + 2800, al_t L + 3168)].

(** r6 (o), (o'), (v): what W6's continuation adds at the class c it deallocated into: the grown free array's
    ranges and their shadow, with the footprint byte-wise, only when the array grew (F_aensure.ensure_ret's second
    case; with no growth a zero-length rng at the shadow would ask the footprint for an access nothing gives); the
    free array's zero shadow tail; the thread's 46 stats words (lcd_W covers both, so neither survives by munch).
    F_adorecB.lcd_retB (mmap-port), word for word *)
Definition lcd_retB (L : alayout) (RNG' : footprint) (st st' : astate) (c : Z) (m' : amem) : Prop :=
  let mfa := c_mapped_free_array (get_cls st c) in let mfa' := c_mapped_free_array (get_cls st' c) in
     (mfa' = mfa
      \/ (rng RNG' (afreearr L c + mfa) (mfa' - mfa) /\ rng RNG' (shad (afreearr L c + mfa)) (shlen (mfa' - mfa))
          /\ fp_bw RNG'))
  /\ azero m' (shad (afreearr L c + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ (exists sj', u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat).

(** W6: entered with this = the thread's cache (acache_addr L 0 = al_t L + 208), the allocator, class c and the chunk
    p = its slot ki's address; the cache initialized (a_cinit: every max_count set by the first allocation of the
    thread, which a recycled chunk's own allocation was); on the full path W7's premises at the cache's upper half.
    The model piece is cache_dealloc st c k *)
Definition lcd_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate) (X : aconc) (c ki lo : Z) (sj : list word),
    (* r5: the slot below the free array (the compact pointer (p - region) >> 4 is computed in 64 bits; ki < ndist
       bounds ki only by allocated_user) *)
    (ki + 1) * size_of_class c <= K_FREEARR_OFF ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LCD_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 (acache_addr L 0) -> a1 = Z_to_bv 64 AINSTANCE -> a2 = Z_to_bv 64 c ->
    a3 = Z_to_bv 64 (aslot_addr L c ki) -> 0 <= ki < ndist st c ->
    lcd_pre RNG L st X c sj m -> rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st c -> lcd_ret L st X c ki m st' X' m' ->
        lcd_retB L RNG' st st' c m' ->
        munch (lcd_W L c sp LCD_STK) m m' ->
        wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) -> F_aensure.m3_cells L m' ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (cache_dealloc st c k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_LCDEALLOC) fc None m (seg_rom asegs)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W5 (primary chunks): QuarantineCallback::Recycle(m), m a primary chunk in quarantine                           *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_QCRECYCLE : Z := AddrAU.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE.
(** its frame (48), PoisonShadow's / GetCurrentThreadStats', then the tail-called Deallocate's *)
Definition QCR_STK : Z := 48 + LCD_STK.

(** the busy list without the recycled entry *)
Definition x_busy_set (X : aconc) (l : list xbusy) : aconc := mkAConc (x_cls X) l.

(** r4 (mmap-port's (Q) point (ii)): the busy list after a recycle is the one before less the recycled keys [R] *)
Definition xrec (X : aconc) (R : list (Z * Z)) (X' : aconc) : Prop :=
  forall b, In b (x_busy X') <-> In b (x_busy X) /\ ~ In (xb_class b, xb_slot b) R.

(** W5p: entered from DoRecycle with this = the callback object [CBO] (its first word the thread's cache) and m = the
    chunk header of the busy entry [b] (class c, slot k, quarantined, ARep.aslot_busy), its slot's shadow as the
    representation says (slot_shadow_bytes at BQuar); and lcd_pre for the tail-called Deallocate. Recycle clears the
    block-begin magic (when the left redzone holds one) and the chunk state (QUARANTINE -> INVALID), poisons the user
    granules 0xfa (the slot's shadow becomes a free slot's), counts the free in the thread's stats and deallocates the
    slot into the cache (W6). The model piece is recycle_chunk st (CPrim c n) k = cache_dealloc st c k; the
    continuation sees the slot free: out of the busy list, junk, all-0xfa shadow *)
Definition qcrp_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate) (X : aconc) (b : xbusy) (rest : list xbusy)
    (CBO lo : Z) (sj : list word),
    let c := xb_class b in let kk := xb_slot b in let S := size_of_class c in
    (* r5: the callback object in the caller's frame and the footprint (Recycle's tail read `ld a0,0(s0)`); the slot
       inside its class's mapped user area, below the free array (GetBlockBegin); the size a nonzero u32
       (PoisonShadow's size RoundUpTo(n, 8) is positive) *)
    bv_unsigned sp <= CBO -> rng RNG CBO 8 ->
    (kk + 1) * S <= c_mapped_user (get_cls st c) -> c_mapped_user (get_cls st c) <= K_FREEARR_OFF ->
    0 < xb_n b < 2^32 ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - QCR_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (xb_hdr L b) ->
    rw_cells asegs m CBO [C8 (Z_to_bv 64 (acache_addr L 0))] ->
    xb_st b = BQuar -> Permutation.Permutation (x_busy X) (b :: rest) -> 0 <= kk < ndist st c ->
    aslot_busy L m b ->
    rw_cells asegs m (shad (aslot_addr L c kk)) [CB (Z.to_nat (shlen S)) (slot_shadow_bytes S (Some b))] ->
    ainstance L st m ->
    lcd_pre RNG L st X c sj m -> rng RNG lo (bv_unsigned sp - lo) ->
    rng RNG (aslot_addr L c kk) S -> rng RNG (shad (aslot_addr L c kk)) (shlen S) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st c ->
        lcd_ret L st (x_busy_set X rest) c kk m st' X' m' ->
        lcd_retB L RNG' st st' c m' ->
        junk_at m' (aslot_addr L c kk) S ->
        rw_cells asegs m' (shad (aslot_addr L c kk)) [CB (Z.to_nat (shlen S)) (slot_shadow_bytes S None)] ->
        munch ((aslot_addr L c kk, aslot_addr L c kk + S)
               :: (shad (aslot_addr L c kk), shad (aslot_addr L c kk) + shlen S) :: lcd_W L c sp QCR_STK) m m' ->
        wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) -> F_aensure.m3_cells L m' ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st (CPrim c (xb_n b)) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the heap while the recycler runs                                                                               *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** the heap representation with its quarantine hole off: while DoRecycle frees the batches of the recycler's tmp
    cache, those batches belong to no quarantine cache *)
Definition hq_off (H : aholes) : aholes := mkAHoles (fun _ _ _ _ => True) (ah_sec H) (ah_depot H) (ah_fake H).

(** r6: the representation with both its quarantine and its secondary holes off (DoRecycle's entry: the secondary
    array is stated separately, at [qplus]) *)
Definition hqs_off (H : aholes) : aholes :=
  mkAHoles (fun _ _ _ _ => True) (fun _ _ _ _ => True) (ah_depot H) (ah_fake H).

(** r6: the state with the recycler's batches [bs] counted in the global cache again: its chunks are the array's
    while DoRecycle has not yet freed them *)
Definition qplus (st : astate) (bs : list abatch) : astate :=
  set_qglob (a_qglob st ++ bs) (a_qglob_bytes st + batches_bytes bs) st.

(** the batches of a recycler cache are the representation's: every chunk entry a quarantined busy entry (or a
    secondary chunk), every batch slot a busy BBatch entry of the batch class, the slots distinct *)
Definition rbatches_ok (X : aconc) (bs : list abatch) (qs : list qbatchc) : Prop :=
     Forall (qentry_ok X) (qentries bs qs)
  /\ List.NoDup (map qb_slot qs) /\ Forall (fun q => 0 <= qb_slot q) qs
  /\ Forall (fun q => exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS
                                /\ xb_slot b = qb_slot q) qs.

(** ARepQ.aquar_glob_const with the recycle mutex HELD (Drain's TryLock until Recycle's Unlock) *)
Definition aquar_glob_constR (m : amem) : Prop :=
     rw_cells asegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]
  /\ rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].

(** ARepQ.qnum with the global bound relaxed: Drain's transfer may take the global cache past Q_MAX, which is when the
    recycler runs; r4: by at most the local cache's bound, one chunk (<= Q_MAX) and one fresh batch *)
Definition qnumR (st : astate) : Prop :=
     a_qloc_bytes st = batches_bytes (a_qloc st) /\ a_qglob_bytes st = batches_bytes (a_qglob st)
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st)
  /\ a_qloc_bytes st <= Q_CACHE /\ a_qglob_bytes st <= 2 * Q_MAX + Q_CACHE + Q_BATCH_BYTES.

(** ARepQ.AQUAR_at with the recycle mutex held and qnumR *)
Definition AQUARr_at (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem) : Prop :=
     aquar_glob_constR m
  /\ aqcache L m (aq_tcache L) (a_qloc st) (q_loc Q) (a_qloc_bytes st)
  /\ aqcache L m AQ_GCACHE (a_qglob st) (q_glob Q) (a_qglob_bytes st)
  /\ aintal (q_ia Q) m
  /\ qcoupled L st X Q
  /\ qnumR st.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** r5: the ranges the recycle path may change (mmap-port's FINAL list (e); W6's lcd_W is the pattern)             *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** a secondary chunk's mapping and its shadow (W8 zeroes the shadow and unmaps the mapping) *)
Definition sec_W (ch : achunk) : list (Z * Z) :=
  match ch with CSec mb ms _ => [(mb, mb + ms); (shad mb, shad mb + shlen ms)] | CPrim _ _ => [] end.

(** the secondary chunks' header words: LargeMmapAllocator::Deallocate's swap-remove writes the moved chunk's index
    word (chunks_[idx]->chunk_idx = idx), and the moved chunk may be any chunk of the array *)
Definition sec_hdr_W (cs : list achunk) : list (Z * Z) :=
  flat_map (fun ch => match ch with CSec mb _ _ => [(mb, mb + 32)] | CPrim _ _ => [] end) cs.

(** the primary slots of (class, slot) keys, and their shadows *)
Definition slots_W (L : alayout) (ks : list (Z * Z)) : list (Z * Z) :=
  flat_map (fun ck => [(aslot_addr L (fst ck) (snd ck), aslot_addr L (fst ck) (snd ck) + size_of_class (fst ck));
                       (shad (aslot_addr L (fst ck) (snd ck)),
                        shad (aslot_addr L (fst ck) (snd ck)) + shlen (size_of_class (fst ck)))]) ks.

(** every class's free array and its shadow (ReturnToAllocator's entries, EnsureFreeArraySpace's new mapping) *)
Definition farr_W (L : alayout) : list (Z * Z) :=
  flat_map (fun c => [(afreearr L c, afreearr L c + K_FREEARR_MAX);
                      (shad (afreearr L c), shad (afreearr L c) + shlen K_FREEARR_MAX)])
           (map Z.of_nat (List.seq 1 (Z.to_nat (K_NUM_CLASSES - 1)))).

(** what recycling the batches [bs] / [qs] may change (W4; W2 adds the quarantine's own cells): the frame, the thread's
    class caches and stats, the allocator, the region infos, every free array, the secondary pointer array, the
    recycled chunks (primary slots with their shadows, secondary mappings with theirs), the batch slots, and every
    secondary chunk's header (the state's and the batches') *)
Definition recy_W (L : alayout) (st : astate) (bs : list abatch) (qs : list qbatchc) (sp : word) (STK : Z)
    : list (Z * Z) :=
  [(bv_unsigned sp - STK, bv_unsigned sp); (al_t L + 208, al_t L + 3168); (AINSTANCE, AINSTANCE + 728);
   (al_space_beg L + K_SPACE_SIZE, al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA);
   (al_ptr_array L, al_ptr_array L + 8 * a_nres st)]
  ++ farr_W L ++ slots_W L (qprim_ids (qentries bs qs))
  ++ map (fun q => (abatch_addr L (qb_slot q), abatch_addr L (qb_slot q) + Q_BATCH_BYTES)) qs
  ++ flat_map sec_W (flat_map b_chunks bs) ++ sec_hdr_W (achunks st ++ flat_map b_chunks bs).

(** what the large free may change (W8 with the stats at [S]; W5s with S = AINSTANCE + 688): the frame, the allocator
    (the secondary allocator's fields, its mutex, the combined stats), the stats at [S], the pointer array, the thread's
    stats, the chunk's mapping and shadow, and every header of the array *)
Definition lda_W (L : alayout) (st : astate) (order : list achunk) (mb ms S : Z) (sp : word) (STK : Z)
    : list (Z * Z) :=
  [(bv_unsigned sp - STK, bv_unsigned sp); (AINSTANCE, AINSTANCE + 728); (S + 16, S + 32);
   (al_ptr_array L, al_ptr_array L + 8 * a_nres st); (al_t L + 2800, al_t L + 3168);
   (mb, mb + ms); (shad mb, shad mb + shlen ms)] ++ sec_hdr_W order.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W4: Quarantine::DoRecycle(c, cb)                                                                               *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_DORECYCLE : Z :=
  AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_.
(** its frame (112, the callback object at sp + 8), then the deepest callee: W5 (primary or secondary) or a batch's
    Deallocate *)
Definition DORC_STK : Z := 112 + 4096.

(** r6 (r): AHeapP's hd_frame without wmono: a depot hole made of cells keeps them across any munch that misses the
    depot's static arrays, its node pool and its store (W8 unmaps, so W4 / W2's continuations carry no wmono).
    ADorecS.adepot_mframe (mmap-port) with S17's literals (AHeapP.hd_frame's) *)
Definition adepot_mframe (H : aholes) : Prop :=
  forall L m m' W,
    ah_depot H L m -> munch W m m' ->
    Forall (fun iv => forall a, fst iv <= a < snd iv ->
                         ~ (AddrAU.d__ZN11__sanitizerL10stackStoreE <= a < AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
                         /\ ~ (al_store L <= a < al_store L + 8388608)) W ->
    ah_depot H L m'.

(** W4: entered from Recycle with c = its tmp cache [T] holding the batches [bs] (aqcache) and cb = {the thread's
    cache, stack} in a2 / a3; the heap representation without its quarantine hole; the batches the representation's.
    DoRecycle pops each batch, recycles its chunks in array order (= rev (b_chunks b), W5) and deallocates the batch
    itself into the batch class (W6). The model piece is do_recycle st bs k; the continuation sees the representation
    at the model's state, T empty *)
Definition dorec_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (bs : list abatch) (qs : list qbatchc) (T bytes lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - DORC_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a1 = Z_to_bv 64 T -> a2 = Z_to_bv 64 (acache_addr L 0) ->
    (* r6: the secondary hole is ASec's; at entry the array still lists bs's secondary chunks *)
    (forall L0 st0 X0 m0, ah_sec H L0 st0 X0 m0 <-> ASEC_of L0 st0 X0 m0) ->
    AREP (hqs_off H) L st X m -> ASEC_of L (qplus st bs) X m ->
    aqcache L m T bs qs bytes -> bytes = batches_bytes bs -> rbatches_ok X bs qs ->
    List.NoDup (qprim_ids (qentries bs qs)) ->
    Forall (fun q => T + 32 <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= T) qs ->
    (T + 32 <= bv_unsigned sp - DORC_STK \/ bv_unsigned sp <= T) -> ATOP <= T ->
    rng RNG lo (bv_unsigned sp - lo) ->
    arng L RNG (qplus st bs) -> a_cinit st = true -> ahole_laws H -> adepot_mframe H ->
    rng RNG T 32 ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' -> st' = AsanCtrlSt.do_recycle_st st bs ->
        xrec X (qprim_ids (qentries bs qs) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) qs) X' ->
        AREP (hq_off H) L st' X' m' ->
        arng L RNG' st' ->
        rw_cells asegs m' T [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
        munch ((T, T + 32) :: recy_W L st bs qs sp DORC_STK) m m' ->
        mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (do_recycle st bs k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_DORECYCLE) fc None m (seg_rom asegs)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W2: Quarantine::Recycle(min_size, cb)                                                                          *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_RECYCLE : Z :=
  AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_.
(** its frame (with the tmp cache on it), MergeBatches', then DoRecycle's *)
Definition REC_STK : Z := 128 + DORC_STK.

(** W2: entered from Drain (F_afreeC_iface.put_torec_post's state) with this = the quarantine (AQUAR_Q), min_size =
    Q_MIN, cb = {the thread's cache, stack}; the heap representation with its quarantine at the recycle mutex held.
    Recycle takes the cache mutex, merges (W3) when the overhead rule says so, moves batches into its tmp cache until
    the global size is at most Q_MIN, releases both mutexes and recycles tmp (W4). The model piece is recycle st Q_MIN k;
    the continuation sees the whole representation again (AREP H, both mutexes free) at the model's state *)
Definition rec_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc) (Qc : qconc)
    (lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - REC_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 Q_MIN -> a2 = Z_to_bv 64 (acache_addr L 0) ->
    AREP (hq_off H) L st X m -> AQUARr_at L st X Qc m ->
    (* the instance's quarantine hole is AQUAR, so the continuation's AREP H is the full heap *)
    (forall L0 st0 X0 m0, ah_quar H L0 st0 X0 m0 <-> AQUAR L0 st0 X0 m0) ->
    (* r6: and its secondary hole is ASec's, which W4's entry needs at qplus *)
    (forall L0 st0 X0 m0, ah_sec H L0 st0 X0 m0 <-> ASEC_of L0 st0 X0 m0) ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (* r6: W4's premises at DoRecycle's call: (l) the footprint (at entry the batches are still in a_qglob), (n) the
       thread's cache initialized, (q) the holes' laws, (r) the depot hole's frame without wmono *)
    arng L RNG st -> a_cinit st = true -> ahole_laws H -> adepot_mframe H ->
    rng RNG AQUAR_Q 0xc0 ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' -> st' = AsanCtrlSt.recycle_st st Q_MIN ->
        (* r4: only quarantined chunks and batch slots left the busy list, so every live entry stayed *)
        (exists R, xrec X R X' /\ Forall (fun ck => exists b, In b (x_busy X) /\ (xb_class b, xb_slot b) = ck
                                              /\ (xb_st b = BQuar \/ xb_st b = BBatch)) R) ->
        AREP H L st' X' m' ->
        arng L RNG' st' ->
        munch ((AQUAR_Q, AQUAR_Q + 0xc0) :: recy_W L st (a_qglob st) (q_glob Qc) sp REC_STK) m m' ->
        mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle st Q_MIN k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_RECYCLE) fc None m (seg_rom asegs)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W1: Quarantine::Drain(c, cb), the recycle branch                                                               *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_DRAIN : Z :=
  AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_.

(** drain's model, written out (Spec/AsanCtrl.drain after (M2)): the local cache moves to the global one, and the
    recycler runs when the global size passes Q_MAX *)
Definition drain_r {R} (st : astate) (k : astate -> AM R) : AM R :=
  let st1 := set_qglob (a_qglob st ++ a_qloc st) (a_qglob_bytes st + a_qloc_bytes st) (set_qloc [] 0 st) in
  if Q_MAX <? a_qglob_bytes st1 then recycle st1 Q_MIN k else k st1.

(** r4: W1 (Drain's recycle branch as one contract) is dropped: Drain runs with the local cache past Q_CACHE,
    which ARepQ.qnum excludes; F_afreeC_iface.put_torec_stmt walks Put and Drain's transfer to Recycle's call, and
    W2 takes it from there *)

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W8: LargeMmapAllocator::Deallocate(stat, p), the secondary chunk at map_beg = p - 4096                         *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition A_LDEALLOC : Z :=
  AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv.
(** its frame (32), then PoisonShadow's / FlushUnneededASanShadowMemory's / GetCurrentThreadStats', and the tail-called
    UnmapOrDie's *)
Definition LDA_STK : Z := 2048.

(** a secondary chunk as QuarantineCallback::Recycle hands it on: its header (map_beg, map_size, needed size, array
    index) intact, the rest junk (the block-begin magic and the chunk state already cleared), its whole shadow
    writable *)
Definition asec_chunk_rc (m : amem) (ch : achunk) (idx : Z) : Prop :=
  match ch with
  | CSec mb ms n =>
       rw_cells asegs m mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 idx)]
    /\ junk_at m (mb + 32) (ms - 32)
    /\ wr_at asegs m (shad mb) (shlen ms)
  | CPrim _ _ => False
  end.

(** ASec.asec_arr with entry [i] in that state *)
Definition asec_arr_rc (L : alayout) (st : astate) (cs : list achunk) (order : list achunk) (i : nat) (m : amem)
    : Prop :=
     Permutation.Permutation order cs
  /\ u64arr asegs m (al_ptr_array L) (map (fun ch => Z_to_bv 64 (sec_mb ch)) order)
  /\ junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st))
  /\ (forall j ch, nth_error order j = Some ch ->
        if Nat.eqb j i then asec_chunk_rc m ch (Z.of_nat j)
        else exists lv : bool, (lv = true <-> sec_live st ch) /\ asec_chunk m ch (Z.of_nat j) lv).

(** W8: entered from QuarantineCallback::Recycle with this = the secondary allocator (AINSTANCE + 64), stat = [S] (the
    combined allocator's stats, two counters at S + 16 / S + 24) and p = map_beg + 4096 of the chunk at index [i] of
    the ASec array; ASec's representation with that entry in the recycling state; the thread's stats; the instance's
    cells. Deallocate removes the entry (swap-remove, n_chunks - 1, chunks_sorted_ := 0, its own stats), takes and
    drops the mutex, then the unmap callback: PoisonShadow(map_beg, map_size, 0), the shadow pages' madvise
    (release_shadow), the thread's stats, then UnmapOrDie(map_beg, map_size). The model piece is
    large_dealloc st mb ms k (with (M1)); the continuation sees ASec without the chunk at the model's state and the
    thread's stats words (r6 (p)); r6 (j): it no longer says the chunk's pages read None *)
Definition lda_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate)
    (cs order : list achunk) (i : nat) (mb ms n S lo : Z) (sj : list word),
    let ch := CSec mb ms n in
    S = AINSTANCE + 688 ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LDA_STK ->
    mem_inv asegs m -> arelro m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 (AINSTANCE + 64) -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (mb + 4096) ->
    nth_error order i = Some ch ->
    asec_wf L st cs -> asec_arr_rc L st cs order i m -> asec_inst L m -> aprim0 L m -> ashz L cs m ->
    ainstance L st m ->
    (exists s16 s24, rw_cells asegs m (S + 16) [C8 s16; C8 s24]) ->
    (S + 32 <= mb \/ mb + ms <= S + 16) ->
    F_aensure.m3_cells L m -> u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG mb ms -> rng RNG (shad mb) (shlen ms) ->
    rng RNG (al_ptr_array L) (8 * a_nres st) -> rng RNG (S + 16) 16 -> rng RNG (al_t L) 4096 ->
    rng RNG (al_ctx L) 4096 -> RSEC cs RNG ->
    (forall st' (cs' : list achunk) RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' -> st' = set_nsec (a_nsec st - 1) st ->
        (* the array without the chunk: the last entry took its place (swap-remove) *)
        Permutation.Permutation cs (ch :: cs') ->
        asec_wf L st' cs' -> asec_arr L st' cs' m' -> asec_inst L m' -> aprim0 L m' -> ashz L cs' m' ->
        munch (lda_W L st order mb ms S sp LDA_STK) m m' ->
        ainstance L st' m' -> (exists sj', u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat) ->
        F_aensure.m3_cells L m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (large_dealloc st mb ms k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_LDEALLOC) fc None m (seg_rom asegs)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** W5s (secondary chunks): QuarantineCallback::Recycle(m), m a secondary chunk in quarantine                      *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** W5s: entered from DoRecycle with this = the callback object [CBO] and m = the quarantined secondary chunk's header
    (ub - 16, ub = map_beg + SEC_UOFF), the chunk at index [i] of ASec's array and not live. Recycle finds the block
    begin p = map_beg + 4096 (LargeMmapAllocator::GetBlockBegin: a nearest-chunk search over the array under the
    allocator's spin mutex, then the header checks); for a secondary chunk it neither clears the magic or the chunk
    state nor poisons the user granules (r5: the FromPrimary guard jumps past them on this binary, mmap-port       );
    it counts the free in the thread's stats and tail-calls Deallocate (W8) with the combined allocator's stats
    (AINSTANCE + 688). The model piece is recycle_chunk st (CSec mb ms n) k = large_dealloc st mb ms k; the
    continuation is W8's *)
Definition qcrs_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate)
    (cs order : list achunk) (i : nat) (mb ms n CBO lo : Z) (sj : list word),
    let ch := CSec mb ms n in
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - (48 + LDA_STK) ->
    mem_inv asegs m -> arelro m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (mb + SEC_UOFF - 16) ->
    (exists cw, rw_cells asegs m CBO [C8 cw]) ->
    nth_error order i = Some ch -> ~ sec_live st ch ->
    asec_wf L st cs -> Permutation.Permutation order cs ->
    u64arr asegs m (al_ptr_array L) (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) ->
    junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st)) ->
    (forall j c0, nth_error order j = Some c0 ->
       exists lv : bool, (lv = true <-> sec_live st c0) /\ asec_chunk m c0 (Z.of_nat j) lv) ->
    asec_inst L m -> aprim0 L m -> ashz L cs m -> ainstance L st m ->
    (exists s16 s24, rw_cells asegs m (AINSTANCE + 688 + 16) [C8 s16; C8 s24]) ->
    F_aensure.m3_cells L m -> u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG mb ms -> rng RNG (shad mb) (shlen ms) ->
    rng RNG (al_ptr_array L) (8 * a_nres st) -> rng RNG (AINSTANCE + 688 + 16) 16 -> rng RNG (al_t L) 4096 ->
    rng RNG (al_ctx L) 4096 -> RSEC cs RNG ->
    (forall st' (cs' : list achunk) RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' -> st' = set_nsec (a_nsec st - 1) st ->
        Permutation.Permutation cs (ch :: cs') ->
        asec_wf L st' cs' -> asec_arr L st' cs' m' -> asec_inst L m' -> aprim0 L m' -> ashz L cs' m' ->
        munch (lda_W L st order mb ms (AINSTANCE + 688) sp (48 + LDA_STK)) m m' ->
        ainstance L st' m' -> (exists sj', u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat) ->
        F_aensure.m3_cells L m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st ch k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

End ARecycleS.
