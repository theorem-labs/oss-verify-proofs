(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ADorecS.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* mmap-port (           W4's bridge pieces go on the FREE LIST; their statements filed by file so a seat can take one
   cold): the statements W4's walk (Quarantine::DoRecycle, F_adorec.v) is proved against, and W4's local statement.
   - DREC: the heap while DoRecycle runs. AREP without its quarantine and secondary holes; ASec over the state's
     secondary chunks plus [ex], the secondary chunks of the batch entries not yet recycled (at W4's entry,
     sec_chunks_of (qplus st bs) = sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs)); the footprint (arng, and
     RSEC for [ex]); the thread's cache initialized.
   - Piece (b), the primary bridges: prim_stepA (QuarantineCallback::Recycle on a primary chunk entry, from
     ARecycleS.qcrp_stmtA) and batch_stepA (LocalCache::Deallocate on a batch slot, from ARecycleS.lcd_stmtA). Each
     takes DREC and gives DREC at the model's next state, the busy list less the recycled key.
   - Piece (c), the secondary bridge: sec_stepA (QuarantineCallback::Recycle on a secondary chunk entry, from
     ARecycleS.qcrs_stmtA). DREC with the chunk at the head of [ex] in, DREC without it out; no wmono (W8 unmaps).
   - Piece (d): arep_secstepA, AREP across W8's footprint without wmono (used inside (c)).
   - adepot_mframe: the depot hole's frame law without wmono (r6 item (r)).
   - dorec_stmtA2: r6d's dorec_stmtA with r6 items (l) arng at qplus, (m) no wmono in the continuation, (n) a_cinit,
     (q) ahole_laws H, (r) adepot_mframe H, (s) bytes = batches_bytes bs, (t) the entries' primary keys distinct.
   r1: List.filter (not stdpp's filter) in DREC and sstep_W; (s) and (t) in dorec_stmtA2.
   r2: piece (e) drec_hiframeA (DREC across DoRecycle's own stack writes); (w) ATOP <= T in dorec_stmtA2.
   The bridges are stated against r6d plus (o) (lcd_stmtA's / qcrp_stmtA's continuation gives the grown free array's
   footprint) and (p) (qcrs_stmtA's continuation gives the thread's stats array).
   r3 (the r6 lay, arec6): adepot_mframe and dorec_stmtA2 now live in ARecycleS r6 (adepot_mframe, dorec_stmtA)
   and are cited from there. Statements only. NEW.
   r4 (       , the release path,                     ): sec_stepA's continuation gets AFpKeep.fp_keep over the
   chunk's shadow in place of fp_le (W8 releases it; ARecycleS r9's qcrs_stmtA). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
Import ListNotations.
Open Scope Z_scope.

Section ADorecS. Context {rc : runConstT}.

(** the heap while DoRecycle runs, with [ex] the batch entries' chunks not yet recycled *)
Definition DREC (H : aholes) (RNG : footprint) (L : alayout) (st : astate) (X : aconc) (ex : list achunk) (m : amem)
    : Prop :=
     AREP (hqs_off H) L st X m
  /\ ASECc (sec_chunks_of st ++ List.filter is_sec ex) L st X m
  /\ arng L RNG st /\ RSEC (List.filter is_sec ex) RNG
  /\ a_cinit st = true.

(** what W5p may change (qcrp_stmtA's munch): the slot, its shadow, and Deallocate's ranges *)
Definition pstep_W (L : alayout) (c kk : Z) (sp : word) : list (Z * Z) :=
  (aslot_addr L c kk, aslot_addr L c kk + size_of_class c)
  :: (shad (aslot_addr L c kk), shad (aslot_addr L c kk) + shlen (size_of_class c)) :: lcd_W L c sp QCR_STK.

(** what W5s may change (qcrs_stmtA's munch, with the array's order replaced by DREC's chunk list: sec_hdr_W is the
    same set of ranges) *)
Definition sstep_W (L : alayout) (st : astate) (ex : list achunk) (mb ms n : Z) (sp : word) : list (Z * Z) :=
  lda_W L st (sec_chunks_of st ++ List.filter is_sec (CSec mb ms n :: ex)) mb ms (AINSTANCE + 688) sp (48 + LDA_STK).

(** (b) QuarantineCallback::Recycle on the primary chunk entry (CPrim c n, kk) of a batch, at DREC *)
Definition prim_stepA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (ex : list achunk) (c n kk CBO lo : Z),
    bv_unsigned sp <= CBO -> rng RNG CBO 8 ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - QCR_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (qhdr L (CPrim c n) kk) ->
    rw_cells asegs m CBO [C8 (Z_to_bv 64 (acache_addr L 0))] ->
    DREC H RNG L st X ex m -> ahole_laws H -> qentry_ok X (CPrim c n, kk) ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st c -> xrec X [(c, kk)] X' ->
        DREC H RNG' L st' X' ex m' ->
        munch (pstep_W L c kk sp) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st (CPrim c n) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

(** (b) LocalCache::Deallocate on the batch slot q (a busy BBatch entry of the batch class), at DREC *)
Definition batch_stepA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (ex : list achunk) (q lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LCD_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 (acache_addr L 0) -> a1 = Z_to_bv 64 AINSTANCE -> a2 = Z_to_bv 64 K_BATCH_CLASS ->
    a3 = Z_to_bv 64 (abatch_addr L q) ->
    DREC H RNG L st X ex m -> ahole_laws H ->
    (exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS /\ xb_slot b = q) ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st K_BATCH_CLASS ->
        xrec X [(K_BATCH_CLASS, q)] X' -> DREC H RNG' L st' X' ex m' ->
        munch (lcd_W L K_BATCH_CLASS sp LCD_STK) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
        stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (cache_dealloc st K_BATCH_CLASS k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_LCDEALLOC) fc None m (seg_rom asegs)).

(** (c) QuarantineCallback::Recycle on the secondary chunk entry CSec mb ms n (the head of [ex]), at DREC; no wmono
    after (W8 may unmap the chunk) *)
Definition sec_stepA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (ex : list achunk) (mb ms n kk CBO lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - (48 + LDA_STK) ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (qhdr L (CSec mb ms n) kk) ->
    (exists cw, rw_cells asegs m CBO [C8 cw]) ->
    DREC H RNG L st X (CSec mb ms n :: ex) m -> ahole_laws H -> adepot_mframe H ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' -> st' = set_nsec (a_nsec st - 1) st ->
        DREC H RNG' L st' X ex m' ->
        munch (sstep_W L st ex mb ms n sp) m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st (CSec mb ms n) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

(** (d) AREP (both holes off) across W8's footprint, without wmono: only the instance cells and the thread's stats
    change, and the caller supplies them at the new memory *)
Definition arep_secstepA : Prop :=
  forall (H : aholes) (L : alayout) (st : astate) (X : aconc) (m m' : amem) (cs : list achunk) (mb ms n : Z)
    (sp : word) (STK : Z),
    AREP (hqs_off H) L st X m -> ahole_laws H -> adepot_mframe H ->
    asec_wf L st cs -> In (CSec mb ms n) cs -> ATOP <= bv_unsigned sp - STK ->
    munch (lda_W L st cs mb ms (AINSTANCE + 688) sp STK) m m' ->
    ainstance L (set_nsec (a_nsec st - 1) st) m' ->
    (exists sj, u64arr asegs m' (al_t L + 2800) sj /\ length sj = 46%nat) ->
    AREP (hqs_off H) L (set_nsec (a_nsec st - 1) st) X m'.

(** (e) DREC across writes above ATOP (DoRecycle's frame and the tmp cache, both on the stack): every part of DREC lies
    below ATOP; the depot hole through ahole_laws' hd_frame *)
Definition drec_hiframeA : Prop :=
  forall (H : aholes) (RNG : footprint) (L : alayout) (st : astate) (X : aconc) (ex : list achunk) (m m' : amem)
    (W : list (Z * Z)),
    DREC H RNG L st X ex m -> ahole_laws H -> munch W m m' -> wmono asegs m m' ->
    Forall (fun iv => ATOP <= fst iv) W -> DREC H RNG L st X ex m'.

End ADorecS.
