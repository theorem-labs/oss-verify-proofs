(*            (shared C5               , rules                ):                                 ,                 11-15 text                                  (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zd/ZdParamsStmtA.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*         (ASan arm 4 [def_params],           ; my        offer to             ): DRAFT r0 of deflateParams' whole-call
   statement on the set-17 dsl ASan image, FOR             's FIT. It is the ASan twin of U's ZdStmt2DU r13
   deflateParams_stmtU, in ZdStmtA's form (srep_defA, zd_preA / zd_retA at the call's own stack, stk_apartA, zd_fpA, evtF
   over the caller's RNG), with ZdStmt2A's conventions. What differs from U:
   - the stack PARAMS_STACK_A: deflateParams' frame plus deflate(strm, Z_BLOCK)'s deepest. 16384 is a PLACEHOLDER for
     the prover to fix from the image (the arm meets any value up to its 131072-byte window less its 224-byte frame);
   - U's urelro_cells0 / ATOP / image placement become DeflPremA.dcfg_okA (deflateReset_stmtA's, the same table);
   - the output buffer (sc_out's payload) carries ZdStmtA.slice_okA (deflate's stores into it are shadow-checked) and
     lies apart from the free stack on either side, as deflateGetDictionary_stmtA's dictionary;
   - the header buffers the flush may copy (name / comment / extra, in the library arena): every library-arena block's
     slice facts, as dslp_deflate_bad_stmtA's premise.
   The post is U's: the stream's new representation, the cursors (next_out advanced by the output, avail_out reduced),
   the output bytes then the rest of the buffer, the output's length and bytes, HDRP kept; nothing written outside the
   stream, its blocks, the output buffer and the free stack.
   r1 (            's        FIT: YES): the output buffer's amem_rng, as deflateGetDictionary_stmtA's dictionary.
   r2 (          item 2, gap A;             's        /        lists): the heap, so that the flush's inner
   deflate(strm, Z_BLOCK) can be run by deflate_run6agF (ZdDeflW4A.deflate_hkA1's premises, which compress2 gives):
   - the statement takes the allocator interface AI; the call is over the heap AHEAP AI AL RNG st LBk m with the fake
     region's footprint (afake_rng), its placement (amem_rng, 8-aligned; ZcCMainA.HFAKE's form), sp below al_top,
     the stack to al_top and the image in RNG with their shadow (ArmStmtA.fpA's first four rows), the stack's shadow
     writable (ShadowWrA.stk_shw), the image tables' shadow (trees_tab_shz, ck_tabs_shz0);
   - the z_stream and the stream's blocks in live blocks of LBk and apart from the fake region (F4 in its strongest
     form: a heap block is apart from it, FrameShA.frame_hb_a; it implies DeflBlkApiF6a.fake_okA's first two
     disjuncts), the output in a live block or empty (F3) and apart from the fake region and its shadow;
   - the header record (            's ZdGzxA.gzx_apartA_of): the library arena's blocks LA live in LBk and apart from
     the fake region, and a non-null gzhead names a table head (ztinv's DEF_GZHEAD_NUL);
   - the D2 guard `dslp_params_d2 ds level strategy = false`, as on U / P (deflateParams' no-flush branch needs it for
     RDI_PSW's premise; arm 4 holds it);
   - PARAMS_STACK_A := deflateParams' 96-byte frame + ZcDeflStmtA.DEFL_STACK_A (32768): deflate is its deepest callee;
   - the post: the inner deflate writes the fake region and its shadow (deflate_hkA1's agree_out), so they join the
     write set; the heap is kept (AHEAP at the same st / LBk) and so is every live block's byte and every fake frame's
     shadow off the stream and the output (FrameA.fk_keep_out, deflate_hkA1's).
   r3 (                   ): after AHEAP, every live block of LBk is a client window (ABase.ablk), the row
   deflate_hkA1 r2 / deflate_hkGA r0 take for lz_live (AHEAP gives it for heap blocks, not for fake frames).
   STATEMENT ONLY. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateGz DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* patch C1 (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.
#[local] Abbreviation FAKESZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.

Definition A_DEFLATEPARAMS : Z := AddrAU.f_deflateParams.
(** r2: the stack deflateParams uses below its sp: its 112-byte frame (the both image; the ASan image: 96) and deflate(strm, Z_BLOCK)'s
    ZcDeflStmtA.DEFL_STACK_A (32768); slide_hash and __asan_memset need less *)
Definition PARAMS_STACK_A : Z := 112 + 32768.

(** r2: the fake region and its shadow as intervals (FrameA.fake_out's two rows) *)
Definition fake_ivlsA (AL : alayout) : list (Z * Z) :=
  [(al_fake AL, al_fake AL + FAKESZ); (shadow_of (al_fake AL), shadow_of (al_fake AL) + FAKESZ / 8)].

(** r2: a range apart from the fake region *)
Definition fake_apartA (AL : alayout) (A n : Z) : Prop := A + n <= al_fake AL \/ al_fake AL + FAKESZ <= A.

(** r2: the stream's memory as (start, length) rows: ZcDeflStmtA.strm_rngsA, word for word *)
Definition strm_rngsA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, 112) :: flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end)
                         (LibRepA.def_blksA ds).

Section ZdParamsStmtA.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
#[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

(** deflateParams(strm = pv, level, strategy), OP_DEF_PARAMS: sc_out (outp, out_cap) is the stream's output buffer;
    THE MODEL deflateParams_pm (the header the state points to) ds (mkZCall [] out_cap z) level strategy *)
Definition deflateParams_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (t : DslZlib.zt) (m : mem)
         (AL : alayout) (st : AsanCtrl.astate) (LBk : list ablock)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv level strategy outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
    ZdRepA.srep_defA m L HA pv z ds -> ZtRepA.trepA m t LA HA ->
    ZdStmtA.zd_preA m lo sp ra fc PARAMS_STACK_A -> ZdStmtA.stk_apartA L pv ds lo sp ->
    ZdStmtA.zd_fpA RNG m L pv ds sp PARAMS_STACK_A -> DeflPremA.dcfg_okA m ->
    (* the cursors as dsl.c set them, and the output buffer *)
    ZdDeflRepA.zs_cursorsA m pv 0 0 outp out_cap ->
    rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp ->
    AddrAU.img_hi <= outp -> (outp + out_cap <= lo \/ bv_unsigned sp <= outp) ->
    (* r1 (            's        fit): the output buffer's placement, for the shadow arithmetic of the flush's copy *)
    amem_rng outp (Z.max 1 out_cap) ->
    (forall a, outp - 1 <= a < outp + out_cap ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    ZdStmtA.slice_okA RNG m outp (Z.max 1 out_cap) ->
    -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
    (* U r7: no flush, or the guard said no to the flush's deflate(Z_BLOCK) (arm 4 holds it) *)
    (ZArmsD.dslp_params_flush ds level strategy = false
     \/ ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false) ->
    (* r2 (                    item 5;        's U / P rider, YES'd       ): the D2 guard said no (arm 4 holds it) *)
    ZArmsD.dslp_params_d2 ds level strategy = false ->
    (* patch C1 (       , set 18): driver check C1 said no (arm 4's refusal branch) *)
    ZArmsD.dslp_params_c1 ds level strategy = false ->
    (* U r13: the tables' representation misses every region the call writes *)
    (forall m' : mem, munch (ZdStmtA.strm_ivlsA L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
       wmono psegs m m' -> ZtRepA.trepA m' t LA HA) ->
    (* U r12: the header the state points to *)
    DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l ->
                     Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535
                     <= ZIface.zlength l)) ->
    (* the header's buffers, as the flush reads them *)
    (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
    (* r2: the heap and the fake region (deflate_hkA1's; the fake region's placement in ZcCMainA.HFAKE's form) *)
    AHEAPa AL RNG st LBk m ->
    (* r3 (                   ; lz_live's lb_ablk row, as deflate_hkA1 r2 / deflate_hkGA r0): every live block is a
       client window (AHEAP gives it for heap blocks, not for fake frames) *)
    (forall b, In b LBk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab_addr b) (ab_addr b + ab_size b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng AL RNG ->
    amem_rng (al_fake AL) FAKESZ -> al_fake AL mod 8 = 0 ->
    (* r2: the stack to the run's top and the image, with their shadow, in RNG (ArmStmtA.fpA's first four rows); the
       stack's floor a page above ATOP and tp, as deflate_hkA1 asks *)
    bv_unsigned sp <= al_top AL -> ATOP + 4096 <= lo -> tp = Z_to_bv 64 RTlsA.RATP_A ->
    rng RNG lo (al_top AL - lo) -> rng RNG (shadow_of lo) (shadow_of (al_top AL) - shadow_of lo) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
    (* r2: the stack's shadow writable; the image tables' shadow *)
    ShadowWrA.stk_shw psegs m (bv_unsigned sp) PARAMS_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
    (* r2: the z_stream and the stream's blocks: live, apart from the fake region *)
    (exists b, In b LBk /\ ab_addr b <= pv /\ pv + 112 <= ab_addr b + ab_size b) ->
    (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk ->
       In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
    fake_apartA AL pv 112 ->
    (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> fake_apartA AL (snd (fst blk)) (snd blk)) ->
    (* r2: the output: in a live block (or empty), apart from the fake region and its shadow *)
    (out_cap = 0 \/ exists b, In b LBk /\ ab_addr b <= outp /\ outp + out_cap <= ab_addr b + ab_size b) ->
    (forall a, outp - 1 <= a < outp + out_cap ->
               ~ MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out AL) a) ->
    (* r2: the header record (ZdGzxA.gzx_apartA_of): the library arena live and apart from the fake region; a non-null
       gzhead names a table head *)
    (forall blk, In blk LA -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
    (forall blk, In blk LA -> fake_apartA AL (snd (fst blk)) (snd blk)) ->
    (ds_gzhead ds <> 0 -> In (ds_gzhead ds) (map fst (DslZlib.zt_heads t))) ->
    evtF psegs RNG
      (fun ms' => let '(ds', zr) := DeflateGz.deflateParams_pm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
                                      {| zc_input := []; zc_avail_out := out_cap; zc_strm := z |} level strategy in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + out_cap)] ++ fake_ivlsA AL) PARAMS_STACK_A m (zr_rc zr)
           (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds'
                      /\ ZdDeflRepA.zs_cursorsA m' pv 0 0 (outp + Z.of_nat (length (zr_output zr)))
                                                (out_cap - Z.of_nat (length (zr_output zr)))
                      /\ (exists junk', rw_cells psegs m' outp
                                          [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                           CB (Z.to_nat (out_cap - Z.of_nat (length (zr_output zr)))) junk'])
                      /\ Z.of_nat (length (zr_output zr)) <= out_cap /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                      /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds'
                      (* r2: the heap kept; off the stream and the output, the live blocks' bytes and the fake
                         frames' shadow kept (deflate_hkA1's fk_keep_out) *)
                      /\ AHEAPa AL RNG st LBk m'
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out
                           (strm_rngsA L pv ds ++ [(outp, out_cap)]) LBk m m') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEPARAMS) fc None m (seg_rom psegs)).

End ZdParamsStmtA.
