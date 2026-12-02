(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zd/ZdStmt2A.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both twin of                  , NOT built,
   NOT a delivery. Require lines and module paths come from                     (        , today's template); the
   stack budgets are judged against the both frames (rules                       ;                  ):
   - PRIME_STACK_A CHANGES: 128 + 16 (the both deflatePrime's frame is 128; ASan 112); _tr_flush_bits' 16 is the
     laid both TrApi6a.FB_FRAME6a;
   - RESETKEEP_STACK_A IS KEPT at 48 + 16 + 4096 = 4160: the both deflateResetKeep's frame is 32 (ASan 48) and its
     deepest callee's room is the laid both TrInitApi6a.IB_FRAME6a = 16 + 4096, so the both call needs 4144; 4160
     covers it, and the laid kit lemmas ask their callers for 4160 (ZdInitRsA1.drk_entryI); adler32's both frame
     176 and crc32's 144 fit inside;
   - RESET_STACK_A (the both deflateReset's frame is 48), SETHEADER_STACK_A, TUNE_STACK_A, PENDING_STACK_A (16
     each) and GETDICT_STACK_A (32 + 4096) are the same frames in both images.
   THE SEVEN STATEMENTS ARE THE TEMPLATE's, word for word. The both functions' trap edges (each function's one
   `unimp`), read on the both listing, hold by what the statements have: strm and the state 8-aligned and not NULL
   (srep_defA) in all seven; deflateResetKeep's `-wrap` without overflow (the rep's wrap range); deflateReset's
   head + 2 (hash_size - 1) and configuration_table + 16 level without wrap, level below 10 (the rep's ranges);
   deflatePrime's bit arithmetic (bi_valid in 0 .. 16, bits in 0 .. 16 past the Z_BUF_ERROR test) and its move
   loop's pointers; deflatePending's two 4-aligned targets (`pendc mod 4 = 0`, `bitsc mod 4 = 0`);
   deflateGetDictionary's window + strstart + lookahead - len (not NULL, without wrap) and its 4-aligned length
   cell (`lp mod 4 = 0`). NO PREMISE IS ADDED.
   The comment below is the ASan template's and describes the ASan image. *)
(*              (ASan deflate, whole-call statements r1 for          's fit,           ; r1: deflateResetKeep's and
   deflateReset's STK count init_block's 16, below _tr_init's tail call; asked by mmap-port       ,
   arm 8: Reset and SetHeader; and by               , arms 7 and 9: Pending, Reset, Prime and GetDictionary): the ASan
   twins of U's deflateResetKeep_stmtU, deflateReset_stmtU, deflateSetHeader_stmtU, deflatePrime_stmtU,
   deflateGetDictionary_stmtU (DU/Zd/ZdStmt2DU) and deflatePending_stmtU (DU/Zd/ZdStmtDU), in ZdStmtA's form:
   srep_defA, zd_preA / zd_retA at each call's own stack, stk_apartA, zd_fpA, evtF over the caller's RNG.
   What differs from U, beside ZdStmtA's preamble:
   - each call's stack (STK) is its frame plus its deepest callee's, read off the set-16 ASan image (partd/dis):
     deflateResetKeep 48 over _tr_init, which pops its 16 and TAIL-CALLS init_block (`j init_block`): init_block's 16
     over its __asan_memset's window (Callee6a.AM_STK = 4096; TrInitApi6a.IB_FRAME6a); deflateResetKeep's own
     __asan_memset, adler32's 160 and crc32's 144 fit inside; deflateReset 32 over deflateResetKeep (lm_init's
     __asan_memset at the same 32); deflateSetHeader
     and deflatePending 16 (no calls); deflatePrime 112 over _tr_flush_bits' 16; deflateGetDictionary 32 over
     __asan_memcpy's window;
   - deflateReset: U's urelro_cells0 / ATOP / image placement become          's DeflPremA.dcfg_okA (the RELRO page
     unwritten, so configuration_table reads the ROM, and its 160 bytes' shadow zero), the premise deflate()'s contract
     takes for the same table;
   - the caller's buffers (Pending's two u32, GetDictionary's dictionary and length) carry ZdStmtA.slice_okA (the
     shadow-checked stores and __asan_memcpy's checks), and lie apart from the free stack on either side (U had them
     above sp; on ASan a caller's locals may sit in a fake frame);
   - Pending's post also keeps the stream's representation (the call writes only the two u32).
   The model-side guards U carries are kept as they are: ResetKeep's patch-17x guard, GetDictionary's patch-13x guard,
   Prime's pending premise.
   r2 (                       , from the walks): the caller's buffers lie above the image: `AddrAU.img_hi <= pendc`,
   `img_hi <= bitsc` (deflatePending), `img_hi <= dp`, `img_hi <= lp` (deflateGetDictionary). Two reasons: the
   binary stores through pending / bits / dictLength only when the pointer is not NULL (`beqz a1` / `beqz a2`), so the
   posts' cells need the pointers positive; and the posts keep rt_cellsA, which a store into the runtime's cells
   (below img_hi, in LowMem) would break. U had both from `sp <= pendc`; on ASan neither side of the free stack bounds
   the buffers below, and slice_okA allows any LowMem address.
   r3 (       , W4c: the ASan RDI twin, with ZdRepA r1's RDI conjunct): U's r17 premises, word for word and LAST, which
   the RDI rows ask: deflateResetKeep's ghost bound `ds_strstart ds - ds_block_start ds <= 2 ^ 30` (U r17c,
   ZdRdiStmtU.RDI_RESETKEEP; the caller has it from the arm budget) and deflatePrime's `a checked state is at INIT or
   GZIP` (U r17,                       , RDI_PRIME).
   r3 PROPOSED (                  , ASan arm 5): deflateTune_stmtA, Prime's form with U r17's tuning ranges;
   deflateTune's 16-byte frame and no calls on a path the shadow allows (TUNE_STACK_A = 16).
   Statements only.
   zlib 1.4 (                 ; STATEMENT CHANGES on the lead's 1.4 model rows, board       ): deflateResetKeep,
   deflateReset and deflatePrime are stated over spec/zmodel/Api14's rows (deflateResetKeep14_m, deflateReset14_m,
   deflatePrime14_m: what the 1.4 binary computes; the U twin                 names the same rows), and deflatePending
   over DeflateApi2.deflatePending14_m (the row the arms name; it equals deflatePending_m when pending < 2^32, which
   the post states). The preambles and the posts are unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Definition A_DEFLATERESETKEEP : Z := AddrAU.f_deflateResetKeep.
Definition A_DEFLATERESET : Z := AddrAU.f_deflateReset.
Definition A_DEFLATESETHEADER : Z := AddrAU.f_deflateSetHeader.
Definition A_DEFLATEPRIME : Z := AddrAU.f_deflatePrime.
Definition A_DEFLATETUNE : Z := AddrAU.f_deflateTune.
Definition A_DEFLATEPENDING : Z := AddrAU.f_deflatePending.
Definition A_DEFLATEGETDICTIONARY : Z := AddrAU.f_deflateGetDictionary.

(** the stack each call uses below its sp: its frame and its deepest callee's *)
Definition RESETKEEP_STACK_A : Z := 48 + 16 + 4096.
(* zlib 1.4 (                 ): deflateReset's frame is 48 bytes (addi sp,sp,-48 at f_deflateReset: an 8-byte slot,
   s3, s2, s1, s0, ra; A_drStmt.drA_frame); at 1.3.1 it was 32 *)
Definition RESET_STACK_A : Z := 48 + RESETKEEP_STACK_A.
Definition SETHEADER_STACK_A : Z := 16.
(* BOTH image: deflatePrime's frame is 128 bytes (both listing l.98803: add sp,sp,-128; the ASan frame: 112) *)
Definition PRIME_STACK_A : Z := 128 + 16.
Definition TUNE_STACK_A : Z := 16.
Definition PENDING_STACK_A : Z := 16.
Definition GETDICT_STACK_A : Z := 32 + 4096.

Section ZdStmt2A.
Context {rc : runConstT}.

(** deflateResetKeep(strm = pv), OP_DEF_RESET with full = 0: THE MODEL deflateResetKeep_m ds (mkZCall [] 0 z) *)
Definition deflateResetKeep_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc RESETKEEP_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp RESETKEEP_STACK_A ->
    ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->   (* r3 (W4c): U r17c's ghost bound, from the arm budget *)
    (* the new guard (candidate c4, board        /       ;                  ): no input is buffered at the call
       (ZdHzNewU.KEEP_NOBUF, written out); the old guard's premise `ds_level ds = 0 -> ds_matches ds = 0` is
       dropped: no 1.4 lemma uses it (s2b) *)
    ds_lookahead ds = 0 ->
    evtF psegs RNG
      (fun ms' => let '(ds', zr) := Api14.deflateResetKeep14_m ds (mkZCall [] 0 z) in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv ds)
           RESETKEEP_STACK_A m (zr_rc zr) (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATERESETKEEP) fc None m (seg_rom psegs)).

(** deflateReset(strm = pv), OP_DEF_HEADER / PRIME / RESET: THE MODEL deflateReset_m ds (mkZCall [] 0 z); lm_init reads
    configuration_table (DeflPremA.dcfg_okA) *)
Definition deflateReset_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc RESET_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp RESET_STACK_A ->
    DeflPremA.dcfg_okA m ->
    evtF psegs RNG
      (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv ds)
           RESET_STACK_A m (zr_rc zr) (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATERESET) fc None m (seg_rom psegs)).

(** deflateSetHeader(strm = pv, head = hp), OP_DEF_HEADER: hp is the struct the driver filed under the new id [hid]
    (HA hid = Some hp). THE MODEL deflateSetHeader_m ds hid: the state keeps the id (when wrap is 2); srep_defA then reads
    the field as HA's address *)
Definition deflateSetHeader_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv hp hid : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc SETHEADER_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp SETHEADER_STACK_A ->
    0 < hid -> HA hid = Some hp -> 0 < hp < 2^64 ->
    evtF psegs RNG
      (fun ms' => let '(ds', rcv) := DeflateApi2.deflateSetHeader_m ds hid in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) SETHEADER_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATESETHEADER) fc None m (seg_rom psegs)).

(** deflatePrime(strm = pv, bits, value), OP_DEF_PRIME (ints: bits = choice(18), value = u16) *)
Definition deflatePrime_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv bits value : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc PRIME_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp PRIME_STACK_A ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> (Deflate.deflateStateCheck ds = false -> ds_pending ds = 0) ->
    (* r3 (W4c): U r17's premise (                      ): a checked state is at INIT or GZIP *)
    (Deflate.deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    evtF psegs RNG
      (fun ms' => let '(ds', rcv) := Api14.deflatePrime14_m ds bits value in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) PRIME_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEPRIME) fc None m (seg_rom psegs)).

(** deflateTune(strm = pv, good, lazy, nice, chain), OP_DEF_TUNE (good / lazy / nice = bounded(258),
    chain = 1 + choice(128)) *)
Definition deflateTune_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv good lazy nice chain : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc TUNE_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp TUNE_STACK_A ->
    -2^31 <= good < 2^31 -> -2^31 <= lazy < 2^31 -> -2^31 <= nice < 2^31 -> -2^31 <= chain < 2^31 ->
    (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->
    evtF psegs RNG
      (fun ms' => let '(ds', rcv) := DeflateApi2.deflateTune_m ds good lazy nice chain in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) TUNE_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
               (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATETUNE) fc None m (seg_rom psegs)).

(** deflatePending(strm = pv, pending = pendc, bits = bitsc), OP_DEF_PENDING: THE MODEL
    DeflateApi2.deflatePending14_m ds.
                      (board       , the     's       ): the two cells take the code's form. zlib 1.4 writes *bits and
    *pending whenever the state check passes, also on its Z_BUF_ERROR row (pending := (unsigned)-1), so a cell keeps
    its old word only when rcv = Z_STREAM_ERROR (before: "written iff rcv = Z_OK") *)
Definition deflatePending_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv pendc bitsc : Z) (z : zstrm) (ds : deflate_state) (jp jb : word),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc PENDING_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp PENDING_STACK_A ->
    rw_cells psegs m pendc [C4 jp] -> rw_cells psegs m bitsc [C4 jb] -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
    AddrAU.img_hi <= pendc -> AddrAU.img_hi <= bitsc ->   (* r2 *)
    (pendc + 4 <= lo \/ bv_unsigned sp <= pendc) -> (bitsc + 4 <= lo \/ bv_unsigned sp <= bitsc) ->
    (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
    (forall a, (pendc <= a < pendc + 4 \/ bitsc <= a < bitsc + 4) ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    ZdStmtA.slice_okA RNG m pendc 4 -> ZdStmtA.slice_okA RNG m bitsc 4 ->
    evtF psegs RNG
      (fun ms' => let '(rcv, pending, bits) := DeflateApi2.deflatePending14_m ds in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           [(pendc, pendc + 4); (bitsc, bitsc + 4)] PENDING_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
                      /\ rw_cells psegs m' pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
                      /\ rw_cells psegs m' bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)]) ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEPENDING) fc None m (seg_rom psegs)).

(** deflateGetDictionary(strm = pv, dictionary = dp with room for dcap bytes, dictLength = lp), OP_DEF_GETDICT:
    THE MODEL deflateGetDictionary_m ds *)
Definition deflateGetDictionary_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv dp lp dcap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte) (jl : word),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc GETDICT_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp GETDICT_STACK_A ->
    rw_cells psegs m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
    rw_cells psegs m lp [C4 jl] -> lp mod 4 = 0 -> AddrAU.img_hi <= dp -> AddrAU.img_hi <= lp ->   (* r2 *)
    (dp + dcap <= lo \/ bv_unsigned sp <= dp) -> (lp + 4 <= lo \/ bv_unsigned sp <= lp) ->
    (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    (lp + 4 <= dp \/ dp + dcap <= lp) ->
    ZdStmtA.slice_okA RNG m dp dcap -> ZdStmtA.slice_okA RNG m lp 4 ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->   (* U's DEQs r3: patch 13x's guard, false at the call *)
    evtF psegs RNG
      (fun ms' => let '(rcv, d) := DeflateApi2.deflateGetDictionary_m ds in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           [(dp, dp + dcap); (lp, lp + 4)] GETDICT_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds
                      /\ rw_cells psegs m' lp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength d) else jl)]
                      /\ zlength d <= dcap /\ Forall (fun b => 0 <= b < 256) d
                      /\ exists junk', rw_cells psegs m' dp [CB (length d) (Stdio.to_bytes d);
                                                            CB (Z.to_nat (dcap - zlength d)) junk']) ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEGETDICTIONARY) fc None m (seg_rom psegs)).

End ZdStmt2A.
