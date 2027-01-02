(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_leafStmt.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none.
   NEW PREMISES in `aghA`: `0 < hp` (was `0 <= hp`) and `hp mod 8 = 0` (                               section 2). *)
(* pc-inflate (ASan inflate API ring,           item 2): the leaf API functions on the set-16 dsl ASan image, each one
   machine piece in evtF, entry to return, with concrete cells. Each opens with the same inflateStateCheck (strm,
   zalloc, zfree, state non-NULL; state->strm = strm; HEAD <= mode <= SYNC, every field read through its shadow byte) in a
   16-byte frame that saves only ra; the pieces take the stream as a live one (`alfA_live`), so the check passes.
   - inflateUndermine (<11-15 addr>): sane := 1, return Z_DATA_ERROR (this build has no INFLATE_ALLOW_INVALID_DISTANCE_TOOFAR_ARRR);
   - inflateCodesUsed (<11-15 addr>): return (next - codes) / sizeof(code);
   - inflateSyncPoint (<11-15 addr>): return mode == STORED && bits == 0;
   - inflateValidate (<11-15 addr>): wrap |= 4 if check && wrap, else wrap &= ~4; return Z_OK;
   - inflateMark (<11-15 addr>): return (back << 16) + (COPY: length; MATCH: was - length; else 0);
   - inflateGetHeader (<11-15 addr>): (wrap & 2) = 0: Z_STREAM_ERROR; else state->head := head, head->done := 0, Z_OK.
   zlib 1.4 (                 ; the     's        of         restated to the 1.4 layout, J6S/ISLayout, and the 1.4
   ASan image                                 ): sane S + 7160 (inflateUndermine <11-15 addr> .. <11-15 addr>: lui 2 ; addw
   -1032 ; sw); next S + 160 and codes S + 1384 (inflateCodesUsed); bits S + 104 (inflateSyncPoint); length S + 108,
   back / was S + 7164 / 7168 (inflateMark); head S + 56 (inflateGetHeader); inflateValidate also writes reqwrap
   (S + 20). 1.4 entries: <11-15 addr>, <11-15 addr>, <11-15 addr>, <11-15 addr>, <11-15 addr>, <11-15 addr>. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

(* R4 DROP: A_IUM / A_ICU / A_ISP / A_IVA (inflateUndermine, inflateCodesUsed, inflateSyncPoint, inflateValidate):
   not linked in the r2 AU pin; see the note in Section Stmts. *)
Definition A_IMK : Z := AddrAU.f_inflateMark.                         (** <11-15 addr> *)
Definition A_IGH : Z := AddrAU.f_inflateGetHeader.                    (** <11-15 addr> *)

(** where things lie: the 16-byte frame on the thread stack; the z_stream and the state (application memory above the
    image) apart from it and from each other *)
Definition alfA_geo (sp lo pv S : Z) : Prop :=
  lo + 16 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 16
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAU.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAU.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAU.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state with their shadow *)
Definition alfA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 16) 16
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

(** a live stream as inflateStateCheck reads it: strm->state / zalloc / zfree, state->strm and mode, the shadow *)
Definition alfA_live (m : mem) (pv S zah zfh mode : Z) : Prop :=
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh)]
  /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
  /\ shz0 psegs m pv 112 /\ shz0 psegs m S 7176
  /\ 0 < zah < 2 ^ 64 /\ 0 < zfh < 2 ^ 64 /\ 16180 <= mode <= 16211.

Section Stmts.
Context {rc : runConstT}.

(* R4 DROP (                      ): the statements aumA (inflateUndermine), acuA (inflateCodesUsed), aspA
   (inflateSyncPoint) and avaA with ava_wrap (inflateValidate) are not ported: the r2 ASan+UBSan pin does not link
   these four functions (no AddrAU f_ name; dsl.c calls none of them).                           has the rows. *)

(** [amkA]: inflateMark(strm): return (back << 16) + (mode == COPY ? length : mode == MATCH ? was - length : 0), the
    second term as a 32-bit unsigned; nothing written outside the frame. length and was are any 32-bit unsigned
    (11-01,                 the code zero-extends the term, so < 2^31 was more than it needs) *)
Definition amk_low (mode len was : Z) : Z :=
  if mode =? 16195 then len else if mode =? 16204 then (was - len) mod 2 ^ 32 else 0.
Definition amkA : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh mode back was len : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    alfA_geo sp lo pv S -> alfA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    alfA_live m pv S zah zfh mode ->
    rw_cells psegs m (S + 108) [C4 (Z_to_bv 64 len)] ->
    rw_cells psegs m (S + 7164) [C4 (Z_to_bv 64 back); C4 (Z_to_bv 64 was)] ->
    0 <= len < 2 ^ 32 -> 0 <= was < 2 ^ 32 -> - 2 ^ 31 <= back < 2 ^ 31 ->
    (forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (back * 65536 + amk_low mode len was))
                  a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IMK) fc None m (seg_rom psegs)).
(** [aghA]: inflateGetHeader(strm, head): no gzip wrap (wrap & 2 = 0): return Z_STREAM_ERROR; else state->head := head,
    head->done := 0, return Z_OK. The gz_header's done field (head + 72) is the caller's, with a zero shadow byte.
    r1 (          , for A_ighA): the wrap word is any int, as ZiRepA.isk_rangesA has it (the code reads its low byte). *)
Definition aghA : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hp : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh mode wrap head done : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    alfA_geo sp lo pv S -> alfA_fp RNG sp pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    alfA_live m pv S zah zfh mode ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wrap)] -> - 2 ^ 31 <= wrap < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 head)] ->
    (* the gz_header's done field: application memory apart from the frame, the z_stream and the state; its shadow byte
       is zero; both in the footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (hp + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 done)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (hp + 72)) [Z_to_bv 8 0] ->
    0 < hp -> hp mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (hp + 72) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= hp + 72 -> (hp + 76 <= lo \/ sp <= hp + 72) ->
    (hp + 76 <= pv \/ pv + 112 <= hp + 72) -> (hp + 76 <= S \/ S + 7176 <= hp + 72) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (hp + 72) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (hp + 72)) 1 ->
    (Z.land wrap 2 = 0 ->
     forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (Z.land wrap 2 <> 0 ->
     forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 16, sp); (S + 56, S + 64); (hp + 72, hp + 76)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> alfA_live m' pv S zah zfh mode ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 hp)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (hp + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0)] ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 hp) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IGH) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End Stmts.
