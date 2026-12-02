(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2EntA5.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2EntA5.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): the 11-15 image span (hex) -> the AU image span by AU-FIXED (1 premise); 1 closed-numeral Ei assert deleted and its one use `clear - HS1 HS2 Ei` -> `clear - HS1 HS2`;       the proof-only     edits of the placed ASan twin                             word for word (         's                 /             , hunks 4 13 14 16-18 23-25: the     steps 1 + 3 block, clear-first lias, dlia_l); code hunks (the Both build's register / frame differences) keep this text's side.
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (7 patches). Over my both walks: u2_mid_post names the both code's registers at inflateInit_'s entry: x19 = destLen's cell (the template: left), x21 = left (the template: sourceLen's shadow address), and the frame word FA + 16 holds sourceLen's shadow address (the template: destLen's cell). u2_mid's premises are the template's, word for word. *)
(* reloc14 c54758cb553ae531d9c64ab28111b6b9 *)
(* unit-d            (ZC on ASan, W5): uncompress2 from __asan_stack_malloc_2's return (+0x7c) to inflateInit_'s
   entry, at the machine-state level (evtF over MS): ZcC2EntA5.c2_mid at uncompress2's frame. u2_ea1 (the fake
   frame's header and shadow), u2_ea2 (the two checks, the frame's slots, left / len / s4, *destLen := 0, next_in /
   avail_in), __asan_memset(stream + 64, 0, 24) (D6A/CalleeR6a's contract, a Section hypothesis) and u2_ea3
   (inflateInit_'s arguments). The post: the registers inflateInit__zcA takes and the callee-saved ones uncompress2
   reads after it, the frame's cells, the z_stream as inflateInit_ takes it (ZcHkStmtIA.ziz_strm0A), the fake frame's
   flag word, and how the memory relates to the call's. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EntA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Step Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               steps 1 + 3 (                      method, text-local; measured against the plain build) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.dlia.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
#[local] Abbreviation mem := (word -> option byte).

Lemma ret_pc_u2ms_ret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA3.pcz_u2ms_ret) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA3.pcz_u2ms_ret.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** a 4-byte cell with its writability is its rw cell *)
Lemma zu_rw4_of_wr : forall (m : mem) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 4 v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 v)].
Proof.
  intros m a v W C. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | lia].
Qed.
Lemma zu_rw8_of_wr : forall (m : mem) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 8 v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 v)].
Proof.
  intros m a v W C. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

(** the z_stream as inflateInit_ takes it from uncompress2: next_in, avail_in = 0, 52 junk bytes, memset's 24 zero
    bytes (zalloc, zfree, opaque), 24 junk *)
Lemma zu_strm_of_pieces : forall (m : mem) P (nin : word) a b,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 nin] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (P + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (P + 12) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 52 a] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (P + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 24)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (P + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 nin; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 52 a; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0);
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 b].
Proof.
  intros m P nin a b HN HA HJ HZ HB.
  assert (Z3 : rw_cells psegs m (P + 64) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
  { eapply zc_rw_cells_rebytes; [exact HZ | cbn; tauto | vm_compute; reflexivity]. }
  change [C8 nin; C4 (Z_to_bv 64 0); CB 52 a; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 b]
    with ([C8 nin] ++ ([C4 (Z_to_bv 64 0)] ++ ([CB 52 a]
            ++ ([C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ++ [CB 24 b])))).
  apply (proj2 (ABytes.rw_cells_app psegs m P _ _)). split; [exact HN|].
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). cbn [cells_size csize]. split.
  { replace (P + Z.of_nat (8 + 0)) with (P + 8) by lia. exact HA. }
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). cbn [cells_size csize]. split.
  { replace (P + Z.of_nat (8 + 0) + Z.of_nat (4 + 0)) with (P + 12) by lia. exact HJ. }
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). cbn [cells_size csize]. split.
  - replace (P + Z.of_nat (8 + 0) + Z.of_nat (4 + 0) + Z.of_nat (52 + 0)) with (P + 64) by lia. exact Z3.
  - replace (P + Z.of_nat (8 + 0) + Z.of_nat (4 + 0) + Z.of_nat (52 + 0) + Z.of_nat (8 + (8 + (8 + 0))))
      with (P + 88) by lia. exact HB.
Qed.

Section Mid.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memset_run6aR.

  (** at inflateInit_'s entry: the registers, the frame's cells, the z_stream, the flag word; the memory *)
  (* zlib 1.4 (              ,           ): over       's 1.4 u2_ea1 / u2_ea2 (one path, no one-byte buffer, *destLen
     not written before inflateInit). The registers at inflateInit_'s entry: s2 = F, s3 = left = dlen, s4 = sourceLen's
     cell, s5 = its shadow address, s6 = source, s7 = the stream, s8 = F's shadow, s9 = F, s10 = the shadow base,
     s11 = len = *sourceLen; the frame words FA + 8 / + 16 / + 24 / + 48 hold destLen's shadow address, destLen, dest
     and F; *destLen is unchanged. *)
  Definition u2_mid_post (FR : bvmap 5 word) (fc : bv 32) (R : bvmap 5 word) (M : mem)
      (SP FA F dst dlc src sl slen dlen : Z) (fl : word) (ms' : machine_state) : Prop :=
    exists (R' : bvmap 5 word) (M' : mem) (a b : list byte),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R' FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA3.pcz_iinit_) fc None M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs) /\ RF.rfull R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA3.pcz_u2ii_ret /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_uncompr____str /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 112
      (* BOTH (b3): s3 (x19) keeps destLen's cell and s5 (x21) is left on both (the template: x19 = left,
         x21 = sourceLen's shadow address); the shadow address is parked at FA + 16 (the template: destLen's
         cell there) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sl /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlen
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw src /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slen
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 4
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' F 8 0x41b58ab3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (F + 8) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_uncompress2_z_3
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (F + 16) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress2_z
      /\ (forall i, 4 <= i < 18 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F + i) 1 0)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 16) 8 (sl / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 24) 8 dst
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 48) 8 F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' dlc 8 dlen
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M' (F + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw src); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 52 a; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 b]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M' (F + 248) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 fl]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ([(F, 24); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F, 24); (FA + 48, 8); (FA + 8, 24); (F + 32, 12); (F + 96, 24)]
                    ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) M M'
      /\ (forall x : word, M x <> None -> M' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

  Lemma u2_mid : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (R : bvmap 5 word) (M : mem)
      (SP FA F dst dlc src sl slen dlen : Z) (j0 j1 j2 : word) (junk : list byte) (fl : word),
    RF.rfull R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw src -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dst -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB ->
    (* the frame *)
    FA = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP -> SP mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + 4096 <= FA -> SP <= 2 ^ 47 ->
    (* the fake frame, below the stack window *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + 256) -> F mod 64 = 0 -> F + 256 <= FA - 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M F [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 224 junk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 fl] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M F 256 ->
    (* *destLen *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng dlc 8 ->
    (dlc + 8 <= F \/ F + 256 <= dlc) -> (dlc + 8 <= FA - 4096 \/ SP <= dlc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M dlc 8 dlen -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped M dlc 8 ->
    (* *sourceLen *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 -> 0 <= slen < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng sl 8 ->
    (sl + 8 <= F \/ F + 256 <= sl) -> (sl + 8 <= FA - 4096 \/ SP <= sl) -> (sl + 8 <= dlc \/ dlc + 8 <= sl) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M sl 8 slen -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 ->
    (* zlib 1.4: uncompress2_z's argument checks pass (dest and source non-NULL here) *)
    0 < dst < 2 ^ 47 -> 0 < src < 2 ^ 47 ->
    (* the stack *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped M (FA - 4096) (SP - FA + 4096) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ->
    (* the footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FA - 4096) (SP - FA + 4096) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F 256 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F) 32 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG sl 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sl / 2 ^ 3 + 2147450880) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (F + 96) 24 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (u2_mid_post FR fc R M SP FA F dst dlc src sl slen dlen fl)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA1.pcz_u2ret0) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros RNG FR fc R M SP FA F dst dlc src sl slen dlen j0 j1 j2 junk fl
      HRF H2 H8 H9 H10 H20 H19 H22 H23 H26 EFA SP16 HFA HSP ABK F64 FSEP FRC SWF
      HD1 HD2 HD8 HDL DAM DF DS CD CDS MD HS1 HS2 HS8 HSL SAM SF SS SD CS CSS Hdst Hsrc MST STZ RT MI
      RIMG RST RFF RFS RD RDS RSL RSS RWS.
    pose proof (fz_of_bounds SP) as (Fa1 & Fa2). rewrite <- EFA in Fa1, Fa2. unfold ZC_SAVE in Fa1.
    assert (Ei2 : AddrAU.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK.
    pose proof (@ATOP_hi rc) as AHi. unfold HIGHMEM_LO in HFA. unfold amem_rng, HIGHMEM_LO, SHB in DAM, SAM.
    let v := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = v) by reflexivity.
    assert (FB : AddrAU.img_hi <= F /\ F + 256 <= 2 ^ 47) by lia.
    destruct FB as (FB1 & FB2).
    (*                FB1 / FB2 alone (was 3.4 s u) *)
    assert (FD : 0 <= F / 2 ^ 3 /\ F / 2 ^ 3 + 32 <= 2 ^ 44)
      by first [ (clear - FB1 FB2; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
               | idtac "FB1-L162"; (change (2 ^ 3) with 8; Z.div_mod_to_equations; dlia_l) ].
    assert (DD : 0 <= dlc / 2 ^ 3 < 2 ^ 44)   (*                HD1 / HD2 alone (was 2.4 s u) *)
      by first [ (clear - HD1 HD2; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
               | idtac "FB2-L165"; (change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
    assert (SD0 : 0 <= sl / 2 ^ 3 < 2 ^ 44)   (*                HS1 / HS2 alone (was 2.4 s u) *)
      by first [ (clear - HS1 HS2; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
               | idtac "FB4-L167"; (change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ].
    assert (ZS : zfsh F = shadow_of F) by (rewrite shadow_of_div; reflexivity).
    (* the fake frame's shadow is mapped (its writable window) *)
    assert (MSF : mapped M (zfsh F) 32).
    { pose proof SWF as SW. unfold shw in SW. replace (Z.of_nat (nshz F 256)) with 32 in SW.
      - rewrite <- ZS in SW. apply ZdDeflRepA.mapped_of_wr_atA; [exact SW|]. right. unfold zfsh. lia.
      - unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        (*                the alignment and bounds alone first (was 4.4 s u) *)
        first [ (clear - F64 FB1 FB2; Z.div_mod_to_equations; lia) | idtac "FB3-L175"; (Z.div_mod_to_equations; dlia_l) ]. }
    assert (MFF : mapped M F 256).
    { pose proof FRC as (_ & W). cbn [cells_size csize] in W. apply ZdDeflRepA.mapped_of_wr_atA; [exact W | right; lia]. }
    (* the two length cells' shadow bytes apart from the frame's shadow *)
    assert (DSH : dlc / 2 ^ 3 + 2147450880 + 1 <= zfsh F \/ zfsh F + 24 <= dlc / 2 ^ 3 + 2147450880).
    { clear - DF HD8 F64 HD1 FB1. unfold zfsh. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SSH : sl / 2 ^ 3 + 2147450880 + 1 <= zfsh F \/ zfsh F + 24 <= sl / 2 ^ 3 + 2147450880).
    { clear - SF HS8 F64 HS1 FB1. unfold zfsh. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* A1: the header, the shadow, F parked at FA + 48 *)
    destruct (@u2_ea1 (OP.mkFP FR fc) RNG M R F sl FA H10 H26 H20 H9 FB1 ltac:(clear - FB2; lia)
                ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(clear - HS1 HS2; lia) HS8
                ltac:(clear - HFA Eih; lia) ltac:(clear - Fa1 HSP; lia)
                ltac:(clear - ABK FB1 FB2 Eih; unfold zfsh; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
                ltac:(right; clear - FSEP; lia)
                ltac:(right; clear - FD HFA; unfold zfsh; lia)
                ltac:(intros x Hx; apply MFF; lia)
                ltac:(intros x Hx; apply MSF; lia) ltac:(intros x Hx; apply MST; clear - Hx Fa1; lia)
                ltac:(eapply rng_sub; [exact RFF | lia | lia])
                ltac:(eapply rng_sub; [exact RFS | lia | lia])
                ltac:(eapply rng_sub; [exact RST | clear - Fa1; lia | clear - Fa1; lia]))
      as (R1 & M1 & MS1 & R1_18 & R1_25 & R1_24 & R1_21 & FR1 & CH0 & CH8 & CH16 & CFA48 & SH0 & AG1 & G1).
    assert (TR1 : forall a n v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M a n v -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
              (forall x, a <= x < a + Z.of_nat n -> ~ in_franges [(F, 24); (zfsh F, 24); (FA + 48, 8)] x) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 a n v).
    { intros a n v C K0 K1 K. eapply cell_agree_out; [exact AG1 | intros x Hx; exact (K x Hx) | exact K0 | exact K1 | exact C]. }
    assert (CD1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 dlc 8 dlen).
    { apply TR1; [exact CD | clear - HD1 Eih; lia | clear - HD2; lia |]. intros x Hx Hin. cbn [in_franges] in Hin.
      unfold zfsh in Hin. cbn in Hx. clear - Hx Hin DF DS Fa1 HD1 HD2 HD8 F64 FB1 FB2 DAM Eih.
      change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia. }
    assert (CDS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 (dlc / 2 ^ 3 + 2147450880) 1 0).
    { apply TR1; [exact CDS | clear - DD; lia | clear - DD; lia |]. intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. unfold zfsh in DSH, Hin.
      clear - Hx Hin DSH ABK HD1 HD2 Eih HFA DD. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    assert (CS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 sl 8 slen).
    { apply TR1; [exact CS | clear - HS1 Eih; lia | clear - HS2; lia |]. intros x Hx Hin. cbn [in_franges] in Hin.
      unfold zfsh in Hin. cbn in Hx. clear - Hx Hin SF SS Fa1 HS1 HS2 HS8 F64 FB1 FB2 SAM Eih.
      change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia. }
    assert (CSS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 (sl / 2 ^ 3 + 2147450880) 1 0).
    { apply TR1; [exact CSS | clear - SD0; lia | clear - SD0; lia |]. intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. unfold zfsh in SSH, Hin.
      clear - Hx Hin SSH ABK HS1 HS2 Eih HFA SD0. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    clear DSH SSH.
    (* A2: the checks, the frame's slots, the cursors, memset's arguments *)
    destruct (@u2_ea2 (OP.mkFP FR fc) RNG M1 R1 FA F sl dlc dst src slen dlen
                ltac:(rewrite FR1 by reflexivity; exact H9) R1_25 ltac:(rewrite FR1 by reflexivity; exact H20) R1_21
                ltac:(rewrite FR1 by reflexivity; exact H19) ltac:(rewrite FR1 by reflexivity; exact H26)
                ltac:(rewrite FR1 by reflexivity; exact H23) ltac:(rewrite FR1 by reflexivity; exact H22)
                ltac:(unfold HIGHMEM_LO; clear - HFA; lia) ltac:(clear - Fa1 HSP; lia) FB1 ltac:(clear - FB2; lia)
                ltac:(clear - F64; Z.div_mod_to_equations; lia)
                HD1 HD2 HD8 HS1 HS2 HS8 Hdst Hsrc HSL HDL ltac:(clear - DS Fa1; lia)
                ltac:(clear - SS Fa1; lia) SD ltac:(left; clear - FSEP; lia) ltac:(clear - DF; lia)
                CSS1 CDS1 CD1 CS1
                ltac:(intros x Hx; apply G1, MST; clear - Hx Fa1; lia)
                ltac:(intros x Hx; apply G1, MFF; clear - Hx; lia)
                ltac:(eapply rng_sub; [exact RST | clear - Fa1; lia | clear - Fa1; lia]) RD RDS RSL RSS
                ltac:(eapply rng_sub; [exact RFF | clear - F64; lia | clear - F64; lia]))
      as (R2 & M2 & MS2 & R2_1 & R2_10 & R2_11 & R2_12 & R2_27 & R2_19 & R2_23 & FR2
          & C8f & C16f & C24f & CSRC & CAI & AG2 & G2).
    pose proof (mstepsF_trans _ _ _ _ _ MS1 MS2) as MS12. clear MS1 MS2.
    (* the memory at memset's call *)
    assert (AG12 : agree_out [(F, 24); (zfsh F, 24); (FA + 48, 8); (FA + 8, 24); (F + 32, 12)] M M2).
    { intros x Hx. rewrite (AG2 x), (AG1 x); [reflexivity| |]; intros Hin; apply Hx; cbn [in_franges] in Hin |- *; clear - Hin; tauto. }
    assert (G12 : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply G2, G1, Hx).
    assert (MI2 : Mem.mem_inv s6a_segs M2).
    { eapply IbRt6a.mem_inv_agree; [exact AG12 | | exact MI]. intros x Hx. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]; [apply MFF | apply MSF | apply MST | apply MST | apply MFF]; dlia_l. }
    assert (RT2 : RtCellsA.rt_cellsA M2).
    { eapply IbRt6a.rt_cellsA_agree; [exact AG12 | | exact RT]. intros x Hx Hin. cbn [in_franges] in Hin.
      unfold zfsh in Hin. clear - Hx Hin FB1 HFA HD1 FD Eih Fa1. lia. }
    assert (STZ2 : stk_shz0 s6a_segs M2 FA Callee6a.AM_STK).
    { unfold stk_shz0 in STZ |- *. eapply (shz0_agree s6a_segs _ M M2); [exact AG12 | | exact STZ].
      intros x Hx Hin. cbn [in_franges] in Hin.
      clear - Hx Hin Fa1 Fa2 HSP FSEP FB1 FB2 F64 HFA DS DF HD1 HD2 DAM ABK Eih AHi.
      unfold Callee6a.AM_STK, nshz, shadow_of, SHB, zfsh in *.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    assert (SZM : shz0 s6a_segs M2 (F + 96) 24).
    { apply c2_shz_strm; [lia | exact F64 | lia |]. intros i Hi.
      eapply cell_agree_out; [exact AG2 | | unfold zfsh; dlia_l | unfold zfsh; cbn; dlia_l | exact (SH0 i Hi)].
      intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. unfold zfsh in Hx.
      clear - Hx Hin Hi FD HFA FSEP DAM ABK Eih. lia. }
    assert (SWM : shw s6a_segs M2 (F + 64) 64).
    { apply (IbRt6a.shw_grow M M2 _ _ G12). eapply ShadowKitA.shw_sub; [| | | | | exact SWF]; lia. }
    assert (MF2 : forall x : word, F <= bv_unsigned x < F + 256 -> M2 x <> None) by (intros x Hx; apply G12, MFF, Hx).
    destruct (zc_rw_cb_of_wview M2 (F + 96) 24 ltac:(dlia_l) ltac:(dlia_l) ltac:(right; dlia_l)
                ltac:(intros a Ha; rewrite ref_wview_overlay by (rewrite wa_unsigned by dlia_l; dlia_l);
                      apply MF2; rewrite wa_unsigned by dlia_l; dlia_l))
      as (j96 & RW96).
    (* the run so far, then memset *)
    eapply (zc_evtF_of_mstepsF_mkR' psegs RNG _ R FR (zw pcz_u2ret0) (zw pcz_amset) fc M M2 (seg_rom psegs) R2 HRF MS12).
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER2.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & _ & _ & _ & g8 & g9 & g10 & g11 & g12 & _ & _ & _ & _ & _ & g18 & g19 & g20 & g21 & g22
          & g23 & g24 & g25 & g26 & g27 & _).
    subst R2.
    rewrite g1 in R2_1. rewrite g10 in R2_10. rewrite g11 in R2_11. rewrite g12 in R2_12. rewrite g21 in R2_19.
    rewrite g23 in R2_23. rewrite g27 in R2_27.
    (* the callee-saved registers through A1 / A2 *)
    assert (X2 : x2 = zw FA) by (rewrite <- g2; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H2).
    assert (X3 : x3 = getr R 3) by (rewrite <- g3; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; reflexivity).
    assert (X4 : x4 = getr R 4) by (rewrite <- g4; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; reflexivity).
    assert (X8 : x8 = zw SP) by (rewrite <- g8; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H8).
    assert (X9 : x9 = zw FA) by (rewrite <- g9; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H9).
    assert (X18 : x18 = zw F) by (rewrite <- g18; rewrite FR2 by reflexivity; exact R1_18).
    assert (X20 : x20 = zw sl) by (rewrite <- g20; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H20).
    (* BOTH (b3): x19 = destLen's cell through A1 / A2 (x21 = left is R2_19) *)
    assert (X19 : x19 = zw dlc) by (rewrite <- g19; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H19).
    assert (X22 : x22 = zw src) by (rewrite <- g22; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H22).
    assert (X24 : x24 = zw (zfsh F)) by (rewrite <- g24; rewrite FR2 by reflexivity; exact R1_24).
    assert (X25 : x25 = zw F) by (rewrite <- g25; rewrite FR2 by reflexivity; exact R1_25).
    assert (X26 : x26 = zw SHB) by (rewrite <- g26; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H26).
    clear g1 g2 g3 g4 g8 g9 g10 g11 g12 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 FR1 FR2.
    subst x1 x2 x8 x9 x10 x11 x12 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
    assert (UFA : bv_unsigned (zw FA) = FA) by (apply u_zw_small; lia).
    eapply evtF_cut.
    { eapply (AMEMSET RNG _ (zw FA) x3 x4 x5 x6 x7 (zw SP) (zw FA) _ _ _ x13 x14 x15 x16 x17 (zw F) (zw dlc) (zw sl)
                (zw dlen) (zw src) (zw (F + 32)) (zw (zfsh F)) (zw F)
                (zw SHB) (zw slen) x28 x29 x30 x31 FR fc M2 (F + 96) 0 24 j96); rewrite ?UFA.
      - lia.
      - lia.
      - lia.
      - lia.
      - exact RW96.
      - intros _. split; [apply (shz0_shz s6a_segs); [lia | lia | exact SZM]|].
        split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|]. split; [lia|]. exists (F + 64), (F + 128).
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        replace (F + 128 - (F + 64)) with 64 by lia. exact SWM.
      - exact RT2.
      - exact MI2.
      - unfold Callee6a.AM_STK, HIGHMEM_LO. lia.
      - lia.
      - exact STZ2.
      - intros x Hx. apply G12, MST. unfold Callee6a.AM_STK in Hx. lia.
      - left. unfold Callee6a.AM_STK. lia.
      - replace (F + 32 + 64) with (F + 96) by lia. reflexivity.
      - reflexivity.
      - reflexivity.
      - exact RIMG.
      - eapply rng_sub; [exact RST | unfold Callee6a.AM_STK; lia | unfold Callee6a.AM_STK; lia].
      - eapply rng_sub; [exact RFF | lia | lia].
      - intros _. exact RWS. }
    intros ms3 POST3.
    destruct POST3 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & M3 & -> & RWZ & AG3 & STZ3
                       & G3 & MI3).
    rewrite UFA in AG3, STZ3.
    rewrite ret_pc_u2ms_ret.
    (* u2_ea3: inflateInit_'s arguments *)
    set (R3 := mkR (zw pcz_u2ms_ret) (zw FA) x3 x4 t0 t1 t2 (zw SP) (zw FA) (Z_to_bv 64 (F + 96)) a1 a2 a3 a4 a5 a6 a7
                 (zw F) (zw dlc) (zw sl) (zw dlen) (zw src) (zw (F + 32))
                 (zw (zfsh F)) (zw F) (zw SHB) (zw slen) t3 t4 t5 t6).
    destruct (@u2_ea3 (OP.mkFP FR fc) RNG M3 R3 F ltac:(reflexivity) ltac:(lia))
      as (R4 & MS4 & R4_1 & R4_10 & R4_11 & R4_12 & FR4).
    assert (RF4 : RF.rfull R4).
    { pose proof (RF.msteps_rfull s6a_segs _ _ (mstepsF_msteps s6a_segs RNG _ _ MS4) (RF.rfull_mkR _ _ _ _ _ _ _ _ _ _ _ _
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as X. cbn [ms_regs OP.mkst] in X.
      destruct X as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
                     & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & E4).
      rewrite E4. apply RF.rfull_mkR. }
    rewrite !BK.mkst_MS in MS4.
    (* the memory at inflateInit_'s entry *)
    assert (AGT : agree_out ([(F, 24); (zfsh F, 24); (FA + 48, 8); (FA + 8, 24); (F + 32, 12); (F + 96, 24)]
                             ++ stk_out FA Callee6a.AM_STK) M M3).
    { intros x Hx. rewrite (AG3 x), (AG12 x); [reflexivity| |]; intros Hin; apply Hx; cbn [in_franges app] in Hin |- *;
        clear - Hin; tauto. }
    assert (G13 : forall x : word, M x <> None -> M3 x <> None) by (intros x Hx; apply G3, G12, Hx).
    assert (D3 : forall a, F <= a < F + 24 \/ zfsh F <= a < zfsh F + 24 \/ FA + 8 <= a < FA + 32
                   \/ FA + 48 <= a < FA + 56 \/ dlc <= a < dlc + 8 \/ F + 32 <= a < F + 44 ->
                   ~ in_franges ((F + 96, 24) :: stk_out FA Callee6a.AM_STK) a).
    { intros a Ha Hin. cbn [in_franges stk_out] in Hin.
      clear - Ha Hin Fa1 Fa2 HSP FSEP FB1 FB2 F64 HFA DS DF HD1 HD2 HD8 DAM ABK Eih AHi.
      unfold Callee6a.AM_STK, shadow_of, SHB, nshz, zfsh in *.
      rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    assert (TR3 : forall a n v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M2 a n v -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
              (forall x, a <= x < a + Z.of_nat n -> ~ in_franges ((F + 96, 24) :: stk_out FA Callee6a.AM_STK) x) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M3 a n v).
    { intros a n v C K0 K1 K. eapply cell_agree_out; [exact AG3 | intros x Hx; exact (K x Hx) | exact K0 | exact K1 | exact C]. }
    assert (TR2 : forall a n v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 a n v -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
              (forall x, a <= x < a + Z.of_nat n -> ~ in_franges [(FA + 8, 24); (F + 32, 12)] x) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M2 a n v).
    { intros a n v C K0 K1 K. eapply cell_agree_out; [exact AG2 | intros x Hx; exact (K x Hx) | exact K0 | exact K1 | exact C]. }
    assert (MF3 : forall a, F <= a < F + 256 -> wview psegs M3 (wa a) <> None).
    { intros a Ha. rewrite ref_wview_overlay by (rewrite wa_unsigned by dlia_l; dlia_l). apply G13, MFF.
      rewrite wa_unsigned by dlia_l. lia. }
    assert (WR3 : forall a n, F <= a -> a + n <= F + 256 -> Mem.wr_at psegs M3 a n).
    { intros a n Ha Hn. split; [lia|]. split; [lia|]. intros i Hi. apply MF3. dlia_l. }
    destruct (zc_rw_cb_of_wview M3 (F + 44) 52 ltac:(lia) ltac:(lia) ltac:(right; lia)
                ltac:(intros a Ha; apply MF3; lia)) as (ja & RWa).
    destruct (zc_rw_cb_of_wview M3 (F + 120) 24 ltac:(lia) ltac:(lia) ltac:(right; lia)
                ltac:(intros a Ha; apply MF3; lia)) as (jb & RWb).
    assert (RWfl : rw_cells psegs M3 (F + 248) [C8 fl]).
    { change [C8 j0; C8 j1; C8 j2; CB 224 junk; C8 fl] with ([C8 j0; C8 j1; C8 j2; CB 224 junk] ++ [C8 fl]) in FRC.
      apply (proj1 (ABytes.rw_cells_app psegs M F _ _)) in FRC. destruct FRC as (_ & FL0).
      cbn [cells_size csize] in FL0. replace (F + Z.of_nat (8 + (8 + (8 + (224 + 0))))) with (F + 248) in FL0 by lia.
      eapply (ShadowKitA.rw_cells_agree psegs _ M M3); [exact FL0 | exact AGT |].
      intros x Hx Hin. cbn [cells_size csize in_franges app stk_out] in Hx, Hin.
      clear - Hx Hin Fa1 Fa2 HSP FSEP FB1 FB2 F64 HFA DS DF HD1 HD2 DAM ABK Eih AHi.
      unfold Callee6a.AM_STK, shadow_of, SHB, nshz, zfsh in *. rewrite !Z.shiftr_div_pow2 in Hin by lia.
      change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    assert (CSRC3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M3 (F + 32) 8 src)
      by (apply TR3; [exact CSRC | dlia_l | dlia_l | intros x Hx; apply D3; cbn in Hx; dlia_l]).
    assert (CAI3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M3 (F + 40) 4 0)
      by (apply TR3; [exact CAI | dlia_l | dlia_l | intros x Hx; apply D3; cbn in Hx; dlia_l]).
    exists (MS R4 FR (zw pcz_iinit_) fc None M3 (seg_rom psegs)). split; [exact MS4|].
    exists R4, M3, ja, jb. split; [reflexivity|]. split; [exact RF4|].
    (* the registers *)
    split; [exact R4_1|].
    split; [exact (FR4 2%bv eq_refl)|].
    split; [exact R4_10|]. split; [exact R4_11|]. split; [exact R4_12|].
    split; [exact (FR4 8%bv eq_refl)|]. split; [exact (FR4 9%bv eq_refl)|].
    split; [exact (FR4 18%bv eq_refl)|]. split; [exact (FR4 19%bv eq_refl)|].
    split; [exact (FR4 20%bv eq_refl)|]. split; [exact (FR4 21%bv eq_refl)|].
    split; [exact (FR4 22%bv eq_refl)|]. split; [exact (FR4 23%bv eq_refl)|].
    split; [exact (FR4 24%bv eq_refl)|]. split; [exact (FR4 25%bv eq_refl)|].
    split; [exact (FR4 26%bv eq_refl)|]. split; [exact (FR4 27%bv eq_refl)|].
    split; [exact (eq_trans (FR4 3%bv eq_refl) X3)|].
    split; [exact (eq_trans (FR4 4%bv eq_refl) X4)|].
    (* the cells *)
    assert (DH : forall o, 0 <= o -> o + 8 <= 24 -> forall x, F + o <= x < F + o + Z.of_nat 8 ->
                   ~ in_franges [(FA + 8, 24); (F + 32, 12)] x
                   /\ ~ in_franges ((F + 96, 24) :: stk_out FA Callee6a.AM_STK) x).
    { intros o Ho1 Ho2 x Hx. cbn in Hx. split.
      - intros Hin. cbn [in_franges] in Hin. clear - Hx Hin Ho1 Ho2 FSEP DF. lia.
      - apply D3. clear - Hx Ho1 Ho2. lia. }
    split; [apply TR3; [apply TR2; [exact CH0 | lia | lia | intros x Hx; apply (DH 0); lia] | lia | lia
                       | intros x Hx; apply (DH 0); lia]|].
    split; [apply TR3; [apply TR2; [exact CH8 | lia | lia | intros x Hx; apply (DH 8); lia] | lia | lia
                       | intros x Hx; apply (DH 8); lia]|].
    split; [apply TR3; [apply TR2; [exact CH16 | lia | lia | intros x Hx; apply (DH 16); lia] | lia | lia
                       | intros x Hx; apply (DH 16); lia]|].
    split.
    { intros i Hi. unfold zfsh in *. apply TR3; [apply TR2; [exact (SH0 i Hi) | dlia_l | dlia_l |] | dlia_l | dlia_l |].
      - intros x Hx Hin. cbn in Hx, Hin. clear - Hx Hin Hi FD HFA FSEP DAM ABK Eih. lia.
      - intros x Hx. apply D3. cbn in Hx. unfold zfsh. clear - Hx Hi. lia. }
    split; [apply TR3; [exact C8f | dlia_l | dlia_l | intros x Hx; apply D3; cbn in Hx; dlia_l]|].
    split; [apply TR3; [exact C16f | dlia_l | dlia_l | intros x Hx; apply D3; cbn in Hx; dlia_l]|].
    split; [apply TR3; [exact C24f | dlia_l | dlia_l | intros x Hx; apply D3; cbn in Hx; dlia_l]|].
    split; [apply TR3; [apply TR2; [exact CFA48 | dlia_l | dlia_l | intros x Hx Hin; cbn [in_franges] in Hin; cbn in Hx; dlia_l]
                       | dlia_l | dlia_l | intros x Hx; apply D3; cbn in Hx; dlia_l]|].
    split; [apply TR3; [apply TR2; [exact CD1 | dlia_l | dlia_l
                                   | intros x Hx Hin; cbn [in_franges] in Hin; cbn in Hx;
                                     clear - Hx Hin DS DF Fa1 FSEP; dlia_l]
                       | dlia_l | dlia_l | intros x Hx; apply D3; cbn in Hx; dlia_l]|].
    split.
    { apply zu_strm_of_pieces.
      - exact (zu_rw8_of_wr M3 (F + 32) src (WR3 (F + 32) 8 ltac:(lia) ltac:(lia)) CSRC3).
      - replace (F + 32 + 8) with (F + 40) by lia.
        exact (zu_rw4_of_wr M3 (F + 40) 0 (WR3 (F + 40) 4 ltac:(lia) ltac:(lia)) CAI3).
      - replace (F + 32 + 12) with (F + 44) by lia. exact RWa.
      - replace (F + 32 + 64) with (F + 96) by lia. exact RWZ.
      - replace (F + 32 + 88) with (F + 120) by lia. exact RWb. }
    split; [exact RWfl|].
    split; [exact AGT|]. split; [exact G13|]. split; [exact MI3|].
    split; [| exact STZ3].
    eapply IbRt6a.rt_cellsA_agree; [exact AG3 | | exact RT2]. intros x Hx Hin.
    cbn [in_franges stk_out] in Hin. clear - Hx Hin Fa1 Fa2 HSP FSEP FB1 HFA Eih.
    unfold Callee6a.AM_STK, shadow_of, SHB, nshz in Hin.
    rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia.
  Qed.
End Mid.
