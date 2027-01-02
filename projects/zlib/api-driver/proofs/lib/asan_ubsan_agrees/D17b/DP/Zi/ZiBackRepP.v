(** *                  (unit-d           , ARM24_P): the P twin of       's                  (        ), with AddrP /
    ZRepP / DPImg / LibRepP for the U names. The CONCRETE representation of an inflateBack state, the
    [brep_inf] of ZiBackStmtDP, and its two laws (ZiBackStmtDP.brep_laws).
    What inflateBack reads from the state before writing it (infback.c 1.3.1 / inffast.c): wsize and window (its entry),
    wnext and sane (inflate_fast), dmax (inflate_fast under INFLATE_STRICT only; kept for safety). inflateBackInit_
    writes those plus wbits / whave; everything else of the 7160 bytes is the grant's content, read by nobody before it
    is written. So the representation is: the grant (the state's block, payload [S, S + 7160)), no window block, and the
    7160 bytes as cells with dmax / wbits / wsize / whave / wnext / window / sane holding the model's values.
    Offsets: the table's struct layout (AddrP.o_inflate_state__*, checked by [brep_layout]). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** zlib 1.4 (                 , the     's        (c) of       ; STATEMENT EDIT, the 1.4 layout): the 7176 bytes at S:
    dmax @0x20, wbits @0x44, wsize @0x48, whave @0x4c, wnext @0x50, 4 bytes of padding @0x54 (the new cell jp),
    window @0x58, sane @0x1bf8 (1.3.1: 7160 bytes, dmax @0x1c, wbits @0x38 .. window @0x48, sane @0x1be8, no padding) *)
Definition bstate_cells (j0 j1 jp j3 j3' j4 : list byte) (w : Z) (ist : inflate_state) : list cell :=
  [CB 32 j0; C4 (Z_to_bv 64 (is_dmax ist)); CB 32 j1; C4 (Z_to_bv 64 (is_wbits ist)); C4 (Z_to_bv 64 (is_wsize ist));
   C4 (Z_to_bv 64 (is_whave ist)); C4 (Z_to_bv 64 (is_wnext ist)); CB 4 jp; C8 (Z_to_bv 64 w); CB 4000 j3; CB 3064 j3';
   C4 (Z_to_bv 64 (is_sane ist)); CB 12 j4].

Lemma brep_layout :
  32 = AddrP.o_inflate_state__dmax /\ 32 + 4 + 32 = AddrP.o_inflate_state__wbits /\ 72 = AddrP.o_inflate_state__wsize
  /\ 76 = AddrP.o_inflate_state__whave /\ 80 = AddrP.o_inflate_state__wnext /\ 84 + 4 = AddrP.o_inflate_state__window
  /\ 96 + 4000 + 3064 = AddrP.o_inflate_state__sane /\ 7160 + 4 + 12 = AddrP.osz_inflate_state
  /\ AddrP.osz_inflate_state = ZiBackStmtDP.ISTATE_SIZE.
Proof. repeat split. Qed.

Lemma bstate_cells_size : forall j0 j1 jp j3 j3' j4 w ist, Z.of_nat (cells_size (bstate_cells j0 j1 jp j3 j3' j4 w ist)) = 7176.
Proof. reflexivity. Qed.

Section Rep.
  Context {rc : runConstT}.

  Definition brep_infP (m : mem) (L : N -> option block) (S w : Z) (ist : inflate_state) : Prop :=
    ZRepP.grant_at L (is_self_blk ist) S ZiBackStmtDP.ISTATE_SIZE /\ is_window_blk ist = None
    /\ exists j0 j1 jp j3 j3' j4, rw_cells psegs m S (bstate_cells j0 j1 jp j3 j3' j4 w ist)
    /\ arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444.               

  Lemma inf_blks_back : forall ist, is_window_blk ist = None -> inf_blks ist = [is_self_blk ist].
  Proof. intros ist H. unfold inf_blks. rewrite H. reflexivity. Qed.

  Theorem brep_laws_P : ZiBackStmtDP.brep_laws brep_infP.
  Proof.
    split.
    - intros m m' L S w ist (G & WB & j0 & j1 & jp & j3 & j3' & j4 & C & LN) AG.
      split; [exact G|]. split; [exact WB|]. exists j0, j1, jp, j3, j3', j4. split; [| exact LN].
      eapply rw_cells_agree; [exact C|]. intros x Hx. apply AG.
      destruct G as (blk & HL & ES & ROOM). unfold ZiBackStmtDP.ISTATE_SIZE, SIZEOF_inflate_state in ROOM.
      rewrite bstate_cells_size in Hx.
      exists (is_self_blk ist), blk. split; [rewrite inf_blks_back by exact WB; left; reflexivity|]. split; [exact HL|].
      unfold ZRepP.HOOK_HDR in ES. lia.
    - intros m L L' S w ist (G & WB & C) AG.
      split; [| split; [exact WB| exact C]].
      destruct G as (blk & HL & ES & ROOM). exists blk. split; [| split; [exact ES| exact ROOM]].
      rewrite AG; [exact HL|]. rewrite inf_blks_back by exact WB. left. reflexivity.
  Qed.
End Rep.
