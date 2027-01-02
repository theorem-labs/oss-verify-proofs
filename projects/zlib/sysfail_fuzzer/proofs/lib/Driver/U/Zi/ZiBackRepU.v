(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiBackStmtDU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).



Definition bstate_cells (j0 j1 jp j3 j3' j4 : list byte) (w : Z) (ist : inflate_state) : list cell :=
  [CB 32 j0; C4 (Z_to_bv 64 (is_dmax ist)); CB 32 j1; C4 (Z_to_bv 64 (is_wbits ist)); C4 (Z_to_bv 64 (is_wsize ist));
   C4 (Z_to_bv 64 (is_whave ist)); C4 (Z_to_bv 64 (is_wnext ist)); CB 4 jp; C8 (Z_to_bv 64 w); CB 4000 j3; CB 3064 j3';
   C4 (Z_to_bv 64 (is_sane ist)); CB 12 j4].

Lemma brep_layout :
  32 = AddrUS.o_inflate_state__dmax /\ 32 + 4 + 32 = AddrUS.o_inflate_state__wbits /\ 72 = AddrUS.o_inflate_state__wsize
  /\ 76 = AddrUS.o_inflate_state__whave /\ 80 = AddrUS.o_inflate_state__wnext /\ 84 + 4 = AddrUS.o_inflate_state__window
  /\ 96 + 4000 + 3064 = AddrUS.o_inflate_state__sane /\ 7160 + 4 + 12 = AddrUS.osz_inflate_state
  /\ AddrUS.osz_inflate_state = ZiBackStmtDU.ISTATE_SIZE.
Proof. repeat split. Qed.

Lemma bstate_cells_size : forall j0 j1 jp j3 j3' j4 w ist, Z.of_nat (cells_size (bstate_cells j0 j1 jp j3 j3' j4 w ist)) = 7176.
Proof. reflexivity. Qed.

Section Rep.
  Context {rc : runConstT}.

  Definition brep_infU (m : mem) (L : N -> option block) (S w : Z) (ist : inflate_state) : Prop :=
    ZRepU.grant_at L (is_self_blk ist) S ZiBackStmtDU.ISTATE_SIZE /\ is_window_blk ist = None
    /\ exists j0 j1 jp j3 j3' j4, rw_cells psegsUS m S (bstate_cells j0 j1 jp j3 j3' j4 w ist)
    /\ arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444.    

  Lemma inf_blks_back : forall ist, is_window_blk ist = None -> inf_blks ist = [is_self_blk ist].
  Proof. intros ist H. unfold inf_blks. rewrite H. reflexivity. Qed.

  Theorem brep_laws_U : ZiBackStmtDU.brep_laws brep_infU.
  Proof.
    split.
    - intros m m' L S w ist (G & WB & j0 & j1 & jp & j3 & j3' & j4 & C & LN) AG.
      split; [exact G|]. split; [exact WB|]. exists j0, j1, jp, j3, j3', j4. split; [| exact LN].
      eapply rw_cells_agree; [exact C|]. intros x Hx. apply AG.
      destruct G as (blk & HL & ES & ROOM). unfold ZiBackStmtDU.ISTATE_SIZE, SIZEOF_inflate_state in ROOM.
      rewrite bstate_cells_size in Hx.
      exists (is_self_blk ist), blk. split; [rewrite inf_blks_back by exact WB; left; reflexivity|]. split; [exact HL|].
      unfold HookU.HOOK_HDR in ES. lia.
    - intros m L L' S w ist (G & WB & C) AG.
      split; [| split; [exact WB| exact C]].
      destruct G as (blk & HL & ES & ROOM). exists blk. split; [| split; [exact ES| exact ROOM]].
      rewrite AG; [exact HL|]. rewrite inf_blks_back by exact WB. left. reflexivity.
  Qed.
End Rep.
