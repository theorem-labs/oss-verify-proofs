(** * GzUW.UW_Rl_kit — deflate_rle's machine frame and continuation shapes on gzio_fuzzer's patched UBSan link
    (U-B2 row 15,               , 2026-10-22)

    The U twin of the plain lineage's GzDA.Rl_kit, as port-design's GzUW.UW_Hf_kit is of GzDA.Hf_kit.
    deflate_rle at 0x217f0 saves ra and s0..s11 in a 128-byte frame above [fj] (never written), dyn_dtree's address
    and its complement ([UW_Rl_defs.rleU_frame]), and keeps the loop-head registers of [UW_Rl_defs.rleRU] through its
    loop: _tr_flush_block and flush_pending are calls here (the plain code inlines flush_pending), so every s
    register survives a flush.  The points:
    - [RKU] at the head, the literal (0x21af8 reloads everything it reads), the tail and need_more;
    - [RKSU] at the run scan 0x218bc: a0 = lookahead, a1 = strstart (match_length already 0);
    - [RKMU] at the match 0x219c8: a1 = match_length;
    - [RKAU] at the in-loop flush 0x21bec: a0 = the new strstart;
    - [RKretU] at the epilogue 0x21dc4: a0 = the block state's code, the s registers anything (the frame restores
      them).
    The context, the footprint and the post are U.Z_slow_kit's ([slow_ctx], [slow_W], [slow_post_gen]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Rl_defs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition RINVU (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (me : mem) (X : deflate_state)
    (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -128) (rleU_frame L fj r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

(** the loop's points, the fixed registers held *)
Definition RKU (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVU L rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleRU L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz pc) fc None m'
                    (seg_rom usegs)).

(** the run scan 0x218bc: a0 = lookahead, a1 = strstart *)
Definition RKSU (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVU L rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleRU L flush r y1 y5 y6 y7 (wz (ds_lookahead X)) (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17
                          y28 y29 y30 y31) F (wz UR_SCAN) fc None m' (seg_rom usegs)).

(** the match 0x219c8: a1 = match_length *)
Definition RKMU (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVU L rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleRU L flush r y1 y5 y6 y7 y10 (wz (ds_match_length X)) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz UR_MATCH) fc None m' (seg_rom usegs)).

(** the in-loop flush site 0x21bec: a0 holds the new strstart *)
Definition RKAU (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVU L rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleRU L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz UR_FBA) fc None m' (seg_rom usegs)).

(** the epilogue, a0 = the block state's code; the s registers are whatever the walk left (the frame restores them) *)
Definition RKretU (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
         (m' : mem),
    RINVU L rest0 lo r fj me X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14
                          y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz UR_EPI) fc None m' (seg_rom usegs)).

Section KIT.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma rleU_epi : forall (dF : deflate_state) (code : Z),
  RKretU L rest0 lo r fj F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof.
  intros dF code. unfold RKretU. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI).
  unfold rleU_frame in FR. unfold UR_EPI.
  pose proof (slow_din L inp rest0 lo r me CTX m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.
