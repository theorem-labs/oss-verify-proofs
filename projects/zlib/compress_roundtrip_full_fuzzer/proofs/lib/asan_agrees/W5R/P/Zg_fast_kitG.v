(** * W5R.P.Zg_fast_kitG — deflate_fast's walk kit at every deflateInit2 geometry (mmap-port,           ; geometry
      pin, kit for the deflate_fast family; beside Zg_fast_kit, whose names keep the old sizes)

    Zg_fast_kit's invariant and continuation shapes ([FINVG], [FKG] / [FKAG] / [FKDG] / [FKLG] / [FK9G] / [FKsG] /
    [FKretG]) with [DREPG] + [dszG] and the footprint [slow_WG]; [fast_epiG] over [slow_ctxG] / [slow_post_genG].
    The constants, the frame [fast_frame] and the register file [fastR] carry no geometry and are Zg_fast_kit's.
    NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_fast_kit.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt fba35e8b58d1aba4a1804d3a2b14f185 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.InitMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_tr_rod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zg_fast_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition FINVG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -128) (fast_frame j0 flush r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_WG L WS HS LB rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition FKG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition FKAG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 y10 y11 (wz (ds_strstart X)) y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_FBA) fc None m' (seg_rom psegs)).

Definition FKDG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 (wz (ds_match_length X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_DIST) fc None m' (seg_rom psegs)).

Definition FKLG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) (hh : Z) : Prop :=
  forall (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (fastR L r y1 y5 y6 y7 y10 (wz hh) y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) F (wz Z_FAST_LMCALL) fc None m' (seg_rom psegs)).

Definition FK9G (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          (wz Z_LENGTH_CODE) (wz (-1)) (wz (dl_As L + 212)) (wz (dl_As L + 5888)) (wz Z_DIST_CODE) (wz (dl_As L + 2504)) (wz 3) (wz 65535) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition FKsG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition FKretG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz Z_FAST_EPI) fc None m' (seg_rom psegs)).

Section KITG.
Variables (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma fast_epiG : forall (dF : deflate_state) (code : Z),
  FKretG L WS HS LB flush rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) code dF.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX.
  intros dF code. unfold FKretG. intros until m'. intros (DR & SZ & DOUT & _ & (j0 & FR) & STK & MU & WM & MI).
  unfold fast_frame in FR. unfold Z_FAST_EPI.
  pose proof (slow_dinG L WS HS LB inp rest0 lo r me CTX m' MU) as DIN. unfold slow_WG in MU.
  pose proof (scg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End KITG.
