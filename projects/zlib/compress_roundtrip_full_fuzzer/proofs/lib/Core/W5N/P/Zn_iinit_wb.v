(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , the iinit re-point,           s3, part A): inflateInit2_ on a harness stream at every
   windowBits the harness passes, from W5N/P/Zr_iinit.v (windowBits 15); the post is W5's inflateInit2 post at the state
   and stream inflateInit2 makes at [iwb] (iinit_of_wb / zi_init_wb, ZG/ZTaintI). NEW file. *)
(* W5N at 1.4 (pc-inflate           , round B inflate class): REWRITTEN for zlib 1.4 over unit-d's 1.4 W5N Zr_iinit
   (windowBits 15). 1.4's inflateInit2_ (       ) checks zalloc / zfree before its frame, keeps windowBits in s2 across
   ZALLOC(strm, 1, 7176), memsets the state past byte 8, stores strm / mode / strm->state, then DECODES windowBits
   itself (        ..        ): [blt 0] raw (wrap 0, wbits = -windowBits), else wrap = (windowBits >> 4) + 5 and
   wbits = windowBits & 15 below 48; 8 <= wbits <= 15 or wbits = 0 passes. It stores wrap, reqwrap, reqbits, wbits
   (four words) and calls inflateReset (       ), Zn_ireset2_wb.ireset14_spec_wb. Three decode paths:
     9..15 / 25..31 / 41..47: unit-d's path at 15;
     0 / 16 / 32: the `bltu wbits - 8, 8` falls through, `         `, `bne wbits, 0` falls through to the stores;
     -15..-9 (raw): `blt` taken to        , `bltu a1, -15` falls through, wrap 0, wbits = -windowBits, `bltu` taken.
   The fresh state is read at jkz (the block first 8 junk bytes, then the memset zeros) as in Zr_iinit; the model
   state is the same at every junk (iinit_of_wb_orc_any). W5N isA (Z_irep at 1.4, this round) names the state
   reqwrap / reqbits, so the four stores are its own cells. Edits from the 1.3.1 file: the whole machine half. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_img.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_ireset2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_ireset2_wb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zr_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH
  ubsan_halts.Z.RefInflateSafeS3. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.ZG.RefInflateEqD
  ubsan_halts.ZG.RefInflateEqU ubsan_halts.ZG.RefInflateEqS. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.HarnessSmall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

(** ** the zlib band's decoding: wrap 5, wbits = windowBits, a valid windowBits *)
Lemma iwb_zl_cases : forall iwb, iwb_zl iwb ->
  iwb = 0 \/ iwb = 9 \/ iwb = 10 \/ iwb = 11 \/ iwb = 12 \/ iwb = 13 \/ iwb = 14 \/ iwb = 15.
Proof. intros iwb H. unfold iwb_zl in H. lia. Qed.

Lemma iwb_zl_wrap : forall iwb, iwb_zl iwb -> ir2_wrap iwb = 5.
Proof.
  intros iwb H. apply iwb_zl_cases in H.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ] ]; reflexivity.
Qed.
Lemma iwb_zl_wb : forall iwb, iwb_zl iwb -> ir2_wb iwb = iwb.
Proof.
  intros iwb H. apply iwb_zl_cases in H.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ] ]; reflexivity.
Qed.
Lemma iwb_zl_bad : forall iwb, iwb_zl iwb -> ir2_bad iwb = false.
Proof.
  intros iwb H. apply iwb_zl_cases in H.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ] ]; reflexivity.
Qed.

(** [ZG] the band over the widened UWS (Zn_ireset2_wb.iwb_w5: zlib 0 / 9..15, gzip 16 / 25..31, auto 32 / 41..47,
    raw -15..-9) *)
Ltac w5_cases H v :=
  let C := fresh "C" in pose proof (iwb_w5_cases _ H) as C;
  repeat match goal with
         | C : (_ \/ _) \/ _ |- _ => destruct C as [C | C]
         | C : v = _ \/ _ |- _ => destruct C as [-> | C]
         end; try subst v.

Lemma iwb_w5_bad : forall iwb, iwb_w5 iwb -> ir2_bad iwb = false.
Proof. intros iwb H. w5_cases H iwb; reflexivity. Qed.

(** ** the model's state and stream after inflateInit2 at [iwb] (ZG/ZTaintI.iinit_of_wb / iz_wb / zi_init_wb) *)
Lemma zi_init_wb_z : forall iwb, iwb_w5 iwb ->
  zs_msg (iz_wb iwb) = MSG_NULL /\ zs_adler (iz_wb iwb) = Z.land (ir2_wrap iwb) 1 /\ zs_total_in (iz_wb iwb) = 0 /\ zs_total_out (iz_wb iwb) = 0.
Proof. intros iwb H. w5_cases H iwb; unfold iz_wb, ireset_z, z_pre; cbn; repeat split; reflexivity. Qed.

(* [1.4: s_pre zeroes the state (zmemzero): the allocator's bytes are never read] *)
Lemma iinit_of_wb_orc_any : forall (j1 j2 : list byte) iwb, iinit_of_wb (orc j1) iwb = iinit_of_wb (orc j2) iwb.
Proof. intros j1 j2 iwb. unfold iinit_of_wb, s_pre. reflexivity. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** ** the walk to rt_zalloc: windowBits in s2 (`mv s2, a1`, no branch on it) *)
Definition ii2_at_zalloc_wb (iwb S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 (wz S) (wz 0) (wz 1) (wz 7176) a3 a4 a5 a6 a7
                  (wz iwb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCALLOC) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ rw_cells psegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])
    /\ munch [(lo, bv_unsigned sp); (S, S + 112)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma iinit2_to_zalloc_wb : forall (iwb S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  bv_unsigned sp <= S -> S + 112 < 2^63 ->
  mem_inv psegs m ->
  evt psegs (ii2_at_zalloc_wb iwb S lo ni ai ti no ao to p1 p2 jstate jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz iwb) (wz A_ZVERSION) (wz ZS_SIZEOF) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATEINIT2_) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS SPS S63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold Z_INFLATEINIT2_, A_ZVERSION, ZS_SIZEOF. carve_frame 32%nat STK.
  (* [li a4,-6; beqz version; li a5,112; bne size; lbu version[0]; li a3,'1'; bne; beqz strm] *)
  zs. zs. br_false. zs. zs. br_false. do 2 zs. zs. br_false. zs. br_false.
  (* [ld zalloc; sd msg = 0; bnez zalloc] *)
  do 2 zs. zs. br_true.
  (* [the frame; mv s2,a1; ld zfree; bnez zfree] *)
  do 7 zs. zs. br_true.
  (* [mv s1,a0; ld opaque; 7176; li a1,1; jalr zalloc] *)
  do 6 zs.
  apply evt_done. unfold ii2_at_zalloc_wb. do 13 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** ** rt_zalloc's return to inflateInit2_'s return at [iwb]: Z_iinit.ii_block_post14 at [iwb] *)
Definition ii_block_post14_wb (iwb S A lo : Z) (ni ai no ao : Z) (p1 p2 jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                                           C4 (wz 0); CB 4 (firstn 4 (skipn 4 jrest)); C8 (wz (Z.land (ir2_wrap iwb) 1));
                                                           CB 8 (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest))))])
    /\ rw_cells psegs m' A (ireset14_post_wb iwb S A)
    /\ rw_cells psegs m' (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)]
    /\ rw_cells psegs m' (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))]
    /\ rw_cells psegs m' (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))]
    /\ rw_cells psegs m' (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))].

(** a branch of the windowBits decode: [HC] lists the values of iwb on this path; the side that none of them takes is
    closed *)
Local Ltac wb_values HC := repeat match type of HC with _ \/ _ => destruct HC as [HC | HC] end; subst.
Local Ltac wb_br HC :=
  let K := fresh "K" in if_cases K;
  first [exfalso; clear - HC K; wb_values HC; vm_compute in K; discriminate K | clear K].

Lemma iinit2_block14_wb : forall (iwb S A lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest junk : list byte)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1 s2 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  iwb_w5 iwb ->
  firstn 8 (skipn 8 jrest) = le8 (wz 0) ->   (* [N7] the stream's adler is 0 on entry (run_init's memset) *)
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 128 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  rw_cells psegs m A [CB (Z.to_nat 7176) junk] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < A -> A + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (ii_block_post14_wb iwb S A lo ni ai no ao p1 p2 jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 (wz S) (wz A) a1 a2 a3 a4 a5 a6 a7 (wz iwb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_II2_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HB HAD FR STK LO1 LO2 ZS WJ SPS S63 A0 A1 MI.
  assert (HAD' : firstn 8 (skipn 4 (skipn 4 jrest)) = le8 (wz 0)) by (rewrite skipn_skipn; exact HAD).
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  (* [the strm's last 24 bytes: data_type (inflateReset stores it), its pad, adler, reserved] *)
  apply (rw_cells_split_CB psegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 jstate; C8 (wz (symaddr Symbols.Plain.s_rt_zalloc)); C8 (wz (symaddr Symbols.Plain.s_rt_zfree)); C8 (wz 0)]
           24 jrest [] [4; 4; 8; 8]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  (* [the fresh block: its first 8 bytes (strm goes there) and the 7168 the memset clears] *)
  assert (LJ : length junk = Z.to_nat 7176) by exact (proj1 (proj1 (proj1 WJ))).
  assert (WJ' : rw_cells psegs m A [CB (length junk) junk]) by (rewrite LJ; exact WJ).
  pose proof (cb_subZ m A junk 8 7168 WJ' ltac:(lia) ltac:(lia) ltac:(rewrite LJ; lia)) as C8r.
  pose proof (cb_subZ m A junk 0 8 WJ' ltac:(lia) ltac:(lia) ltac:(rewrite LJ; lia)) as C8l. rewrite Z.add_0_r in C8l. change (Z.to_nat 8) with 8%nat in C8l.
  clear WJ WJ'.
  assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
  (* [beqz state; mv s0,a0; a0 = state + 8; a2 = 7 << 10; a1 = 0; jal memset] *)
  unfold PC_II2_RET. zs. br_false.
  do 6 zs.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.F_memset.memset_callZ with (D := A + 8) (C := 0) (N := 7168); [exact C8r| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
  change (0 mod 256) with 0 in POST.
  lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mz end.
  assert (POST' : rw_cells psegs mz (A + 8) [CB (length (repeat (Z_to_bv 8 0) (Z.to_nat 7168))) (repeat (Z_to_bv 8 0) (Z.to_nat 7168))])
    by (rewrite repeat_length; exact POST).
  pose proof (cb_subZ mz (A + 8) _ 0 160 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as HZ.
  pose proof (cb_subZ mz (A + 8) _ 160 640 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZL0.
  pose proof (cb_subZ mz (A + 8) _ 800 576 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZW0.
  pose proof (cb_subZ mz (A + 8) _ 1376 5776 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZC0.
  pose proof (cb_subZ mz (A + 8) _ 7152 16 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZT.
  clear POST POST'.
  rewrite Z.add_0_r in HZ.
  replace (A + 8 + 160) with (A + 168) in ZL0 by lia. replace (A + 8 + 800) with (A + 808) in ZW0 by lia.
  replace (A + 8 + 1376) with (A + 1384) in ZC0 by lia. replace (A + 8 + 7152) with (A + 7160) in ZT by lia.
  assert (HZ8 : rw_cells psegs mz (A + 8) hz_tail2).
  { eapply rw_cells_recast; [exact HZ| unfold hz_tail2; cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  assert (ZL : rw_cells psegs mz (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))]).
  { eapply rw_cells_recast; [exact ZL0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZW : rw_cells psegs mz (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))]).
  { eapply rw_cells_recast; [exact ZW0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZC : rw_cells psegs mz (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))]).
  { eapply rw_cells_recast; [exact ZC0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (GT : rw_cells psegs mz (A + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)]).
  { eapply rw_cells_recast; [exact ZT| cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  clear HZ ZL0 ZW0 ZC0 ZT.
  unfold hz_tail2 in HZ8.
  (* [mv a2,s1; strm->state = state; mode HEAD; ld zalloc / zfree; state->strm = strm; state->mode; li a0,-2;
      beqz zalloc] *)
  do 9 zs. zs. br_false.
  (* the windowBits decode, one walk for each of its three paths: all come to the four stores, with wrap in a4 and
     wbits in a1 *)
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ ?mm _) =>
    apply (evt_cut psegs (fun ms => exists u5 u6 : word,
      ms = MS (bvmap_set (Z_to_bv 5 16) u6 (bvmap_set (Z_to_bv 5 15) u5 (bvmap_set (Z_to_bv 5 14) (wz (ir2_wrap iwb))
                 (bvmap_set (Z_to_bv 5 11) (wz (ir2_wb iwb)) R)))) F
              (wz (symaddr (Symbols.Plain.s_inflateInit2_ + 0x124)%Z)) fc None mm (seg_rom psegs))) end.
  { pose proof (iwb_w5_cases iwb HB) as HC. clear - HC. destruct HC as [[HC|HC]|HC].
    - (* 0 / 16 / 32: [mv a1,s2; bltz; li a5,48; srliw; bgeu 48; and 15; wrap; a5 = wbits - 8; li a6,8; bltu 8; j;
         bnez wbits], no branch taken *)
      do 2 zs; wb_br HC; do 3 zs; wb_br HC; do 5 zs; wb_br HC; do 2 zs; wb_br HC;
        wb_values HC; apply evt_done; do 2 eexists; reflexivity.
    - (* raw: [bltz] taken, [li -15; bltu a1,-15] not, [li 0; negw; addi -8; li 8; bltu] taken *)
      do 2 zs; wb_br HC; do 2 zs; wb_br HC; do 5 zs; wb_br HC;
        wb_values HC; apply evt_done; do 2 eexists; reflexivity.
    - (* 9..15 / 25..31 / 41..47: as in the first case, but the last [bltu] is taken *)
      do 2 zs; wb_br HC; do 3 zs; wb_br HC; do 5 zs; wb_br HC;
        wb_values HC; apply evt_done; do 2 eexists; reflexivity. }
  intros ms' (u5 & u6 & ->).
  (* [wrap, reqwrap, reqbits, wbits] *)
  do 4 zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (GA : rw_cells psegs mm A (ireset14_pre_wb iwb S)) end;
  [ unfold ireset14_pre_wb;
    lazymatch goal with |- rw_cells _ _ _ (?c :: ?tl) => change (c :: tl) with ([c] ++ tl) end;
    apply rw_cells_app; split; [exact C8l|]; cbn [cells_size csize]; replace (A + Z.of_nat (8 + 0)) with (A + 8) by lia;
    eapply rw_cells_recast; [exact HZ8| cbn [cells_wf cell_wf]; repeat split|
      generalize (wz (ir2_wrap iwb)) (wz (ir2_wb iwb)); intros; reflexivity]
  | ];
  clear C8l HZ8;
  (* [mv a0,a2; jal inflateReset] *)
  do 2 zs;
  eapply evt_cut;
  [ eapply (ireset14_spec_wb iwb S A lo ni ai ti no ao to p1 p2 (firstn 4 jrest) (firstn 4 (skipn 4 jrest))
              (firstn 8 (skipn 4 (skipn 4 jrest))) (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest)))));
      [exact HB| intros _; exact HAD'| rewrite E32; exact STK| rewrite E32; lia| exact LO2
      | unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS| exact GA| exact GT
      | rewrite E32; lia| exact S63| exact A0| exact A1| eassumption]
  | ];
  intros ms' PO; unfold ireset14_post_st_wb in PO;
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                  -> & MUc & WMc & MIc & STK' & ZS' & GA' & GT');
  rewrite E32 in *; clear ZS GA GT STK;
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc end; clear MUc WMc;
  rewrite (ret_pc_even (symaddr (Symbols.Plain.s_inflateInit2_ + 0x13c)%Z)) by first [lia | reflexivity];
  (* [beqz a0 (Z_OK: taken); li a4,0; j; the frame's loads; mv a0,a4; ret] *)
  zs; br_true; do 2 zs; do 5 zs;
  release_frame FR STK' (bv_unsigned sp);
  do 2 zs;
  apply evt_done; unfold ii_block_post14_wb; do 15 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK'|];
  split; [exact ZS'|]; split; [exact GA'|]; split; [exact GT'|]; split; [exact ZL|]; split; [exact ZW| exact ZC].
Qed.

(** ** the fresh state's fields at [iwb]: Z_iinit's IST14 with the band's wrap / wbits (kept symbolic) *)
Local Ltac ired14 := cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler icset_data_type icset_msg irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret wset_s wset_c wset_r].

Local Ltac iinit_red_wb :=
  unfold iinit_of_wb, ireset_s, s_pre, is_of_oracle, lay_ref;
  cbn [lay_mode lay_last lay_wrap lay_havedict lay_flags lay_dmax lay_check lay_total lay_head lay_wbits lay_wsize lay_whave lay_wnext lay_window lay_hold lay_bits
       lay_length lay_offset lay_extra lay_lencode lay_distcode lay_lenbits lay_distbits lay_ncode lay_nlen lay_ndist lay_have lay_next lay_lens lay_work lay_codes
       lay_sane lay_back lay_was il_S il_As il_Aw il_NI il_NO win_addr cp_addr];
  ired14.

Section IST14W.
Variables (m : mem) (S A NI NO iwb : Z) (junk : list byte).
Hypothesis HZ : forall k, 8 <= Z.of_nat k < 7176 -> nth k junk (Z_to_bv 8 0) = Z_to_bv 8 0.

Lemma iist14w_A : rw_cells psegs m A (ireset14_post_wb iwb S A) -> isA m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros GA. unfold ireset14_post_wb in GA.
  apply (cells_split8_0 m A [C8 (wz S); C8 (wz 16180); C4 (wz (ir2_wrap iwb)); C4 (wz (ir2_wrap iwb)); C8 (wz (-4294967296)); C4 (wz 32768); C4 (wz 0);
                            C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz (ir2_wb iwb)); C4 (wz (ir2_wb iwb))]) in GA. cbn [app] in GA.
  unfold isA. eapply rw_cells_recast; [exact GA| |].
    + unfold isA_cells. cbn [cells_wf cell_wf]. repeat split.
    + unfold isA_cells. iinit_red_wb. cbn [win_addr cp_addr il_As il_Aw].
      rewrite ?(izero32 junk HZ), ?(izero64 junk HZ) by lia.
      rewrite ?init_u16_z0, ?init_u32_z0, ?init_u64_z0.
      cbn [cells_bytes cbytes]. unfold HEAD. rewrite le8_mode_last, le8_hd_flags.
      rewrite <- !app_assoc. rewrite !Z.mul_0_r, !Z.add_0_r. reflexivity.
Qed.

Lemma iist14w_T : rw_cells psegs m (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)] ->
  isT m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros GT. exists (le4 (wz 0)). eapply rw_cells_recast; [exact GT| |].
    + unfold isT_cells. cbn [cells_wf cell_wf]. repeat split; try apply length_le4.
    + unfold isT_cells. iinit_red_wb. rewrite ?(izero32 junk HZ) by lia. rewrite ?init_u16_z0, ?init_u32_z0, ?init_u64_z0.
      cbn [cells_bytes cbytes]. rewrite le8_sane_back.
      rewrite <- !app_assoc. reflexivity.
Qed.

Lemma iist14w_lens : rw_cells psegs m (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))] ->
  ilens m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros ZL. unfold ilens, u16arr. iinit_red_wb. apply u8arr_of_rw_cells in ZL.
    rewrite (av16_zero _ 320) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init;
                                  first [apply (izero16 junk HZ); lia | apply init_u16_z0]).
    exact ZL.
Qed.

Lemma iist14w_work : rw_cells psegs m (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))] ->
  iwork m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros ZW. unfold iwork, u16arr. iinit_red_wb. apply u8arr_of_rw_cells in ZW.
    rewrite (av16_zero _ 288) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init;
                                  first [apply (izero16 junk HZ); lia | apply init_u16_z0]).
    exact ZW.
Qed.

Lemma iist14w_codes : rw_cells psegs m (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))] ->
  icodes m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros ZC. unfold icodes, u32arr. iinit_red_wb. apply u8arr_of_rw_cells in ZC. destruct ZC as [ZB ZW']. split.
    + rewrite (av32_zero _ 1444) by (try lia; intros i Hi; unfold iarr_u32_of; rewrite arr_get_init;
                                     first [apply (izero32 junk HZ); lia | apply init_u32_z0]).
      exact ZB.
    + lazymatch goal with |- context [length (av32 ?a ?n)] =>
        replace (4 * Z.of_nat (length (av32 a n)))
          with (Z.of_nat (length (repeat (Z_to_bv 8 0) (Z.to_nat 5776)))) by (rewrite av32_length, repeat_length; lia) end.
      exact ZW'.
Qed.

Lemma iist14w_win : iwin m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof. unfold iwin. iinit_red_wb. exact I. Qed.

Lemma iist14w_arrs : iarrs (iinit_of_wb (orc junk) iwb).
Proof.
  unfold iarrs. iinit_red_wb. unfold iarr_u16_of, iarr_u32_of. rewrite !arr_len_init. repeat split; try reflexivity.
  intros NE. exfalso. apply NE. reflexivity.
Qed.

Lemma iist14w_lay : blk_ok A 7176 -> ilay_ok (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof. intros BOK. unfold ilay_ok. iinit_red_wb. split; [exact BOK|]. intros NE. exfalso. apply NE. reflexivity. Qed.
End IST14W.

Lemma iinit_IST14_wb : forall m S A NI NO iwb (junk : list byte),
  (forall k, 8 <= Z.of_nat k < 7176 -> nth k junk (Z_to_bv 8 0) = Z_to_bv 8 0) ->
  rw_cells psegs m A (ireset14_post_wb iwb S A) ->
  rw_cells psegs m (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)] ->
  rw_cells psegs m (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))] ->
  rw_cells psegs m (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))] ->
  rw_cells psegs m (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))] ->
  blk_ok A 7176 ->
  IST m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros m S A NI NO iwb junk HZ GA GT ZL ZW ZC BOK.
  constructor;
    first [ eapply iist14w_A; eassumption | eapply iist14w_T; eassumption | eapply iist14w_lens; eassumption
          | eapply iist14w_work; eassumption | eapply iist14w_codes; eassumption | eapply iist14w_win
          | eapply iist14w_arrs | eapply iist14w_lay; eassumption ].
Qed.

(** ** the statement: inflateInit2_(strm, iwb, version, 112) on a stream run_init set up, at W5N's band *)
Definition iinitW_post (iwb : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : zgptr * list Z) (s' : PState) : machine_state -> Prop :=
  let '((p, A), j) := r in
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (junk : list byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ j = map bv_unsigned junk /\ length junk = 7176%nat
    /\ lx_post_env m m' s s' (iblocks None 0 p A) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ rw_cells psegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
    /\ IREPq m' (Z_irep.mkIL S A 0 0 0) (iinit_of_wb (orc junk) iwb) (iz_z (zi_init_wb iwb))
    /\ IREL (iinit_of_wb (orc junk) iwb) (zi_init_wb iwb) /\ ATY (iinit_of_wb (orc junk) iwb) /\ PATIq (iinit_of_wb (orc junk) iwb).

Definition inflateInit2_stmtW : Prop :=
  forall (iwb : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  iwb_w5 iwb ->
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  firstn 8 (skipn 8 jrest) = le8 (wz 0) ->   (* [N7] strm->adler (offset 96) is 0 on entry: run_init's memset (raw keeps it) *)
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz iwb -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM psegs iinit_progR s
        (iinitW_post iwb ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEINIT2_) fc None m (seg_rom psegs)).

Section INIT2W.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Local Notation rtz_allocH := (rtz_alloc MALLOC HBR HFRAME).

  Theorem inflateInit2_proofW : inflateInit2_stmtW.
  Proof.
    unfold inflateInit2_stmtW. intros until canary. intros HB ENV ZS HAD SIF LOSP SP16 FRM0 -> -> -> ->.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & STK & LOC & LOG & ERR & TP & MI).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. unfold Z_INFLATEINIT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    pose proof alloc_ceiling_range as CR.
    eapply implM_evt; [exact (iinit2_to_zalloc_wb iwb S lo ni ai ti no ao to p1 p2 jmsg jstate jrest ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                               STK ltac:(lia) ltac:(lia) ZS SF1 ltac:(lia) MI)|].
    intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & ZS1 & MU1 & WM1 & MI1).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (wz (bv_unsigned sp + -32)) tp B lo errv canary).
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m m1 s [] LB sp (wz (bv_unsigned sp + -32)) tp B lo errv canary HFRAME ENV MU1 WM1 MI1);
        [rewrite E32; exact STK1| rewrite E32; lia| |].
      - constructor; [|constructor; [|constructor]]; unfold rclient_write_ok; cbn [fst snd]; left; lia.
      - intros a Ha. cbn [outside]. repeat split; lia. }
    (* the state: rt_zalloc(opaque, 1, 7176) *)
    unfold iinit_progR.
    eapply (rtz_allocH _ _ (wz PC_II2_RET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (wz S) (wz 0) (wz 1) (wz 7176) a3' a4' a5' a6' a7'
              (wz iwb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 s [] LB 1 7176 lo B errv canary);
      [ exact ENV1 | rewrite E32; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros p A junk st' m2 errv2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ENV2 HPR EFA ESO RBR WJ.
    change (rtz_n 1 7176) with 7176 in ENV2, RBR, WJ.
    rewrite E32 in HPR. cbn [app] in HPR.
    pose proof ENV2 as (HP2 & _ & _ & _ & _ & AUX2 & _ & _ & STK2 & _ & _ & ERR2 & _ & MI2). rewrite E32 in STK2.
    cbv beta.
    assert (LJ : length junk = 7176%nat).
    { pose proof WJ as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [WF _]. exact WF. }
    eapply implM_pick with (bs := map bv_unsigned junk).
    rewrite (fit_id 7176 (map bv_unsigned junk)) by (rewrite length_map; exact LJ).
    apply implM_ret.
    replace (ret_pc (wz PC_II2_RET)) with (wz PC_II2_RET) by (symmetry; apply ret_pc_even; [unfold PC_II2_RET; lia| reflexivity]).
    assert (AGC : forall A0 n, bv_unsigned sp + -32 <= A0 -> 0 <= n -> A0 + n <= 2^64 -> Z_dview.agree_on A0 (A0 + n) m1 m2).
    { intros A0 n H1 H2 H3 a Ha. apply HPR; [lia|]. left. lia. }
    apply (Z_dview.rw_cells_agree m1 m2) in FR; [|apply AGC; cbn [cells_size csize Nat.add]; lia].
    apply (Z_dview.rw_cells_agree m1 m2) in ZS1; [|apply AGC; unfold zs_pub; cbn [app cells_size csize Nat.add]; lia].
    assert (BLB : forall b, In b LB -> blk_addr b + blk_size b <= lo /\ 0 < blk_addr b).
    { intros b Hb. pose proof (HBR _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    assert (PRES1 : lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m1).
    { apply (lx_pres_of_munch LB (bv_unsigned sp) _ [(lo, bv_unsigned sp); (S, S + 112)] m m1 MU1 WM1).
      intros a (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX. cbn [outside].
      destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb)|]; repeat split; lia. }
    assert (PRES2 : lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m1 m2).
    { apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR| lia| auto]. }
    destruct RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
    assert (BOK : blk_ok A 7176) by (unfold blk_ok; repeat split; try assumption; lia).
    assert (A1 : A + 7176 <= lo) by lia.
    assert (SEPB : forall b, In b LB -> blk_addr b + blk_size b <= A \/ A + 7176 <= blk_addr b).
    { intros b Hb. pose proof (heap_sep st' [(p, A, 7176)] LB m2 (p, A, 7176) b HND HBD HP2 (or_introl eq_refl) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
    assert (LJ' : length junk = Z.to_nat 7176) by (rewrite LJ; reflexivity).
    (* inflateInit2_ at [iwb]: the memset, the windowBits decode, inflateReset (iinit2_block14_wb) *)
    eapply evt_mono; [exact (iinit2_block14_wb iwb S A lo ni ai ti no ao to p1 p2 jstate jrest junk ra sp gp tp u0 u1 u2 s0 b1 b2 b3 b4 b5 b6 b7
                                s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 s1 s2 F fc m2 HB HAD FR STK2 ltac:(lia) ltac:(lia) ZS1 WJ SF1 ltac:(lia) RB1 A1 MI2)|].
    clear WJ.
    intros ms' (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m' & -> & MU' & WM' & MI' & STK' & ZS' & GA' & GT' & ZL & ZW & ZC).
    (* the fresh state is read at jkz = the block's first 8 junk bytes followed by zeros; the model's state is the
       same at every junk *)
    remember (sub junk (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 7168)) as jkz eqn:Ejkz.
    assert (HZz : forall k, 8 <= Z.of_nat k < 7176 -> nth k jkz (Z_to_bv 8 0) = Z_to_bv 8 0).
    { intros k Hk. subst jkz. rewrite app_nth2.
      - apply nth_repeat.
      - rewrite sub_length; [lia| rewrite LJ'; lia]. }
    pose proof (iinit_IST14_wb m' S A 0 0 iwb jkz HZz GA' GT' ZL ZW ZC BOK) as HIST.
    rewrite (iinit_of_wb_orc_any jkz junk iwb) in HIST.
    apply rw_cells_app in ZS'. destruct ZS' as [ZPUB ZPRIV]. unfold zs_pub in ZPRIV. cbn [cells_size csize Nat.add] in ZPRIV.
    unfold iinitW_post. cbv beta iota. exists v0, v1, v2, (wz 0), c1, c2, c3, c4, c5, c6, c7, v3, v4, v5, v6, F, fc, m', junk.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact LJ|].
    change (Zlib_iface.iblocks None 0 p A) with [(p, A, 7176)].
    split; [|split; [|split; [|split]]].
    + unfold lx_post_env. split.
      { exists errv2. eapply (lx_env_munch _ m2 m' st' [(p, A, 7176)] LB (wz (bv_unsigned sp + -32)) sp tp B lo errv2 canary HFRAME ENV2 MU' WM' MI' STK'); [lia| |].
        - constructor; [|constructor; [|constructor; [|constructor]]]; unfold rclient_write_ok; cbn [fst snd].
          + left; lia.
          + left; lia.
          + right; right. exists (p, A, 7176). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia.
        - intros a Ha. cbn [outside]. repeat split; lia. }
      split; [exact FRM0|]. split; [|split; assumption].
      eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_trans; [exact PRES2|].
      apply (lx_pres_of_munch LB (bv_unsigned sp) _ _ m2 m' MU' WM').
      intros a (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX. cbn [outside].
      destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb); pose proof (SEPB _ Hb)|]; repeat split; lia.
    + unfold wint, Z_OK. reflexivity.
    + exact ZPUB.
    + destruct (zi_init_wb_z iwb HB) as (EMSG & EADL & _ & _).
      split; [|exact HIST].
      (* [1.4: inflateReset stores data_type = 0; its pad and reserved stay the strm's junk] *)
      pose proof (proj1 (proj1 ZPRIV)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & _ & _ & _ & _ & L1 & _ & L2 & _).
      destruct (le8_of_bytes (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest))))) as (zrs & _ & Ers); [exact L2|].
      exists (wz 0), (firstn 4 (skipn 4 jrest)), (wz zrs). cbn [il_S].
      eapply rw_cells_recast; [exact ZPRIV| |].
      * unfold izs_priv_cells. cbn [cells_wf cell_wf]. repeat split. exact L1.
      * unfold izs_priv_cells. cbn [cells_bytes cbytes il_As iz_z zi_init_wb]. rewrite EMSG, EADL. change (imsg_ptr MSG_NULL) with 0.
        rewrite Ers. reflexivity.
    + split; [apply IREL_init_wb; apply iwb_w5_bad; exact HB|]. split.
      { unfold ATY. iinit_red_wb. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
      (* PATIq0 at each windowBits of the band: wrap 0 / 5 / 6 / 7, wbits 9..15, or the header window 0 *)
      left; unfold PATIq0. w5_cases HB iwb; iinit_red_wb;
        (split; [first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]|]);
        (split; [first [left; vm_compute; split; discriminate
                       | right; split; [intros HZ; vm_compute in HZ; discriminate HZ|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
                         left; split; reflexivity]|]);
        (split; [reflexivity|]);
        (split; [right; split; [reflexivity| left; reflexivity]|]); (split; [unfold HEAD, FLAGS, HCRC; lia|]);
        (split; [left; reflexivity|]); (split; [left; reflexivity|]);
        intros i Hi; unfold arr_make in Hi; rewrite arr_len_init in Hi; lia.
  Qed.
End INIT2W.
End WithCeiling0.
