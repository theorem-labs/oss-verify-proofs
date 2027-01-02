(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [14] W5W at zlib 1.4 (pc-inflate           , the init pair;           s5): inflateInit2_ of the 1.4 UBSan
   round-trip image (RtImageU) at         at every windowBits of iwb_w5. RE-WALKED as this file's W5W/U/Zr_iinit
   (1.4, windowBits 15) at [iwb]: the U code keeps windowBits in s3 across ZALLOC(opaque, 1, 7176), clears the whole
   block (memset(state, 0, 7176)), checks the state's alignment ([U]), stores strm->state / state->strm / mode HEAD
   and calls inflateReset2(strm, windowBits) at        , which DECODES windowBits itself:        's W5W
   Zn_ireset2_wb.ireset2_spec_wb (the three decode paths are its). So this file needs no case split on the band in
   its walk (plain 1.4 decodes inline in inflateInit2_ and needs one: W5N/P/Zn_iinit_wb         ). The IST at [iwb]
   is W5N 1.4's IST14W section at the U image (ireset_post_wb = plain's ireset14_post_wb, cell for cell); the
   top-level composition is W5N 1.4's; PATIq keeps bk_ok ([U]). Edits marked [14]. *)
(** * W5U.U.Zn_iinit_wb - the U twin (UBSan round-trip image RtImageU) of plain live                     (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* W5N (                  , the iinit re-point,           s3, part A): inflateInit2_ on a harness stream at every
   windowBits the harness passes, from W5N/P/Zr_iinit.v (windowBits 15); the post is W5's inflateInit2 post at the state
   and stream inflateInit2 makes at [iwb] (iinit_of_wb / zi_init_wb, ZG/ZTaintI). NEW file. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
(* [14] W5U/U/Z_img is not imported (1.4: no GOT read) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Z_ireset2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_ireset2_wb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Z_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.F_memset.   (* [14] memset_callZ
  at         *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH
  ubsan_halts.Z.RefInflateSafeS3. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.ZG.RefInflateEqD
  ubsan_halts.ZG.RefInflateEqU ubsan_halts.ZG.RefInflateEqS. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.HarnessSmall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.UU_rt_cur.
Local Notation usegs := RtImageU.rtu_psegs.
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

(** [ZG] the band over the widened UWS
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zn_ireset2_wb.iwb_w5: zlib 0 / 9..15, gzip 16 /
  25..31, auto 32 / 41..47) *)
Ltac w5_cases H v :=
  let C := fresh "C" in pose proof (iwb_w5_cases _ H) as C;
  repeat match goal with
         | C : (_ \/ _) \/ _ |- _ => destruct C as [C | C]   (* [N4b] the header window 0's 0 / 16 / 32 come first *)
         | C : v = _ \/ _ |- _ => destruct C as [-> | C]
         end; try subst v.

Lemma iwb_w5_bad : forall iwb, iwb_w5 iwb -> ir2_bad iwb = false.
Proof. intros iwb H. w5_cases H iwb; reflexivity. Qed.

(** ** the model's state and stream after inflateInit2 at [iwb]: [ZG] pc-inflate's ZG/ZTaintI.iinit_of_wb / iz_wb /
    zi_init_wb (the same bodies as this file's r1 had) and its IREL_init_wb at every valid windowBits *)

Lemma zi_init_wb_z : forall iwb, iwb_w5 iwb ->   (* [ZG] adler = wrap & 1 (was 1 at the zlib band) *)
  zs_msg (iz_wb iwb) = MSG_NULL /\ zs_adler (iz_wb iwb) = Z.land (ir2_wrap iwb) 1 /\ zs_total_in (iz_wb iwb) = 0 /\ zs_total_out (iz_wb iwb) = 0.
Proof. intros iwb H. w5_cases H iwb; unfold iz_wb, ireset_z, z_pre; cbn; repeat split; reflexivity. Qed.

(* [14] 1.4: the model's s_pre zeroes the state (zmemzero) and never reads the allocator's bytes *)
Lemma iinit_of_wb_orc_any : forall (j1 j2 : list byte) iwb, iinit_of_wb (orc j1) iwb = iinit_of_wb (orc j2) iwb.
Proof. intros j1 j2 iwb. unfold iinit_of_wb, s_pre. reflexivity. Qed.

Local Ltac trap_false K :=
  if_cases K; zify_cond K;
  try (rewrite ?unsigned_lit in K by lia; rewrite ?UU_rt_cur.land7_mod8 in K by lia; exfalso; lia).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** ** [14] the walk to rt_zalloc: s0 = 7176, s2 = strm, s3 = windowBits (`mv s3, a1`, no branch on it) *)
Definition ii2_at_zalloc_wb (iwb S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' fj,
    ms' = MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz 7176) s1 (wz 0) (wz 1) (wz 7176) a3 a4 a5 a6 a7
                  (wz S) (wz iwb) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCALLOC) fc None m' (seg_rom usegs)
    /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk usegs m' lo (bv_unsigned sp + -48)
    /\ rw_cells usegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])
    /\ munch [(lo, bv_unsigned sp); (S, S + 112)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

Lemma iinit2_to_zalloc_wb : forall (iwb S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> 0x40000 <= lo ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> S mod 8 = 0 ->   (* [U] the stream alignment trap *)
  mem_inv usegs m ->
  evt usegs (ii2_at_zalloc_wb iwb S lo ni ai ti no ao to p1 p2 jstate jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz iwb) (wz A_ZVERSION) (wz ZS_SIZEOF) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATEINIT2_) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros STK LO1 LO2 ZS SPS S63 S8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold Z_INFLATEINIT2_, A_ZVERSION, ZS_SIZEOF. carve_frame 48%nat STK.
  (* [14] add sp,-48; sd ra / s0 / s1 / s2 / s3 *)
  do 6 zs.
  (* [14] li s0,-6; beqz version; li a4,112; bne size; lbu version[0]; li a3,'1'; bne; beqz strm *)
  zs. zs. br_false. zs. zs. br_false. zs. zs. zs. br_false. zs. br_false.
  (* [U] the stream alignment trap: and a2,a0,7; bnez *)
  zs. zs. trap_false KS.
  (* [14] ld zalloc; sd msg = 0; beqz zalloc *)
  zs. zs. zs. br_false.
  (* [14] mv s3,a1 (windowBits); ld zfree; beqz zfree *)
  zs. zs. zs. br_false.
  (* [14] mv s2,a0; ld opaque; lui a1,2; addw s0 = 7176; li a1,1; mv a2,s0; jalr zalloc *)
  do 7 zs.
  apply evt_done. unfold ii2_at_zalloc_wb. do 14 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** ** [14] rt_zalloc's return to inflateInit2_'s return at [iwb]:        's W5W Z_iinit.ii_block_post14 at [iwb]
    (inflateReset2 leaves the stream's adler at wrap & 1) *)
Definition ii_block_post14_wb (iwb S A lo : Z) (ni ai no ao : Z) (p1 p2 jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                                           C4 (wz 0); CB 4 (firstn 4 (skipn 4 jrest)); C8 (wz (Z.land (ir2_wrap iwb) 1));
                                                           CB 8 (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest))))])
    /\ rw_cells usegs m' A (ireset_post_wb iwb S A)
    /\ rw_cells usegs m' (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)]
    /\ rw_cells usegs m' (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))]
    /\ rw_cells usegs m' (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))]
    /\ rw_cells usegs m' (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))].

Lemma iinit2_block14_wb : forall (iwb S A lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest junk fj : list byte)
    (ra sp gp tp t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 s2 s3 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  iwb_w5 iwb ->
  firstn 8 (skipn 8 jrest) = le8 (wz 0) ->   (* [N7] the stream's adler is 0 on entry (run_init's memset) *)
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 128 -> 0x40000 <= lo ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  rw_cells usegs m A [CB (Z.to_nat 7176) junk] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < A -> A + 7176 <= lo ->
  mem_inv usegs m ->
  S mod 8 = 0 -> A mod 16 = 0 ->   (* [U] the trap here and U ireset2_spec_wb *)
  evt usegs (ii_block_post14_wb iwb S A lo ni ai no ao p1 p2 jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz 7176) x9 (wz A) a1 a2 a3 a4 a5 a6 a7 (wz S) (wz iwb) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_II2_RET) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros HB HAD FR STK LO1 LO2 ZS WJ SPS S63 A0 A1 MI SM AM.
  assert (HAD' : firstn 8 (skipn 4 (skipn 4 jrest)) = le8 (wz 0)) by (rewrite skipn_skipn; exact HAD).
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS.
  (* [the strm's last 24 bytes: data_type (inflateReset stores it), its pad, adler, reserved] *)
  apply (rw_cells_split_CB usegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)]
           24 jrest [] [4; 4; 8; 8]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  assert (E48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  assert (AL : Z.land A 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  (* [14]                  (A <> 0) *)
  unfold PC_II2_RET. zs. br_false.
  (* [14] mv s1,a0; li a1,0; mv a2,s0; jal memset: memset(A, 0, 7176) *)
  do 4 zs.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.F_memset.memset_callZ with (D := A) (C := 0) (N := 7176);
                     [exact WJ| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
  change (0 mod 256) with 0 in POST.
  lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mz end.
  assert (POST' : rw_cells usegs mz A [CB (length (repeat (Z_to_bv 8 0) (Z.to_nat 7176))) (repeat (Z_to_bv 8 0) (Z.to_nat 7176))])
    by (rewrite repeat_length; exact POST).
  pose proof (cb_subZ mz A _ 0 8 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as H0.
  pose proof (cb_subZ mz A _ 8 160 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as HZ.
  pose proof (cb_subZ mz A _ 168 640 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZL0.
  pose proof (cb_subZ mz A _ 808 576 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZW0.
  pose proof (cb_subZ mz A _ 1384 5776 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZC0.
  pose proof (cb_subZ mz A _ 7160 16 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZT.
  clear POST POST'.
  rewrite Z.add_0_r in H0.
  assert (H08 : rw_cells usegs mz A [C8 (wz 0)]).
  { eapply rw_cells_recast; [exact H0| cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  assert (HZ8 : rw_cells usegs mz (A + 8) hz_tail).
  { eapply rw_cells_recast; [exact HZ| unfold hz_tail; cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  assert (ZL : rw_cells usegs mz (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))]).
  { eapply rw_cells_recast; [exact ZL0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZW : rw_cells usegs mz (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))]).
  { eapply rw_cells_recast; [exact ZW0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZC : rw_cells usegs mz (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))]).
  { eapply rw_cells_recast; [exact ZC0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (GT : rw_cells usegs mz (A + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)]).
  { eapply rw_cells_recast; [exact ZT| cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  clear H0 HZ ZL0 ZW0 ZC0 ZT.
  unfold hz_tail in HZ8.
  (* [14]                                    ->state; bnez a2 (UBSan: the state is aligned) *)
  do 3 zs. rewrite AL. br_false.
  (* [14] mv a0,s2; mv a1,s3; lui / add a2 = HEAD; sd strm -> state->strm; sw HEAD -> mode; jal inflateReset2 *)
  do 7 zs.
  (* [14] the head as inflateReset2 reads it: strm, HEAD, every other byte 0 *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (GA : rw_cells usegs mm A (ireset_pre S)) end.
  { unfold ireset_pre.
    lazymatch goal with |- rw_cells _ _ _ (?c :: ?tl) => change (c :: tl) with ([c] ++ tl) end.
    apply rw_cells_app. split; [exact H08|]. cbn [cells_size csize]. replace (A + Z.of_nat (8 + 0)) with (A + 8) by lia.
    eapply rw_cells_recast; [exact HZ8| cbn [cells_wf cell_wf]; repeat split|
      vm_compute; repeat (apply f_equal2; [apply bv_eq; reflexivity|]); reflexivity]. }
  clear H08 HZ8.
  eapply evt_cut.
  { eapply (ireset2_spec_wb iwb S A lo ni ai ti no ao to p1 p2 (firstn 4 jrest) (firstn 4 (skipn 4 jrest))
              (firstn 8 (skipn 4 (skipn 4 jrest))) (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest)))));
      [exact HB| intros _; exact HAD'| rewrite E48; exact STK| rewrite E48; lia| exact LO2
      | unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS| exact GA| exact GT
      | rewrite E48; lia| exact S63| exact A0| exact A1| assumption| exact SM| exact AM]. }
  intros ms' PO. unfold ireset2_post_wb in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & ZS' & GA' & GT').
  rewrite E48 in *. clear ZS GA GT STK.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m' MUc WMc end. clear MUc WMc.
  (* [14] inflateReset2 returns to        ; beqz a0 (Z_OK) ->                           ; 5 ld; add sp; ret *)
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_inflateInit2_ + 0xb0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_inflateInit2_ + 0xb0)%Z)) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  zs. br_true. zs. do 6 zs.
  release_frame FR STK' (bv_unsigned sp).
  do 2 zs.
  apply evt_done. unfold ii_block_post14_wb. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK'|].
  split; [exact ZS'|]. split; [exact GA'|]. split; [exact GT'|]. split; [exact ZL|]. split; [exact ZW| exact ZC].
Qed.

(** ** [14] the fresh state's fields at [iwb]: W5N 1.4's IST14W at the U image, with the band's wrap / wbits (kept
    symbolic) *)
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

Lemma iist14w_A : rw_cells usegs m A (ireset_post_wb iwb S A) -> isA m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros GA. unfold ireset_post_wb in GA.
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

Lemma iist14w_T : rw_cells usegs m (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)] ->
  isT m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros GT. exists (le4 (wz 0)). eapply rw_cells_recast; [exact GT| |].
    + unfold isT_cells. cbn [cells_wf cell_wf]. repeat split; try apply length_le4.
    + unfold isT_cells. iinit_red_wb. rewrite ?(izero32 junk HZ) by lia. rewrite ?init_u16_z0, ?init_u32_z0, ?init_u64_z0.
      cbn [cells_bytes cbytes]. rewrite le8_sane_back.
      rewrite <- !app_assoc. reflexivity.
Qed.

Lemma iist14w_lens : rw_cells usegs m (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))] ->
  ilens m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros ZL. unfold ilens, u16arr. iinit_red_wb. apply u8arr_of_rw_cells in ZL.
    rewrite (av16_zero _ 320) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init;
                                  first [apply (izero16 junk HZ); lia | apply init_u16_z0]).
    exact ZL.
Qed.

Lemma iist14w_work : rw_cells usegs m (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))] ->
  iwork m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros ZW. unfold iwork, u16arr. iinit_red_wb. apply u8arr_of_rw_cells in ZW.
    rewrite (av16_zero _ 288) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init;
                                  first [apply (izero16 junk HZ); lia | apply init_u16_z0]).
    exact ZW.
Qed.

Lemma iist14w_codes : rw_cells usegs m (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))] ->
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
  rw_cells usegs m A (ireset_post_wb iwb S A) ->
  rw_cells usegs m (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)] ->
  rw_cells usegs m (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))] ->
  rw_cells usegs m (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))] ->
  rw_cells usegs m (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))] ->
  blk_ok A 7176 ->
  IST m (Z_irep.mkIL S A 0 NI NO) (iinit_of_wb (orc junk) iwb).
Proof.
  intros m S A NI NO iwb junk HZ GA GT ZL ZW ZC BOK.
  constructor;
    first [ eapply iist14w_A; eassumption | eapply iist14w_T; eassumption | eapply iist14w_lens; eassumption
          | eapply iist14w_work; eassumption | eapply iist14w_codes; eassumption | eapply iist14w_win
          | eapply iist14w_arrs | eapply iist14w_lay; eassumption ].
Qed.

(** ** the statement: inflateInit2_(strm, iwb, version, 112) on a stream run_init set up, at the zlib band *)
Definition iinitW_post (iwb : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : zgptr * list Z) (s' : PState) : machine_state -> Prop :=
  let '((p, A), j) := r in
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (junk : list byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ j = map bv_unsigned junk /\ length junk = 7176%nat
    /\ lx_post_env m m' s s' (iblocks None 0 p A) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
    /\ IREPq m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.mkIL S A 0 0 0) (iinit_of_wb (orc junk) iwb) (iz_z (zi_init_wb iwb))
    /\ IREL (iinit_of_wb (orc junk) iwb) (zi_init_wb iwb) /\ ATY (iinit_of_wb (orc junk) iwb) /\ PATIq (iinit_of_wb (orc junk) iwb).

Definition inflateInit2_stmtW : Prop :=
  forall (iwb : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  iwb_w5 iwb ->   (* [ZG] was iwb_zl *)
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  firstn 8 (skipn 8 jrest) = le8 (wz 0) ->   (* [N7] strm->adler (offset 96) is 0 on entry: run_init's memset (raw keeps it) *)
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz iwb -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM usegs iinit_progR s
        (iinitW_post iwb ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEINIT2_) fc None m (seg_rom usegs)).

Section INIT2W.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Local Notation rtz_allocH := (rtz_alloc MALLOC HBR HFRAME).

  Theorem inflateInit2_proofW : inflateInit2_stmtW.
  Proof using All.
    unfold inflateInit2_stmtW. intros until canary. intros HB ENV ZS HAD SIF LOSP SP16 FRM0 -> -> -> ->.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & STK & LOC & LOG & ERR & TP & MI).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. unfold Z_INFLATEINIT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    pose proof alloc_ceiling_range as CR.
    eapply implM_evt; [exact (iinit2_to_zalloc_wb iwb S lo ni ai ti no ao to p1 p2 jmsg jstate jrest ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                               STK ltac:(lia) ltac:(lia) ZS SF1 ltac:(lia) SF3 MI)|].
    intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & fj & -> & FR & STK1 & ZS1 & MU1 & WM1 & MI1).
    assert (E48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (wz (bv_unsigned sp + -48)) tp B lo errv canary).
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m m1 s [] LB sp (wz (bv_unsigned sp + -48)) tp B lo errv canary HFRAME ENV MU1 WM1 MI1);
        [rewrite E48; exact STK1| rewrite E48; lia| |].
      - constructor; [|constructor; [|constructor]]; unfold rclient_write_ok; cbn [fst snd]; left; lia.
      - intros a Ha. cbn [outside]. repeat split; lia. }
    (* the state: rt_zalloc(opaque, 1, 7176) *)
    unfold iinit_progR.
    eapply (rtz_allocH _ _ (wz PC_II2_RET) (wz (bv_unsigned sp + -48)) gp tp t0' t1' t2' (wz 7176) s1 (wz 0) (wz 1) (wz 7176) a3' a4' a5' a6' a7'
              (wz S) (wz iwb) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 s [] LB 1 7176 lo B errv canary);
      [ exact ENV1 | rewrite E48; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros p A junk st' m2 errv2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ENV2 HPR EFA ESO RBR WJ.
    change (rtz_n 1 7176) with 7176 in ENV2, RBR, WJ.
    rewrite E48 in HPR. cbn [app] in HPR.
    pose proof ENV2 as (HP2 & _ & _ & _ & _ & AUX2 & _ & _ & STK2 & _ & _ & ERR2 & _ & MI2). rewrite E48 in STK2.
    cbv beta.
    assert (LJ : length junk = 7176%nat).
    { pose proof WJ as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [WF _]. exact WF. }
    eapply implM_pick with (bs := map bv_unsigned junk).
    rewrite (fit_id 7176 (map bv_unsigned junk)) by (rewrite length_map; exact LJ).
    apply implM_ret.
    replace (ret_pc (wz PC_II2_RET)) with (wz PC_II2_RET) by (symmetry; apply ret_pc_even; [unfold PC_II2_RET; lia| reflexivity]).
    assert (AGC : forall A0 n, bv_unsigned sp + -48 <= A0 -> 0 <= n -> A0 + n <= 2^64 -> W5U.U.Z_dview.agree_on A0 (A0 + n) m1 m2).
    { intros A0 n H1 H2 H3 a Ha. apply HPR; [lia|]. left. lia. }
    apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in FR; [|apply AGC; cbn [cells_size csize Nat.add]; lia].
    apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in ZS1; [|apply AGC; unfold zs_pub; cbn [app cells_size csize Nat.add]; lia].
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
    (* [14] inflateInit2_ at [iwb]: the memset, inflateReset2 (it decodes windowBits) (iinit2_block14_wb) *)
    eapply evt_mono; [exact (iinit2_block14_wb iwb S A lo ni ai ti no ao to p1 p2 jstate jrest junk fj ra sp gp tp u0 u1 u2 s1 b1 b2 b3 b4 b5 b6 b7
                                s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 s0 s1 s2 s3 F fc m2 HB HAD FR STK2 ltac:(lia) ltac:(lia) ZS1 WJ SF1 ltac:(lia) RB1 A1 MI2 SF3 RB2)|].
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
      { exists errv2. eapply (lx_env_munch _ m2 m' st' [(p, A, 7176)] LB (wz (bv_unsigned sp + -48)) sp tp B lo errv2 canary HFRAME ENV2 MU' WM' MI' STK'); [lia| |].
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
      (* [U] PATIq = (PATIq0 \/ PATIqh) /\ bk_ok: PATIq0 at each windowBits of the band (wrap 0 / 5 / 6 / 7, wbits
         9..15, or the header window 0); the initial back is -1 *)
      unfold PATIq. split; [left|]; [|unfold bk_ok; w5_cases HB iwb; iinit_red_wb; pose proof (bkmax_range HEAD); lia].
      unfold PATIq0. w5_cases HB iwb; iinit_red_wb;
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
