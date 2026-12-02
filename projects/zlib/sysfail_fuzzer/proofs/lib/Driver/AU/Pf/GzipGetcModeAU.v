(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation at_pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Lemma aligned_bits p : 0<=p -> p mod 8=0 -> Z.land p 7=0.
Proof. intros. replace 7 with (Z.ones 3) by reflexivity. now rewrite Z.land_ones by lia. Qed.

Section Mode.
Context {rc:runConstT}.
Variables (R : footprint) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word).
Local Notation at_state off ptr b1 b2 v4 := (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1))
  b1 b2 a3 a4 a5 a6 a7 s2 ptr v4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
  F (at_pc off) fc None m (seg_rom image)).

Lemma null : evtF image R Q (at_state 0x264 (wz 0) a1 a2 s4) ->
  evtF image R Q (at_state 0xfc (wz 0) a1 a2 s4).
Proof. intro finish. zstep. exact finish. Qed.

Lemma dispatch p mode : 0<p -> gz_blkA m p -> gz_fpA R p ->
  rw_cells image m (p+24) [C4 (wz mode)] -> 0<=mode<2^31 ->
  (mode=GZ_READ \/ mode=GZ_WRITE) ->
  (forall v4, mode=GZ_WRITE -> evtF image R Q (at_state 0x264 (wz p) (wz mode) (wz GZ_READ) v4)) ->
  (forall v4, mode=GZ_READ -> evtF image R Q (at_state 0x12c (wz p) (wz mode) (wz GZ_READ) v4)) ->
  evtF image R Q (at_state 0xfc (wz p) a1 a2 s4).
Proof.
  intros pos (AL & SZ & RV) (FP & FPS) CM range modes quit read.
  pose proof (nshz_248 p ltac:(lia) AL) as count. unfold shz0 in SZ.
  rewrite count in SZ,FPS. unfold shadow_of in SZ,FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (high: p+248<=2^47) by (unfold amem_rng,HIGHMEM_LO,SHB in RV;lia).
  assert (offset : Z.shiftr (p+24) 3=Z.shiftr p 3 + 3).
  { rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia. }
  set (sv:=Z.shiftr p 3 + SHB) in *. assert (ES : sv=Z.shiftr p 3+SHB) by reflexivity.
  assert (bound: 0<=sv /\ sv+31<2^47).
  { unfold sv,SHB; rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  clearbody sv.
  pose proof (u8ro_read image m sv _ 3 (Z_to_bv 8 0) (wa (sv+3)) SZ
    (ltac:(apply nth_error_repeat; cbn; lia)) ltac:(lia) eq_refl) as shadow.
  zstep. brF_f present. clear present. zstep. rewrite (aligned_bits p ltac:(lia) AL). zstep. brF_f alignment. clear alignment.
  do 3 zstep. rewrite offset. replace (Z.shiftr p 3+3+SHB) with (sv+3) by lia.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia.
  do 3 zstep. destruct modes as [-> | ->].
  - if_false. apply read;reflexivity.
  - if_true. apply quit;reflexivity.
Qed.
End Mode.
