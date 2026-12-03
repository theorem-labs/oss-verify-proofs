(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).

Section Read.
Context {rc:runConstT}.
Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (p fb:Z).
Local Notation regs r v0 v1 v2 v3 v4 v8 := (mkR r sp gp tp t0 t1 t2 s0 s1 v0 v1 v2 v3 a4 a5 a6 a7
  s2 (wz p) v4 (wz fb) (wz SHB) s7 v8 s9 s10 s11 t3 t4 t5 t6).
Local Notation ev ip rs := (evtF image R Q (MS rs F ip fc None m (seg_rom image))).
Local Notation reach off rs := (ev (pc off) rs).
Local Notation rs v0 v1 v2 v3 v4 v8 := (regs ra v0 v1 v2 v3 v4 v8).
Local Notation index := (wz (Z.shiftr p 3)).
Local Notation data_shadow := (wz (shadow_of p)).
Local Notation sr v0 v1 v2 v3 x := (rs v0 v1 v2 v3 s4 x).
Local Notation fetch := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
Local Ltac open_block pos al sz rv fps :=
  gz_blk_open p pos al sz rv fps;
  set (sv:=Z.shiftr p 3+SHB) in *; assert (esv:id (sv=Z.shiftr p 3+SHB)) by reflexivity; clearbody sv.

Lemma serious err again have :
  0<p -> gz_blkA m p -> gz_fpA R p ->
  rw_cells image m (p+120) [C4 (wz err)] ->
  rw_cells image m (p+76) [C4 (wz again)] -> rw_cells image m p [C4 (wz have)] ->
  -2^31<=err<2^31 -> err<>0 -> err<> -5 -> 0<=again<2^31 -> 0<=have<2^31 ->
  (again<>0 -> reach 0x184 (sr a0 (wz (p+76)) (wz again) (wz (-5)) index)) ->
  (again=0 -> have<>0 -> reach 0x184 (sr a0 (wz (p+76)) (wz have) (wz (-5)) index)) ->
  (again=0 -> have=0 -> reach 0x264 (sr a0 (wz (p+76)) (wz 0) (wz (-5)) index)) ->
  reach 0x12c (rs a0 a1 a2 a3 s4 s8).
Proof.
  intros pos (al & sz & rv) (fp & fps) error_cell retry_cell count_cell er ne0 ne5 ar hr again_case buffered rejected.
  open_block pos al sz rv fps. do 3 zstep. vsh p 120 sv esv. shz_rd sz 15.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia.
  do 4 zstep.
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err (-5) er ltac:(lia) ne5) as n5.
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 0 er ltac:(lia) ne0) as n0.
  rewrite sx32_small in n0,n5 by lia. rewrite n5. zstep. rewrite n0. do 2 zstep. vsh p 76 sv esv. shz_rd sz 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eq_dec again 0) as [->|retry].
  - if_false. zstep. unfold id in esv. rewrite <-esv. shz_rd sz 0. match goal with H:context [sv+0] |- _ => rewrite Z.add_0_r in H end.
    zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
    destruct (Z.eq_dec have 0) as [->|pending].
    + if_true. apply rejected;reflexivity.
    + brF_f no_byte. apply buffered;[reflexivity|exact pending].
  - brF_t active. apply again_case;exact retry.
Qed.
End Read.
