(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pc off := (wz (AddrAS.f_gzfread+off)).

Module Native := GzRdOpsNrLeafPfA.
Local Ltac false_branch :=
  lazymatch goal with |- context [if ?test then _ else _]=>replace test with false by (vm_compute;reflexivity) end.
Local Ltac true_branch :=
  lazymatch goal with |- context [if ?test then _ else _]=>replace test with true by (vm_compute;reflexivity) end.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadBufferEnterA.
Local Notation saved := GzipFreadBufferEnterA.saved.
Local Notation enter_domain := GzipFreadBufferEnterA.enter_domain.
Section Leaf.
Context {rc:runConstT}.
Theorem resume R (Q:machine_state->Prop) fr fc m (dest size items p:Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dest) (wz size) (wz items) (wz p) a4 a5 a6 a7
    (wz dest) (wz size) (wz items) (wz p) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0xf4) fc None m (seg_rom image)) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz dest) (wz size) (wz items) (wz p)
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0xe4) fc None m (seg_rom image)).
Proof. intros imagefp next. do 4 zstep. now apply evtF_done. Qed.
Theorem route R (Q:machine_state->Prop) fr fc m (p size items err:Z)
    (ra sp gp tp t0 t1 t2 dest a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
  0<p -> gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+120) [C4 (wz err)] ->
  -2^31<=err<2^31 -> 0<size<2^64 -> 0<=items<2^64 -> 2^64<=size*items ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  ((err=0 \/ err=(-5)) -> Q (MS (mkR (pc 0x130) sp gp tp t0 t1 t2 (wz (p+120)) (wz (shadow_of (p+120))) (wz p)
       (wz (-2)) (wz AddrAS.d_gzread____str__1) (wz p) (wz 1) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz AddrAS.f_gz_error) fc None m (seg_rom image))) ->
  (err<>0 -> err<>(-5) -> Q (MS (mkR ra sp gp tp t0 t1 t2 (wz (p+120)) (wz (shadow_of (p+120))) (wz err)
       (wz (-5)) (wz items) (wz p) (wz 1) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (pc 0x158) fc None m (seg_rom image))) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 (wz (p+120)) (wz (shadow_of (p+120))) dest (wz size) (wz items) (wz p)
       a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0xf4) fc None m (seg_rom image)).
Proof.
  intros pos (al & sz & rv) (fp & fps) cell er sw iw high imagefp report serious. gz_blk_open p pos al sz rv fps.
  set (sv:=Z.shiftr p 3+SHB) in *. assert (esv:id (sv=Z.shiftr p 3+SHB)) by reflexivity;clearbody sv.
  assert (shadow_id:shadow_of (p+120)=sv+15) by (unfold shadow_of;vsh p 120 sv esv;reflexivity).
  rewrite shadow_id in *. assert (hi:0<Z.shiftr (size*items) 64<2^64).
  { rewrite Z.shiftr_div_pow2 by lia. split;[assert (1<=size*items/2^64) by (apply Z.div_le_lower_bound;lia);lia|apply Z.div_lt_upper_bound;nia]. }
  zstep. brF_f nz. do 2 zstep.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite (proj2 (Z.ltb_lt 0 _) (proj1 hi)). zstep. false_branch.
  shz_rd sz 15. do 2 zstep. false_branch. zstep. rewrite sx32_small by lia.
  zstep. destruct (Z.eq_dec err 0) as [->|nz0].
  - true_branch. do 5 zstep. apply evtF_done. apply report;auto.
  - pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 0 er ltac:(lia) nz0) as test. rewrite sx32_small in test by lia. rewrite test.
    do 2 zstep. destruct (Z.eq_dec err (-5)) as [->|np].
    + false_branch. do 5 zstep. apply evtF_done. apply report;auto.
    + pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err (-5) er ltac:(lia) np) as neg. rewrite sx32_small in neg by lia.
      rewrite neg. apply evtF_done. exact (serious nz0 np).
Qed.
Theorem leave R (Q:machine_state->Prop) fr fc m (sp lo:Z) (junk:list byte)
    (ra old0 old1 old2 old3 old4 old5 link gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
  mem_inv image m -> stk image m lo (sp-64) -> Native.nrl_geoA 64 sp lo -> Native.nrl_fpA R 64 sp ->
  rw_cells image m (sp-64) (saved ra old0 old1 old2 old3 old4 old5 junk) ->
  Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 old0 old1 (wz 0) a1 a2 a3 a4 a5 a6 a7 old2 old3 old4 old5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom image)) ->
  evtF image R Q (MS (mkR link (wz (sp-64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0x158) fc None m (seg_rom image)).
Proof.
  intros mi ST (low & aligned & high & floor & img) (imagefp & stackfp) FR next. unfold GzipFreadBufferEnterA.saved in FR.
  assert (lo_range:0<=lo) by (destruct ST;assumption). do 9 zstep;release_frame FR ST sp;zstep.
  replace (sp-64+64) with sp by lia. now apply evtF_done.
Qed.
Theorem after_report R (Q:machine_state->Prop) fr fc m
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (pc 0x158) fc None m (seg_rom image)) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (pc 0x130) fc None m (seg_rom image)).
Proof. intros imagefp next. zstep. now apply evtF_done. Qed.
End Leaf.
