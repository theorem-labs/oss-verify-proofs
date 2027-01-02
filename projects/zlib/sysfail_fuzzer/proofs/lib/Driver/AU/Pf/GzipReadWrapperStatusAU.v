(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsKNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipReadFieldsAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module F := GzipReadFrameAU.
Module Leaf := GzRdOpsNrLeafPfAU.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Local Notation ev := (ExecF.evtF psegsAUS).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.

Local Lemma distinct x y : -2^31<=x<2^31 -> -2^31<=y<2^31 -> x<>y -> bv_eqb (wz x) (wz y)=false.
Proof.
  intros xr yr neq. destruct (bv_eqb (wz x) (wz y)) eqn:same;[|reflexivity].
  unfold bv_eqb in same. apply Z.eqb_eq in same. assert (w:wz x=wz y) by (apply bv_eq;exact same).
  apply (f_equal (@bv_signed 64)) in w. rewrite !Shadow.signed_lit_small64 in w by lia. contradiction.
Qed.

Section Status.
Variables (R:ExecF.footprint) (m:word->option byte) (fr:bvmap 5 word) (fc:bv 32)
  (ra sp gp tp t0 t1 t2 s0 s1 dest len a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (p:Z).
Local Notation regs z1 z2 z3 z4 z5 z6 := (mkR ra sp gp tp t0 t1 t2 s0 z1 (wz p) dest len z3 a4
                 z4 a6 a7 z2 s3 (wz SHB) z5 z6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
Local Notation at_pc off rs := (MS rs fr (pc off) fc None m (seg_rom psegsAUS)).

Definition destination err again have :=
  if ((err=?(-5)) || (err=?0) || negb (again=?0) || negb (have=?0))%bool then 196 else 432.
Lemma inspect err again have :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz again)] ->
  rw_cells psegsAUS m p [C4 (wz have)] -> -2^31<=err<2^31 -> -2^31<=again<2^31 -> 0<=have<2^31 ->
  ev R (fun ms=>exists v3, ms=at_pc (destination err again have) (regs (wz (p+120)) (wz (p+76)) v3 (wz (-5))
               (wz (shadow_of (p+120))) s6))
       (at_pc 108 (regs s1 s2 a3 a5 s5 s6)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG ER AGAIN HAVE err_small again_small have_small.
  GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  do 3 zstep. GzWKitAU.vsh p 120 SV ESV. GzWKitAU.shz_rd SZ 15. zstep. zstep. if_false.
  zstep. rewrite sx32_small by lia. zstep. zstep. unfold destination.
  destruct (Z.eqb_spec err (-5)) as [->|not_buf].
  { zstep. if_true. apply evtF_done. eexists;reflexivity. }
  zstep. rewrite (distinct err (-5)) by lia. cbv iota.
  destruct (Z.eqb_spec err 0) as [->|serious].
  { zstep. if_true. apply evtF_done. eexists;reflexivity. }
  zstep. rewrite (distinct err 0) by lia. cbv iota.
  do 2 zstep. GzWKitAU.vsh p 76 SV ESV. GzWKitAU.shz_rd SZ 9. zstep. zstep. if_false.
  zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eqb_spec again 0) as [->|retry].
  2:{ rewrite (distinct again 0) by lia. apply evtF_done. eexists;reflexivity. }
  change (bv_eqb (wz 0) (wz 0)) with true. cbn [negb]. do 2 zstep. replace (Z.shiftr p 3+SHB) with SV by (unfold id in ESV;lia).
  GzipReadFieldsAU.first_shadow SZ SV. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eqb_spec have 0) as [->|pending].
  - if_true. apply evtF_done. eexists;reflexivity.
  - rewrite (distinct have 0) by lia. apply evtF_done. eexists;reflexivity.
Qed.

Lemma buffered err have :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS m p [C4 (wz have)] -> -2^31<=err<2^31 -> 0<have<2^31 ->
  ev R (fun ms=>exists v3, ms=at_pc 196 (regs (wz (p+120)) (wz (p+76)) v3 (wz (-5))
               (wz (shadow_of (p+120))) s6))
       (at_pc 108 (regs s1 s2 a3 a5 s5 s6)).
Proof.
  intros block fp image er no_retry hv err_ok have_ok.
  pose proof (inspect err 0 have block fp image er no_retry hv err_ok ltac:(lia) ltac:(lia)) as checked.
  assert (next:destination err 0 have=196).
  { unfold destination. rewrite (proj2 (Z.eqb_neq have 0) ltac:(lia)). cbn [negb].
    now rewrite Bool.orb_true_r. }
  now rewrite next in checked.
Qed.

Lemma call :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m (p+76) [C4 (wz 0)] -> 0<=bv_signed len ->
  ev R (fun ms=>exists v3,
     ms=MS (mkR (pc 268) sp gp tp t0 t1 t2 s0 (wz (p+120)) (wz p) dest len v3 a4
          (wz (-5)) a6 a7 (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76)))
          s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_read) fc None m (seg_rom psegsAUS))
    (at_pc 196 (regs (wz (p+120)) (wz (p+76)) a3 (wz (-5)) (wz (shadow_of (p+120))) s6)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG AGAIN size.
  GzipReadFieldsAU.gr_sv p AL SZ RV FPS. do 2 zstep. GzWKitAU.vsh p 76 SV ESV. GzWKitAU.shz_rd SZ 9.
  zstep. zstep. if_false. zstep. zstep. if_true.
  zstep. unfold bv_lts. change (bv_signed (wz 0)) with 0. rewrite (proj2 (Z.ltb_ge _ _) size).
  do 2 zstep. apply evtF_done. eexists;reflexivity.
Qed.
End Status.
