(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Pf Require Import P_A00_line.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.Ops Require Op0_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A00_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma info_line_r2_lenA : forall slen, 1 <= zlength (Op0_r2.info_line_r2 slen) <= 239.
Proof.
  intros slen. pose proof (PA_model.udecZ_length (compressBound_m slen)) as L2.
  unfold Op0_r2.info_line_r2, zlength. rewrite !length_app.
  generalize dependent (udecZ (compressBound_m slen)). intros u L2.
  repeat match goal with
         | |- context [@length Z ?x] =>
             tryif is_var x then fail else (let n := eval vm_compute in (@length Z x) in change (@length Z x) with n)
         end.
  lia.
Qed.
Lemma info_line_r2_bytesA : forall slen, Forall (fun ch => 0 <= ch < 256) (Op0_r2.info_line_r2 slen).
Proof.
  intros slen. unfold Op0_r2.info_line_r2.
  repeat first [apply bytes_ok_app| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil].
  all: vm_compute; repeat (apply Forall_cons; [split; [discriminate| reflexivity]|]); apply Forall_nil.
Qed.
Lemma cbm_rangeA0 : forall n, 0 <= compressBound_m n < 2^64.
Proof.
  intros n. unfold compressBound_m, wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Section SA0Note.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt librep hp AI.

  Lemma sa0_noteA : forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (U : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
      (znote psa_so set_so_psa (Op0_r2.info_line_r2 (U mod 2^20)) d) s
      (fun r s' RNG' ms' =>
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L (arm_ctxA F FB)) RNG RNG'
         /\ A_nsiteS.note_postA librep hp AI (arm_ctxA F FB) d c (Op0_r2.info_line_r2 (U mod 2^20)) m (ac_s1 F)
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz SA0_FMT)
               (wz zlibCompileFlags_m) (wz (compressBound_m (U mod 2^20))) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Proof using NOTE.
    intros until x31. intros AOK ESP FBK FP MC OB FC.
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK FBK) as (AOKs & SMF0 & SMF3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    assert (FLR : 0 <= zlibCompileFlags_m < 2^32) by (unfold zlibCompileFlags_m; lia).
    pose proof (cbm_rangeA0 (U mod 2^20)) as CBR.
    assert (BVU : forall x, 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x).
    { intros x Hx. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. }
    eapply (NOTE (arm_ctxA F FB) RNG d s m c ZF_info_r2 (Op0_r2.info_line_r2 (U mod 2^20))
              [PA_lu zlibCompileFlags_m; PA_lu (compressBound_m (U mod 2^20))] SA0_FMT (ac_s1 F) []).
    - exact AOKs.
    - exact FP.
    - exact MC.
    - exact SMF0.
    - exact SMF3.
    - cbn [arm_ctxA push_fkA ac_sp]. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A, SAU_DS_FRAME in *. lia.
    - change (zlength (@nil word)) with 0. cbn [arm_ctxA push_fkA ac_sp]. unfold SAU_DS_FRAME in *. lia.
    - clear - A32 ESP. unfold SAU_DS_FRAME in *. Z.div_mod_to_equations. lia.
    - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
    - vm_compute; reflexivity.
    - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app].
      split; [split; [lia| apply BVU; lia]|].
      split; [split; [exact CBR| apply BVU; exact CBR]| exact I].
    - unfold Op0_r2.info_line_r2, nl. apply zline_info_r2; [exact FLR| exact CBR].
    - vm_compute; reflexivity.
    - apply info_line_r2_lenA.
    - apply info_line_r2_bytesA.
    - exact OB.
    - exact FC.
  Qed.
End SA0Note.
