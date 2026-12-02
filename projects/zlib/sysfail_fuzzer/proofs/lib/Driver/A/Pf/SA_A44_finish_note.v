(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A44_note.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section Note44.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt librep hp AI.

  Lemma sa44_noteA : forall (F : actxA) (FB : Z) (RNG : ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (n f r e : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    0 <= n <= 2^15 -> 0 <= f <= 1 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 -> d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    ImplA.implMDA RNG (znote psa_so set_so_psa (SU_A44_note.gw44_line n f r e) d) s
      (fun res s' RNG' ms' => AFpZone.fpk (ac_L (arm_ctxA F FB)) RNG RNG'
        /\ A_nsiteS.note_postA librep hp AI (arm_ctxA F FB) d c (SU_A44_note.gw44_line n f r e) m (ac_s1 F)
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 res s' RNG' ms')
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz AddrAS.d___str__99)
               (wz n) (wz f) (wz r) (wz e) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
  Proof using NOTE.
    intros until x31. intros AOK ESP FBK FP MC NR F1 RR ER OB FC.
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK FBK) as (AOKs & SMF0 & SMF3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    eapply (NOTE (arm_ctxA F FB) RNG d s m c SU_A44_note.ZF_gz_write44 (SU_A44_note.gw44_line n f r e)
             (SU_A44_note.gw44_args n f r e) AddrAS.d___str__99 (ac_s1 F) []).
    - exact AOKs.
    - exact FP.
    - exact MC.
    - exact SMF0.
    - exact SMF3.
    - cbn [arm_ctxA push_fkA ac_sp]. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A, SA_DS_FRAME in *. lia.
    - change (zlength (@nil word)) with 0. cbn [arm_ctxA push_fkA ac_sp]. unfold SA_DS_FRAME in *. lia.
    - clear - A32 ESP. unfold SA_DS_FRAME in *. Z.div_mod_to_equations. lia.
    - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SA_DS_FRAME in *. lia.
    - vm_compute; reflexivity.
    - cbn [A_nsiteS.args_staticA SU_A44_note.gw44_args app].
      split; [apply SU_A44_note.arg_lu44; lia|].
      split; [apply SU_A44_note.arg_i44; lia|].
      split; [apply SU_A44_note.arg_i44; exact RR|].
      split; [apply SU_A44_note.arg_i44; exact ER|exact I].
    - apply SU_A44_note.gw44_renders; lia.
    - apply SU_A44_note.gw44_fp_calls.
    - apply SU_A44_note.gw44_line_len.
    - apply SU_A44_note.gw44_line_bytes.
    - exact OB.
    - exact FC.
  Qed.
End Note44.
