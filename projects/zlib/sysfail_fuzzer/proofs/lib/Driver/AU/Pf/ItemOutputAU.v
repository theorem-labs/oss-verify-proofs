(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A44_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU LiteralNoteAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A45_note.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis NOTE : LiteralNoteAU.note_site_literal librep hp AI.

  Lemma sa44_noteA : forall (F : actxA) (FB : Z) (RNG : ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (sz n f r e : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    0 <= sz < 17 -> 0 <= n <= 2^15 -> 0 <= f <= 1 -> 0 <= r < 2^64 -> -2^31 <= e < 2^31 -> d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    ImplA.implMDA RNG (znote psa_so set_so_psa (SU_A45_note.fw45_line sz n f r e) d) s
      (fun res s' RNG' ms' => AFpZone.fpk (ac_L (arm_ctxA F FB)) RNG RNG'
        /\ A_nsiteS.note_postA librep hp AI (arm_ctxA F FB) d c (SU_A45_note.fw45_line sz n f r e) m (ac_s1 F)
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 res s' RNG' ms')
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz AddrAUS.d___str__101)
               (wz sz) (wz n) (wz f) (wz r) (wz e) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Proof using NOTE.
    intros until x31. intros AOK ESP FBK FP MC SR NR F1 RR ER OB FC.
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK FBK) as (AOKs & SMF0 & SMF3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    eapply (NOTE (arm_ctxA F FB) RNG d s m c SU_A45_note.ZF_gz_fwrite45 (SU_A45_note.fw45_line sz n f r e)
             (SU_A45_note.fw45_args sz n f r e) AddrAUS.d___str__101 (ac_s1 F) []).
    - exact AOKs.
    - exact FP.
    - exact MC.
    - exact SMF0.
    - exact SMF3.
    - cbn [arm_ctxA push_fkA ac_sp]. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A, SAU_DS_FRAME in *. lia.
    - change (zlength (@nil word)) with 0. cbn [arm_ctxA push_fkA ac_sp]. unfold SAU_DS_FRAME in *. lia.
    - clear - A32 ESP. unfold SAU_DS_FRAME in *. Z.div_mod_to_equations. lia.
    - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
    - split;[|split;vm_compute;reflexivity].
      eapply LiteralDataAU.literal_checked; [vm_compute;reflexivity| | |].
      + destruct MC as (la & lb & er & M). unfold A_minvA.MemInvAo in M;tauto.
      + destruct MC as (la & lb & er & M). apply (fun H:glob_shzSAU m=>proj1 H). unfold A_minvA.MemInvAo in M;tauto.
      + exact (proj1 (proj2 (proj2 (proj2 FP)))).
    - cbn [A_nsiteS.args_staticA SU_A45_note.fw45_args app].
      split;[apply SU_A44_note.arg_lu44;lia|]. split;[apply SU_A44_note.arg_lu44;lia|].
      split;[apply SU_A44_note.arg_i44;lia|]. split;[apply SU_A44_note.arg_lu44;lia|].
      split;[apply SU_A44_note.arg_i44;lia|exact I].
    - apply SU_A45_note.fw45_renders; lia.
    - apply SU_A45_note.fw45_fp_calls.
    - apply SU_A45_note.fw45_line_len.
    - apply SU_A45_note.fw45_line_bytes.
    - exact OB.
    - exact FC.
  Qed.
End Note44.
