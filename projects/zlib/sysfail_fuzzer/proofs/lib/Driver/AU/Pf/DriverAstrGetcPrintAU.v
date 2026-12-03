(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrNoteAU DriverAstrRepAU.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst PropExec MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRouteAU DriverAstrHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A41_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ret := (AddrAUS.f_dsl_step+0x39a4).
Local Lemma literal : DriverAstrNoteAU.format_ok 0x236a0 SU_A41_note.ZF_gz_getc41.
Proof. vm_compute;reflexivity. Qed.

Section Output.
Context {rc:runConstT}.
Theorem line F FB R (d:DS) s m c sv bit val er eof p
  (t0 t1 t2 a6 a7 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_out_bytes d+239<2^63 -> frm0 fc -> 0<=bit<2 -> -2^31<=val<2^31 -> -2^31<=er<2^31 -> -2^31<=eof<2^31 ->
  impl R (DslZlibDS.znote psa_so set_so_psa (SU_A41_note.gc41_line (Z.to_N bit) val er eof) d) s
    (fun x s' R' ms=>DriverAstrNoteAU.post F FB R d s m sv ret (wz bit) (wz p) (wz val) (wz er) (wz (V_A F)) s10 s11 (snd x) s' R' ms)
    (MS (arm_regsSAU F FB (wz bit) (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0x236a0)
       (wz bit) (wz val) (wz er) (wz eof) a6 a7 (wz p) (wz val) (wz er) (wz (V_A F)) s10 s11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros ok base addr saves fp mem frame fake inv cursor space frm variant char_ok err_ok eof_ok.
  assert (choice:Z.to_N bit=0%N \/ Z.to_N bit=1%N) by lia.
  destruct (SU_A41_note.gc41_udec (Z.to_N bit) choice) as [size bytes].
  eapply DriverAstrNoteAU.note with (fmt:=SU_A41_note.ZF_gz_getc41) (args:=SU_A41_note.gc41_args (Z.to_N bit) val er eof);
    try solve [eassumption|exact literal|apply bv_eq;vm_compute;reflexivity
     |apply SU_A41_note.gc41_line_len;exact size|apply SU_A41_note.gc41_line_bytes;exact bytes|apply SU_A41_note.gc41_fp_calls_args
     |apply SU_A41_note.gc41_renders_args;lia].
  pose proof (SU_A41_note.gc41_args_static (Z.to_N bit) val er eof a6 a7 choice char_ok err_ok eof_ok) as args.
  rewrite Z2N.id in args by lia. exact args.
Qed.
End Output.
