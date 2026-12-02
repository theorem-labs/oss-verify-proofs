(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA LayoutA ShadowA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA kill_stmtSA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ShadowKitA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA GzipNoteA FileReadOutputA BufferSourceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A30_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FileReadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pc ofs := (addr! (AddrAS.f_dsl_step + ofs)) (only parsing).
Local Notation P := AddrAS.d_sc_file.
Local Notation cap := (Z.of_N DslZlibS.FILE_GET_MAX).
Local Ltac closed := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity|vm_compute;discriminate].
Section Print.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (m:mem) (c:vmc) (sv:list word).
 Variables (p z kind:Z) (bs:list Z) (t0 t1 t2 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 #[local] Abbreviation gp := (wz (ac_gp F)).
 #[local] Abbreviation Q ret := (FileReadOutputA.post F FB R d s m sv bs ret (wz kind) (wz P) (wz (zlength bs)) (wz p) s9 s10 s11).
 #[local] Abbreviation state ret a1 a2 a3 x14 target := (MS (arm_regsSA F FB (wz kind) (wz ret) gp (wz RATP_A) t0 t1 t2
   (wz (V_A F)) a1 a2 a3 x14 a5 a6 a7 (wz P) (wz (zlength bs)) (wz p) s9 s10 s11 t3 t4 t5 t6) FR (wz target) fc None m (seg_rom psegsAS)).
 Hypotheses (OK:actx_okA F) (ESP:ac_sp F=sp+SA_DS_FRAME) (BK:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024)) (len:List.length sv=13%nat)
  (FPA:fpA F R) (MC:MemInvAc lr hp AI G R d s m c) (df:exists lo mid,dframeA F FB lo mid sv m) (fk:dfkA FB m)
  (DI:dinv d) (out:d_out_bytes d+239<2^63) (BL:0<=zlength bs<=cap) (data:bytes_at psegsAS m P (to_bytes bs)) (FC:frm0 fc).
 Local Lemma stack : ac_sp G-ARM_STACK_A+A_nsiteS.NOTE_STACK_A<=sp /\ sp<=ac_sp G-32 /\ sp mod 16=0 /\ 0<=sp<=2^64.
 Proof.
  pose proof OK as (A32 & low & dep & sab & ab & _). pose proof (@ATOP_lo rc).
  change (ac_sp F-ARM_STACK_A+A_nsiteS.NOTE_STACK_A<=sp /\ sp<=ac_sp F-32 /\ sp mod 16=0 /\ 0<=sp<=2^64).
  unfold ARM_STACK_A,A_nsiteS.NOTE_STACK_A,SA_DS_FRAME in *. Z.div_mod_to_equations;lia.
 Qed.
 Theorem note (PB:-2^31<=p<2^31) (ZB:0<=z<2^64) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (FileReadModel.note30SA p z d) s (Q (pc 0x36ac))
    (state (pc 0x36ac) (wz AddrAS.d___str__82) (wz p) (wz z) a4 AddrAS.f_dsl_note).
 Proof.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK) as (SITE & F0 & F3 & _).
  destruct stack as (DEP & TOP & S16 & SLOB).
  pose proof (SU_A30_note.fget30_line_len p z) as LL.
  assert (FMT:GzipNoteA.format_ok AddrAS.d___str__82 SU_A30_note.ZF_fget30) by (vm_compute;reflexivity).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSA. eapply (CoreCallsA.note_call G R d s m c SU_A30_note.ZF_fget30 (SU_A30_note.fget30_line p z) (SU_A30_note.fget30_args p z) AddrAS.d___str__82 sp []).
    - exact SITE.
    - exact FPA.
    - exact MC.
    - exact F0.
    - exact F3.
    - exact DEP.
    - change (sp+0<=ac_sp G-32);lia.
    - exact S16.
    - apply bytes_at_nil;exact SLOB.
    - exact FMT.
    - exact (SU_A30_note.fget30_args_static p z a4 a5 a6 a7 PB ZB).
    - exact (SU_A30_note.fget30_renders_args p z PB ZB).
    - apply SU_A30_note.fget30_fp_calls_args.
    - exact LL.
    - apply SU_A30_note.fget30_line_bytes.
    - exact out.
    - exact FC. }
  intros [u d'] sy R' ms' (grow & raw).
  eapply FileReadOutputA.finish with (c:=c) (line:=SU_A30_note.fget30_line p z);first [exact raw|apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact FPA|exact len|exact df|exact fk|exact DI|exact out|exact BL|exact data|exact grow|lia].
 Qed.
 Theorem report (B8:Forall (fun b=>0<=b<256) bs) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (FileReadModel.report30SA bs d) s (Q (pc 0x36c8))
   (state (pc 0x36c8) (wz AddrAS.d___str__83) (wz 0) (wz P) (wz (zlength bs)) AddrAS.f_dsl_report).
 Proof.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK) as (SITE & F0 & F3 & _).
  destruct stack as (DEP & TOP & S16 & SLOB).
  destruct (FileReadOutputA.report_bounds30SA G sp (zlength bs) SITE BL) as (bound & place).
  destruct (FileReadOutputA.file_ranges30SA G R _ FPA BL) as (rn & sh).
  assert (gl:glob_shzSA m) by (destruct MC as (la & lb & er & opened);unfold MemInvAo in opened;tauto).
  assert (clean:0<zlength bs -> shz psegsAS m P (zlength bs)).
  { intros H;exact (proj1 (BufferSourceA.geometry true G R m (zlength bs) ltac:(change (0<zlength bs<=65536);change cap with 16384 in BL;lia) FPA gl)). }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSA. eapply (CoreCallsA.report_call G R d s m c (DslBytes.s "  bytes"%string) bs AddrAS.d___str__83 P 0 sp);
    [exact SITE|exact FPA|exact MC|exact F0|exact F3|exact DEP|exact TOP|exact S16|vm_compute;reflexivity
    |exact SU_A30_note.rep30_len|lia|exact B8|exact data|reflexivity|lia|exact bound|exact place|exact (fun _=>rn)|exact (fun _=>sh)|exact clean|exact out|exact FC]. }
  intros [u d'] sy R' ms' (grow & raw).
  assert (L: 0<=zlength (firstn 239 (DslState.report_line (DslBytes.s "  bytes"%string) 0 bs))<=239) by (unfold zlength;rewrite length_firstn;lia).
  eapply FileReadOutputA.finish with (c:=c) (line:=firstn 239 (DslState.report_line (DslBytes.s "  bytes"%string) 0 bs));try solve [exact raw|apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact FPA|exact len|exact df|exact fk|exact DI|exact out|exact BL|exact data|exact grow|lia].
  all:first [exact (proj2 L)|exact (proj1 L)].
 Qed.
End Print.
