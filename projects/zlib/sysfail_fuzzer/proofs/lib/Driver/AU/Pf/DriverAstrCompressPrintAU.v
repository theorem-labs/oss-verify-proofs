(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressLiveAU DriverAstrCompressOutputReturnAU DriverAstrDictionaryNativeAU DriverAstrUncompressBuffersAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith Strings.String List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells MState Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ArmLocalKitSA ArmFrameKitSA ASpPresSAU AFpZoneSAU A_hinsPfA ArmNoteRetSA A_nsiteS DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressBuffersAU DictionaryRegionA BufferSourceAU DriverAstrCompressLiveAU CompressCallerAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_zlines12.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A1_tailA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryNativeAU DriverAstrCompressOutputReturnAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Live := DriverAstrCompressLiveAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.
Module N := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation ok := (Z_to_bv 8 0).
Module Caller := CompressCallerAU.
Module Out := DriverAstrCompressOutputReturnAU.
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Printing.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma stack F : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  ac_sp F-ARM_STACK_A+N.NOTE_STACK_A<=ac_s1 F /\ ac_s1 F<=ac_sp F-32 /\ ac_s1 F mod 16=0 /\ 0<=ac_s1 F<=2^64.
Proof.
  intros (a32 & lo & floor & band & ceil & _) top. pose proof (@ATOP_lo rc).
  unfold SAU_DS_FRAME,ARM_STACK_A,N.NOTE_STACK_A in *. Z.div_mod_to_equations;lia.
Qed.
Definition note_line (error:bool) val count :=
  if error then A1_modelA.a1A_line2 val count else A1_modelA.a1A_line1 val count.
Definition format (error:bool) := if error then AddrAUS.d___str__42 else AddrAUS.d___str__40.
Definition return_address (error:bool) := if error then Caller.result_test else Caller.returned_note.
Lemma note F fb R d0 d s m sv out written k (error:bool) val count
    t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> Live.output F fb R d s m sv written out -> Arm.room02 d0 k d ->
  0<=k<=33 -> -2^31<=val<2^31 -> 0<=count<2^64 -> frm0 fc ->
  impl R (znote psa_so set_so_psa (note_line error val count) d) s
    (fun r sx Rx ms => exists v, Live.resume F fb d0 R m (k+1) (return_address error) v s6 s7 s8 s9 s10 s11
      (fun R' dx st mx => Live.output F fb R' dx st mx sv written out) (snd r) sx Rx ms)
    (MS (arm_regsSAU F fb (wz (fb+320)) (wz (return_address error)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
      (wz (format error)) (wz val) (wz count) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom segs)).
Proof.
  intros context output oldroom ticks signed ucount round.
  pose proof context as (ctx & top & fake & _). pose proof output as ((_ & _ & c & slot) & _).
  pose proof slot as (fp & inv & _). pose proof (stack F ctx top) as (depth & floor & align & range).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F fb ctx fake) as (site & free0 & free3 & _).
  pose proof (Out.room k d0 d ltac:(lia) oldroom) as (_ & space).
  assert (line : 1<=zlength (note_line error val count)<=239 /\ Forall (fun ch=>0<=ch<256) (note_line error val count)).
  { destruct error;[apply A1_tailA.a1_line2_okA|apply A1_tailA.a1_line1_okA]. }
  destruct line as [lb bytes].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrDictionaryNativeAU.note (arm_ctxA F fb) R d s m c
      (if error then ZF_rc else ZF_compress_lvl) (note_line error val count) [PA_i val;PA_lu count] (format error) (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|change (ac_s1 F+0<=ac_sp F-32);lia|exact align|
       apply bytes_at_nil;exact range|destruct error;DriverAstrDictionaryNativeAU.format fp inv| | |destruct error;vm_compute;reflexivity|exact lb|exact bytes|exact space|exact round].
    - cbn [N.args_staticA app]. split;[apply SU_A15_lib.arg_i_ofSU;exact signed|]. split;[|exact I].
      split;[exact ucount|rewrite unsigned_lit by lia;reflexivity].
    - destruct error;[unfold note_line,A1_modelA.a1A_line2;apply Printf_zlines12.zline_rc_dlen|
                      unfold note_line,A1_modelA.a1A_line1;apply Printf_zlines12.zline_compress];lia. }
  intros r sx Rx ms (grow & msg).
  eapply (Out.after resv F fb R d0 d s m c sv out written k (return_address error) s6 s7 s8 s9 s10 s11 (note_line error val count) r sx Rx ms);
    [exact context|exact output|exact slot|exact oldroom|exact ticks|lia|destruct error;apply bv_eq;vm_compute;reflexivity|exact grow|exact msg].
Qed.
Lemma report F fb R d0 d s m sv out written dst t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> Live.output F fb R d s m sv written out -> Arm.room02 d0 33 d ->
  0<dst<2^64 -> rw_cells segs m AddrAUS.d_sc_out [C8 (wz dst)] -> frm0 fc ->
  impl R (Arm.mRP02 0 out d) s
    (fun r sx Rx ms => exists v, Live.resume F fb d0 R m 34 Caller.returned_report v s6 s7 s8 s9 s10 s11
      (fun R' dx st mx => Live.output F fb R' dx st mx sv written out) (snd r) sx Rx ms)
    (MS (arm_regsSAU F fb (wz (fb+320)) (wz Caller.returned_report) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz AddrAUS.d___str__41)
      (wz 0) (wz dst) (wz written) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom segs)).
Proof.
  intros context output oldroom dr cout round. pose proof context as (ctx & top & fake & _).
  pose proof output as ((_ & _ & c & slot) & p & pok & cp & payload & typed & used & write_len).
  pose proof (f_equal bv_unsigned (DriverAstrUncompressBuffersAU.pointer_agrees _ _ _ _ cp cout)) as same.
  rewrite !unsigned_lit in same by lia;subst p written. pose proof (proj2 write_len) as bl.
  pose proof slot as (fp & inv & _). pose proof (stack F ctx top) as (depth & floor & align & range).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F fb ctx fake) as (site & free0 & free3 & _).
  pose proof (Out.room 33 d0 d ltac:(lia) oldroom) as (_ & space).
  pose proof inv as (la & lbl & er & opened). pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  set (source:=Source.Output dst).
  pose proof (Source.find (arm_ctxA F fb) R s m la lbl source d (conj dr cout) scratch heap) as member.
  pose proof (Source.bounds (arm_ctxA F fb) R s m la lbl source heap member) as limits.
  change (0<=dst /\ dst+16384<=ATOP) in limits.
  assert (gs:glob_shzSAU m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  assert (regs:0<zlength out -> shz segs m dst (zlength out) /\ ExecF.rng R dst (zlength out) /\
    ExecF.rng R (shadow_of dst) (Z.of_nat (nshz dst (zlength out)))).
  { intro pos. destruct (Source.regions (arm_ctxA F fb) R s m la lbl source (zlength out) member heap fp gs (conj pos bl)) as (shz & win & reg & sh).
    split;[exact shz|]. split;[exact reg|]. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng R dst (zlength out)) in sh. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in sh.
    eapply ExecF.rng_sub';[exact sh|]. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,nshz,SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
  pose proof (@ATOP_hi rc). pose proof ctx as (_ & stackfloor & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrDictionaryNativeAU.report (arm_ctxA F fb) R d s m c (DslBytes.s "  out"%string) out AddrAUS.d___str__41 dst 0 (ac_s1 F));
    [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|exact floor|exact align|vm_compute;reflexivity|vm_compute;lia|lia|
     exact typed|exact payload|lia|lia|lia|left;change (dst+zlength out<=ac_lo F);lia|
     intros pos;exact (proj1 (proj2 (regs pos)))|intros pos;exact (proj2 (proj2 (regs pos)))|intros pos;exact (proj1 (regs pos))|exact space|exact round]. }
  intros r sx Rx ms (grow & msg).
  eapply (Out.after resv F fb R d0 d s m c sv out (zlength out) 33 Caller.returned_report
    s6 s7 s8 s9 s10 s11 (firstn 239 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.report_line (DslBytes.s "  out"%string) 0 out)) r sx Rx ms);
    [exact context|exact output|exact slot|exact oldroom|lia|unfold zlength;rewrite length_firstn;lia|
     apply bv_eq;vm_compute;reflexivity|exact grow|exact msg].
Qed.
End Printing.
