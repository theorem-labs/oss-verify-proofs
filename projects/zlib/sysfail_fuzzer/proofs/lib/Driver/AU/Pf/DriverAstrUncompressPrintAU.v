(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryNativeAU DriverAstrUncompressBuffersAU DriverAstrUncompressCalleeAU DriverAstrUncompressNativePostAU DriverAstrUncompressOutputReturnAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressBuffersAU DictionaryRegionA BufferSourceAU DriverAstrUncompressStagingAU DriverAstrUncompressCalleeAU DriverAstrUncompressNativePostAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_zlines12.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A02_tail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryNativeAU DriverAstrUncompressOutputReturnAU UncompressWalkAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module D := DriverAstrUncompressNativePostAU.
Module Callee := DriverAstrUncompressCalleeAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.
Module N := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation ok := (Z_to_bv 8 0).
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressWalkAU.
Module Out := DriverAstrUncompressOutputReturnAU.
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
  Lemma note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (rcv : Z) (out : list Z) (dl' : Z) (ai ao : Z) (wsl : word) (two : bool) (n used rcz : Z)
      (t0 t1 t2 a6 a7 s7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    Arm.ctx02 resv F FB sv -> D.output F FB RNG d s m sv rcv out dl' ->
    Arm.cells02 F FB RNG m ai ao (wz dl') wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    Arm.room02 d0 32 d -> -2^31 <= rcv < 2^31 -> rcz = rcv mod 2^64 -> 0 <= n < 2^64 -> 0 <= used < 2^64 -> frm0 fc ->
    impl RNG (Arm.mNT02 two n used rcv d) s
      (fun r s' RNG' ms' => Arm.live_post02 AI F FB d0 RNG m 33 Walk.SA2_RET_NOTE (wz (FB + 352)) (wz (FB + 384)) s7 (wz rcz) s9 s10 s11
                              ai ao (fun RNG1 d1 s1 m1 => D.output F FB RNG1 d1 s1 m1 sv rcv out dl')
                              (fun _ wdl' _ => wdl' = wz dl') (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz Walk.SA2_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz Walk.SA2_FMT)
             (wz (Z.b2z two)) (wz n) (wz used) (wz rcz) a6 a7 (wz (FB + 384)) s7 (wz rcz) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom segs)).

Proof.
  intros F fb R d0 d s m sv rcv out written src dst ws two n used rcz t0 t1 t2 a6 a7 s7 s9 s10 s11 t3 t4 t5 t6 fr fc
    context output cells oldroom signed rcz_eq input_len used_len round.
  pose proof context as (ctx & top & fake & _). pose proof output as ((_ & _ & c & cl & size & slot) & _).
  pose proof slot as (fp & inv & _). pose proof (stack F ctx top) as (depth & floor & align & range).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F fb ctx fake) as (site & free0 & free3 & _).
  pose proof (Out.room 32 d0 d ltac:(lia) oldroom) as (_ & space).
  set (line:=Arm.unc_line02 two n used rcv).
  destruct (A_A02_tail.a2_line_okA two n used rcv) as (lb & bytes).
  change (1<=zlength line<=239) in lb. change (Forall (fun x => 0<=x<256) line) in bytes.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrDictionaryNativeAU.note (arm_ctxA F fb) R d s m c ZF_uncompress_two line
      [PA_i (if two then 1 else 0);PA_lu n;PA_lu used;PA_i rcv] Walk.SA2_FMT (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|change (ac_s1 F+0<=ac_sp F-32);lia|exact align|
       apply bytes_at_nil;exact range|DriverAstrDictionaryNativeAU.format fp inv| | |vm_compute;reflexivity|exact lb|exact bytes|exact space|exact round].
    - cbn [N.args_staticA app]. refine (conj _ (conj _ (conj _ (conj _ I)))).
      + destruct two;apply SU_A15_lib.arg_i_ofSU;lia.
      + split;[exact input_len|rewrite unsigned_lit by lia;reflexivity].
      + split;[exact used_len|rewrite unsigned_lit by lia;reflexivity].
      + rewrite rcz_eq,ZBridge.Z_to_bv_mod64. apply SU_A15_lib.arg_i_ofSU;exact signed.
    - unfold line,Arm.unc_line02. apply Printf_zlines12.zline_uncompress;[destruct two;lia|exact input_len|exact used_len|exact signed]. }
  intros r sx Rx ms (grow & msg).
  eapply (Out.after resv F fb R d0 d s m c sv cl src dst (wz written) ws rcv out written 32 Walk.SA2_RET_NOTE
    (wz (fb+384)) s7 (wz rcz) s9 s10 s11 line r sx Rx ms);
    [exact context|exact output|exact size|exact slot|exact cells|exact oldroom|lia|lia|apply bv_eq;vm_compute;reflexivity|exact grow|exact msg].
Qed.
  Lemma report : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (rcv : Z) (out : list Z) (dl' : Z) (ai ao : Z) (wsl : word)
      (t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    Arm.ctx02 resv F FB sv -> D.output F FB RNG d s m sv rcv out dl' ->
    Arm.cells02 F FB RNG m ai ao (wz dl') wsl (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    Arm.room02 d0 33 d -> rcv = 0 -> 0 <= dl' <= 16384 -> frm0 fc ->
    impl RNG (Arm.mRP02 rcv out d) s
      (fun r s' RNG' ms' => Arm.live_post02 AI F FB d0 RNG m 34 Walk.SA2_RET_REP (wz (FB + 352)) s6 s7 s8 s9 s10 s11 ai ao
                              (fun RNG1 d1 s1 m1 => D.output F FB RNG1 d1 s1 m1 sv rcv out dl')
                              (fun _ wdl' _ => wdl' = wz dl') (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (FB + 352)) (wz Walk.SA2_RET_REP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz Walk.SA2_RFMT)
             (wz 0) (wz ao) (wz dl') a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_report) fc None m (seg_rom segs)).

Proof.
  intros F fb R d0 d s m sv rcv out written src dst ws t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    context output cells oldroom success write_len round. subst rcv.
  pose proof context as (ctx & top & fake & _). pose proof output as ((_ & _ & c & cl & size & slot) & p & pok & cp & payload & typed & bl & result).
  pose proof cells as (_ & _ & dr & _ & cout & _). pose proof (f_equal bv_unsigned (DriverAstrUncompressBuffersAU.pointer_agrees _ _ _ _ cp cout)) as same.
  rewrite !unsigned_lit in same by lia;subst p.
  pose proof (result eq_refl) as used. change (written=zlength out) in used;subst written.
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
  { unfold arm_regsSAU. eapply (DriverAstrDictionaryNativeAU.report (arm_ctxA F fb) R d s m c (DslBytes.s "  out"%string) out Walk.SA2_RFMT dst 0 (ac_s1 F));
    [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|exact floor|exact align|vm_compute;reflexivity|vm_compute;lia|lia|
     exact typed|exact payload|lia|lia|lia|left;change (dst+zlength out<=ac_lo F);lia|
     intros pos;exact (proj1 (proj2 (regs pos)))|intros pos;exact (proj2 (proj2 (regs pos)))|intros pos;exact (proj1 (regs pos))|exact space|exact round]. }
  intros r sx Rx ms (grow & msg).
  eapply (Out.after resv F fb R d0 d s m c sv cl src dst (wz (zlength out)) ws 0 out (zlength out) 33 Walk.SA2_RET_REP
    s6 s7 s8 s9 s10 s11 (firstn 239 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.report_line (DslBytes.s "  out"%string) 0 out)) r sx Rx ms);
    [exact context|exact output|exact size|exact slot|exact cells|exact oldroom|lia|unfold zlength;rewrite length_firstn;lia|
     apply bv_eq;vm_compute;reflexivity|exact grow|exact msg].
Qed.
End Printing.
