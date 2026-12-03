(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryNativeAU DriverAstrDictionaryOutput17AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrDictionaryState17AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryNativeA DictionaryOutput17A BufferSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_nsiteS A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A17_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DictionaryWalk17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryBody17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q := DictionaryBody17A.
Section Bind.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (sdict : Z) (dd : list Z) (rcv : Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx7 resv) F FB sv -> (Q.st7I LR HP AI) F FB RNG d s m sv (zlength dd) sdict -> data F FB RNG d s m sdict dd -> Q.room7 d0 21 d ->
    -2^31 <= rcv < 2^31 -> zlength dd <= 32768 -> frm0 fc ->
    implMDA RNG (Q.mNT7 rcv (zlength dd) d) s
      (fun r s' RNG' ms' => (Q.nt_post7 LR HP AI data) F FB RNG d0 m sv sdict dd rcv s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz rcv) (wz SA7_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA7_FMT)
             (wz rcv) (wz (zlength dd)) a4 a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m sv p bs r t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx (c & old & pv & pointer) (contents & typed) oldroom range bound f0.
  pose proof ctx as (ok & top & fake & aligned & len & reserve).
  pose proof old as (fp & inv & _).
  pose proof (DriverAstrDictionaryOutput17AU.stack F ok top) as (depth & floor & a16 & stack).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
  pose proof (DriverAstrDictionaryOutput17AU.room 21 d0 d ltac:(lia) oldroom) as (pc & output).
  assert (nonneg:0<=zlength bs) by (unfold zlength;lia).
  set (line:=S_A17_proof.getdict_line17 r (zlength bs)).
  pose proof (S_A17_proof.getdict_line17_len r (zlength bs)) as lb.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrDictionaryNativeAU.note (arm_ctxA F FB) R d s m c ZF_inf_getdict_rc line [PA_i r; PA_u (zlength bs)] SA7_FMT (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|change (ac_s1 F+0<=ac_sp F-32);lia|exact a16|
       apply bytes_at_nil;exact stack|DriverAstrDictionaryNativeAU.format fp inv| | |vm_compute;reflexivity|exact lb|apply S_A17_proof.getdict_line17_bytes|exact output|exact f0].
    - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA app]. split;[apply SU_A15_lib.arg_i_ofSU;exact range|].
      split;[apply SU_A15_lib.arg_u_ofSU;lia|exact I].
    - apply U_zlines.zline_inf_getdict;lia. }
  intros r' sx Rx ms (grow & msg). eapply (DriverAstrDictionaryOutput17AU.after resv F FB R d0 d s m c sv p bs 21 (wz r) SA7_RET_NOTE s8 s9 s10 s11 line);
    [exact ctx|exact (conj old (conj pv pointer))|exact (conj contents typed)|exact oldroom|lia|unfold line;lia|exact bound|apply bv_eq;vm_compute;reflexivity|exact grow|exact msg].
Qed.
Lemma report : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (sdict : Z) (dd : list Z)
      (t0 t1 t2 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx7 resv) F FB sv -> (Q.st7I LR HP AI) F FB RNG d s m sv (zlength dd) sdict -> data F FB RNG d s m sdict dd -> Q.room7 d0 22 d ->
    zlength dd <= 32768 -> frm0 fc ->
    implMDA RNG (Q.mRP7 dd d) s
      (fun r s' RNG' ms' => (Q.rp_post7 LR HP AI data) F FB RNG d0 m sv sdict dd s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 0) (wz SA7_RET_REPORT) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA7_STR_DICT)
             (wz 0) (wz sdict) (wz (zlength dd)) a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m sv p bs t0 t1 t2 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx (c & old & pv & pointer) (contents & typed) oldroom bound f0.
  pose proof ctx as (ok & top & fake & aligned & len & reserve).
  pose proof old as (fp & inv & _).
  pose proof (DriverAstrDictionaryOutput17AU.stack F ok top) as (depth & floor & a16 & stack).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
  pose proof (DriverAstrDictionaryOutput17AU.room 22 d0 d ltac:(lia) oldroom) as (pc & output).
  assert (nonneg:0<=zlength bs) by (unfold zlength;lia).
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lbl & er & opened).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  set (source:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.Dictionary p).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.find (arm_ctxA F FB) R s m la lbl source d (conj pv pointer) scratch heap) as member.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.bounds (arm_ctxA F FB) R s m la lbl source heap member) as limits.
  change (0<=p /\ p+32768<=ATOP) in limits.
  assert (gs:glob_shzSAU m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
  assert (regs:0<zlength bs -> shz psegsAUS m p (zlength bs) /\ ExecF.rng R p (zlength bs) /\
    ExecF.rng R (shadow_of p) (Z.of_nat (nshz p (zlength bs)))).
  { intro pos. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.regions (arm_ctxA F FB) R s m la lbl source (zlength bs) member heap fp gs (conj pos bound)) as (shz & win & r & sh).
    split;[exact shz|]. split;[exact r|]. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng R p (zlength bs)) in sh. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in sh.
    eapply ExecF.rng_sub';[exact sh|].
    unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,nshz,SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
  pose proof (@ATOP_hi rc). pose proof ok as (_ & stackfloor & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrDictionaryNativeAU.report (arm_ctxA F FB) R d s m c (DslBytes.s "  dict"%string) bs SA7_STR_DICT p 0 (ac_s1 F));
    [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|exact floor|exact a16|vm_compute;reflexivity|vm_compute;lia|lia|
     exact typed|exact contents|lia|lia|lia|left;change (p+zlength bs<=ac_lo F);lia|
     intros pos;exact (proj1 (proj2 (regs pos)))|intros pos;exact (proj2 (proj2 (regs pos)))|intros pos;exact (proj1 (regs pos))|exact output|exact f0]. }
  intros r' sx Rx ms (grow & msg). eapply (DriverAstrDictionaryOutput17AU.after resv F FB R d0 d s m c sv p bs 22 (wz 0) SA7_RET_REPORT s8 s9 s10 s11 (firstn 239 (report_line (DslBytes.s "  dict"%string) 0 bs)));
   [exact ctx|exact (conj old (conj pv pointer))|exact (conj contents typed)|exact oldroom|lia|unfold zlength;rewrite length_firstn;lia|exact bound|
    apply bv_eq;vm_compute;reflexivity|exact grow|exact msg].
Qed.
End Bind.
