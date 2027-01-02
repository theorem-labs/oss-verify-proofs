(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamSourceAU DeflateResetCallA DeflateTuneSuffixAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpPresSAU ArmFrameKitSA A_hsiteS LibRepAP BlkFactsKA ShadowKitA ShzArithA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS AFpZoneSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A13_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import InflateResetBaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetBaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
Module Q := InflateResetBaseAU.
Section Site.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
  Theorem note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (ln : list Z) (which : N) (wbv rcv : Z) (rcw : word)
      (t0 t1 t2 a5 a6 a7 s6 s8 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx15 resv) F FB sv -> (Q.st15c DriverAstrRepAU.rep HP AI) F FB RNG d s m c sv hw -> Q.room15 d0 23 d -> frm0 fc ->
    (which < 2)%N -> -2^31 <= wbv < 2^31 -> -2^31 <= rcv < 2^31 ->
    ln = DslBytes.s "inf_reset which="%string ++ udecN which ++ DslBytes.s " wb="%string ++ sdecZ wbv
         ++ DslBytes.s " rc="%string ++ sdecZ rcv ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.nl ->
    implMDA RNG (Q.mNT15 ln d) s
      (fun r s' RNG' ms' => (Q.nt_post15 DriverAstrRepAU.rep HP AI) F FB RNG d0 m sv rcw s6 (wz wbv) s8 (wz rcv) s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz SA15_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA15_FMT)
             (wz (Z.of_N which)) (wz wbv) (wz rcv) a5 a6 a7 s6 (wz wbv) s8 (wz rcv) s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).

Proof.
  intros F FB R d0 d s m c sv hw ln which wb r rcw t0 t1 t2 a5 a6 a7 s6 s8 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserved) (fp & inv & ((lo & mid & df) & cell) & fk)
    (room & gz & mf & di) f0 wlim wbnd rr ->.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & free0 & free3 & _).
  pose proof ok as (aligned & _). assert (sp16:ac_s1 F mod 16=0) by (unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
  pose proof room as ((_ & _ & ob0) & _). unfold ARM_OUT_MAX, ARM_NOTES_MAX in ob0.
  assert (bytes:d_out_bytes d+239<2^63) by lia.
  assert (apart:FB+1024<=V_A F \/ V_A F+SAU_V_SIZE<=FB).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff DriverAstrRepAU.rep HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
    exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA DriverAstrRepAU.rep HP AI F FB R d s m c LA LBL er ok opened)). }
  unfold arm_regsSAU, Q.mNT15. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (DriverAstrCallsAU.note (arm_ctxA F FB) R d s m c ZF_inf_reset_which (SA_A15_lib.reset_lineSA (Z.of_N which) wb r)
      [PA_u (Z.of_N which);PA_i wb;PA_i r] SA15_FMT (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3| | |exact sp16| | | | | | | |exact bytes|exact f0].
    - change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=ac_s1 F). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A;lia.
    - change (ac_s1 F+8*0<=ac_sp F-32). unfold SAU_DS_FRAME in top;lia.
    - cbn [u64s]. apply bytes_at_nil. pose proof ok as (_ & alo & floor & ceil & hi & _). pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
    - vm_compute;reflexivity.
    - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA app]. split;[apply SA_A15_lib.arg_u_ofSA;lia|]. split;[apply SA_A15_lib.arg_i_ofSA;lia|]. split;[apply SA_A15_lib.arg_i_ofSA;lia|exact I].
    - apply SA_A15_lib.reset_lineSA_renders;lia.
    - vm_compute;reflexivity.
    - apply SA_A15_lib.reset_lineSA_len.
    - apply SA_A15_lib.reset_lineSA_bytes. }
  intros [u d'] s' R' ms (grown & post). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA in post;cbn [snd] in post.
  destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fc' & m' & -> & f0' & -> & inv' & pr & mu & mono & same).
  unfold Q.nt_post15. split;[exact grown|]. exists y10,fc',m',hw. split.
  { unfold Q.ret15. rewrite (MState.ret_pc_even SA15_RET_NOTE) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|]. destruct (DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m m' apart pr same df fk) as (df' & fk').
  assert (cell':rw_cells psegsAUS m' (ac_s1 F+112) [C8 hw]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cell|].
    pose proof (rw_cells_bound _ _ _ _ cell) as bounds. intros x hx;apply same;lia. }
  assert (fp':fpA (arm_ctxA F FB) R') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
  split;[eexists;exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) cell') fk')))|].
  split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pr];intros a h;right;exact h|].
  pose proof (SA_A15_lib.reset_lineSA_len (Z.of_N which) wb r) as ll.
  split;[exact room|]. split;[exact gz|]. split.
  - apply (ArmKitPA.mf_transA 23 1 _ d);[exact mf| |lia|lia]. apply SA_A05_proof_3.tune_mf_note05;[exact (proj2 ll)|].
    exact (ModelFrameA.mf_pcfeA _ _ _ mf).
  - apply ModelFrameA.vnote_dA_dinvA;[exact (proj2 ll)|exact bytes|exact di].
Qed.
End Site.
