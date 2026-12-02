(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU InflatePrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DeflateTuneSuffixAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ModelFrameA SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A19_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := InflatePrimeBodyA.
Section Call.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (bits value rcv : Z)
      (t0 t1 t2 a5 a6 a7 status s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx19 resv) F FB sv -> (Q.st19 LR HP AI) F FB RNG d s m sv -> Q.room19 d0 21 d ->
    -2^31 <= bits < 2^31 -> 0 <= value < 2^16 -> -2^31 <= rcv < 2^31 -> frm0 fc ->
    implMDA RNG (Q.mNT19 bits value rcv d) s
      (fun r s' RNG' ms' => (Q.nt_post19 LR HP AI) F FB RNG d0 m sv status s6 s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB status (wz NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz FMT)
             (wz bits) (wz value) (wz rcv) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m sv b v r t0 t1 t2 a5 a6 a7 status s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserved) (c & fp & inv & (lo & mid & df) & fk)
    (room & gz & mf & di) br vr rr f0.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & free0 & free3 & _).
  pose proof ok as (aligned & _). assert (sp16:ac_s1 F mod 16=0) by (unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
  pose proof room as ((_ & _ & ob0) & _). unfold ARM_OUT_MAX, ARM_NOTES_MAX in ob0.
  assert (bytes:d_out_bytes d+239<2^63) by lia.
  assert (apart:FB+1024<=V_A F \/ V_A F+SAU_V_SIZE<=FB).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
    exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c LA LBL er ok opened)). }
  unfold arm_regsSAU, Q.mNT19. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (DriverAstrCallsAU.note (arm_ctxA F FB) R d s m c ZF_inf_prime_bits (SU_A19_H.prime_line19U b v r)
      [PA_i b;PA_i v;PA_i r] FMT (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3| | |exact sp16| | | | | | | |exact bytes|exact f0].
    - change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=ac_s1 F). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A;lia.
    - change (ac_s1 F+8*0<=ac_sp F-32). unfold SAU_DS_FRAME in top;lia.
    - cbn [u64s]. apply bytes_at_nil. pose proof ok as (_ & alo & floor & ceil & hi & _). pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
    - vm_compute;reflexivity.
    - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA app]. split;[apply SU_A15_lib.arg_i_ofSU;exact br|]. split;[apply SU_A15_lib.arg_i_ofSU;lia|]. split;[apply SU_A15_lib.arg_i_ofSU;exact rr|exact I].
    - apply SU_A19_H.zline_inf_primeSU19;lia.
    - vm_compute;reflexivity.
    - apply SU_A19_H.prime_line19U_len.
    - apply SU_A19_H.prime_line19U_bytes. }
  intros [u d'] s' R' ms (grown & post). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA in post;cbn [snd] in post.
  destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fc' & m' & -> & f0' & -> & inv' & pr & mu & mono & same).
  unfold Q.nt_post19. split;[exact grown|]. exists y10,fc',m'. split.
  { unfold Q.ret19. rewrite (MState.ret_pc_even NOTE) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|]. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m m' apart pr same df fk) as (df' & fk').
  assert (fp':fpA (arm_ctxA F FB) R') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
  split;[eexists;exact (conj fp' (conj inv' (conj (ex_intro _ lo (ex_intro _ mid df')) fk')))|].
  split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pr];intros a h;right;exact h|].
  pose proof (SU_A19_H.prime_line19U_len b v r) as ll.
  split;[exact room|]. split;[exact gz|]. split.
  - apply (ArmKitPA.mf_transA 21 1 _ d);[exact mf| |lia|lia]. apply SA_A05_proof_3.tune_mf_note05;[exact (proj2 ll)|].
    exact (ModelFrameA.mf_pcfeA _ _ _ mf).
  - apply ModelFrameA.vnote_dA_dinvA;[exact (proj2 ll)|exact bytes|exact di].

Qed.
End Call.
