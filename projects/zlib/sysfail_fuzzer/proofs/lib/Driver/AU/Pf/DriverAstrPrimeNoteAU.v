(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPrimeCalleeFrameAU DriverAstrPrimeScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU PrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA DriverAstrPrimeScopeAU DriverAstrPrimeCalleeFrameAU
  CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3 ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A09_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A9_zlines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Section Note.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation IN09 := DriverAstrPrimeScopeAU.frame.
#[local] Abbreviation room09 := Q.room09.
#[local] Abbreviation nt_post09 := (Q.nt_post09 AI IN09).
#[local] Abbreviation mNT09 := Q.mNT09.
Lemma note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (bm u rcv pend pbits : Z)
      (t0 t1 t2 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q -> room09 d0 21 d ->
    0 <= bm < 18 -> 0 <= u < 2^16 -> -2^31 <= rcv < 2^31 -> 0 <= pend < 2^31 -> 0 <= pbits < 2^31 -> frm0 fc ->
    implMDA RNG (mNT09 bm u rcv pend pbits d) s
      (fun r s' RNG' ms' => nt_post09 F FB RNG d0 m c sv hw p q (wz bm) s6 s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz bm) (wz SA9_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA9_FMT)
             (wz bm) (wz u) (wz rcv) (wz pend) (wz pbits) a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m c sv hw p q bits value r pend pbits t0 t1 t2 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx old (room & gz & mf & di) br vr rr prange pbr f0.
  pose proof ctx as (ok & top & bk & len & reserved). pose proof old as (fp & inv & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & free0 & free3 & _).
  pose proof ok as (aligned & _). assert (sp16:ac_s1 F mod 16=0) by (unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
  pose proof room as ((_ & _ & ob0) & _). unfold ARM_OUT_MAX,ARM_NOTES_MAX in ob0.
  assert (bytes:d_out_bytes d+239<2^63) by lia.
  unfold arm_regsSAU,Q.mNT09. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (DriverAstrCallsAU.note (arm_ctxA F FB) R d s m c ZF_def_prime_bits (Q.line09 bits value r pend pbits)
       [PA_i bits;PA_i value;PA_i r;PA_u pend;PA_i pbits] SA9_FMT (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3| | |exact sp16| | | | | | | |exact bytes|exact f0].
    - change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=ac_s1 F). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A;lia.
    - change (ac_s1 F+8*0<=ac_sp F-32). unfold SAU_DS_FRAME in top;lia.
    - cbn [u64s]. apply bytes_at_nil. pose proof ok as (_ & alo & floor & ceil & hi & _). pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
    - vm_compute;reflexivity.
    - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA app]. repeat split;first [apply SU_A15_lib.arg_i_ofSU;lia|apply SU_A15_lib.arg_u_ofSU;lia].
    - apply A9_zlines.zline_def_prime;lia.
    - vm_compute;reflexivity.
    - apply SU_A09_proof.dprime_line9U_len.
    - apply SU_A09_proof.dprime_line9U_bytes. }
  intros [u d'] s' R' ms (grown & post). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA in post;cbn [snd] in post.
  destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fc' & m' & -> & f0' & -> & inv' & pres & mu & mono & same).
  unfold nt_post09. split;[exact grown|]. exists y10,fc',m'. eexists. split.
  { unfold Q.ret09. rewrite (MState.ret_pc_even SA9_RET_NOTE) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|].
  assert (fp':fpA (arm_ctxA F FB) R') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
  split;[eapply (DriverAstrPrimeCalleeFrameAU.vm_after resv);[exact ctx|exact old|exact fp'|exact inv'|exact pres|exact same]|].
  split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros a h;right;exact h|].
  pose proof (SU_A09_proof.dprime_line9U_len bits value r pend pbits) as ll.
  split;[exact room|]. split;[exact gz|]. split.
  - apply (ArmKitPA.mf_transA 21 1 _ d);[exact mf| |lia|lia]. apply SA_A05_proof_3.tune_mf_note05;[exact (proj2 ll)|].
    exact (ModelFrameA.mf_pcfeA _ _ _ mf).
  - apply ModelFrameA.vnote_dA_dinvA;[exact (proj2 ll)|exact bytes|exact di].
Qed.
End Note.
