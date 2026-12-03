(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryState17AU DriverAstrRetainedKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrDictionaryState17AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferKeepAU BufferOutcomeAU BufferSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DictionaryWalk17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryBody17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q := DictionaryBody17A.
Section Bind.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Lemma keep : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (sdict : Z) (dd : list Z)
      (t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx7 resv) F FB sv -> (Q.st7I LR HP AI) F FB RNG d s m sv (zlength dd) sdict -> data F FB RNG d s m sdict dd -> Q.room7 d0 23 d ->
    zlength dd <= 32768 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc ->
    implMDA RNG ((Q.mKP7 resv) dd d) s
      (fun r s' RNG' ms' => (Q.kp_post7 LR HP AI) F FB RNG d0 m sv sdict dd s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 0) (wz SA7_RC) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 1)
             (wz sdict) (wz (zlength dd)) a4 a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_keep) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m sv p bs t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx (c & old & pv & location) (contents & typed) (room & gz & before & di) bound kit f0.
  pose proof ctx as (ok & top & fake & aligned & len & reserve).
  pose proof old as (fp & inv & (lo & mid & frame) & _).
  pose proof room as ((pc & ticks & size) & prog).
  pose proof (mf_alloc_nA _ _ _ before) as aq.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (DriverAstrRetainedKeepAU.run_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.Dictionary p) resv F FB R s d m c DslZlib.K_RAW bs lo mid sv
      (wz SA7_RC) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz 0) a4 a5 a6 a7
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 0) (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) s8 s9 s10 s11 t3 t4 t5 t6 fr fc native);
      [exact ok|exact top|exact fake|exact len|exact fp|exact inv|exact di|rewrite (mf_progA _ _ _ before);exact prog|
       exact frame|exact (conj pv location)|exact bound|exact contents|left;reflexivity|exact typed|exact kit|exact reserve|
       change (d_alloc_n d+15<2^31);unfold ARM_TICKS_MAX in ticks;lia|vm_compute;reflexivity|exact f0]. }
  intros [u dx] sx Rx ms (grow & ra' & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fx & mx & cx & -> & f0' & inv' & frame' & kept & mf & di').
  cbn [snd] in *. split;[exact grow|]. exists y10,fx,mx. split.
  { unfold Q.ret7. rewrite (MState.ret_pc_even SA7_RC) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|]. split.
  - exists cx. eapply DriverAstrDictionaryState17AU.vm_after;[exact ctx|exact old| |exact inv'|exact frame'|exact kept].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP (arm_ctxA F FB) R Rx R d s m c);[exact (actx_site_pushA F FB ok fake)|exact inv|exact grow|exact fp].
  - split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept];intros a hit;now right|].
    split;[exact room|]. split;[exact gz|]. split;[|exact di'].
    eapply (mf_transA 23 15 d0 d);[exact before|exact mf|lia|lia].
Qed.
End Bind.
