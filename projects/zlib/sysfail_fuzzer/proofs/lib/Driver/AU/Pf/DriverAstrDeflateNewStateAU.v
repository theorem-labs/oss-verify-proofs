(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA DriverRuntimeKitA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Section Stage.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0:footprint) (d0:DS) (m0:mem).
#[local] Abbreviation G := (arm_ctxA F FB).
Definition history k R d m := Zone.fpk (ac_L F) R0 R /\ presFA AI G (winArmSAU F FB) m0 m /\ mfSA k d0 d.
Lemma start : d_pc d0<=d_fe d0 -> history 0 R0 d0 m0.
Proof. intro pc;split;[apply Zone.fpk_refl|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_refl|apply mf_reflA;lia]. Qed.
Lemma grow k j R d m R' d' m' : history k R d m -> Zone.fpk (ac_L F) R R' ->
 presFA AI G (winArmSAU F FB) m m' -> mfSA j d d' -> 0<=k -> 0<=j -> history (k+j) R' d' m'.
Proof. intros (fp & pr & fr) fp' pr' fr' hk hj. split;[eapply Zone.fpk_trans;eassumption|].
 split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;eassumption|exact (mf_transA k j _ _ _ fr fr' hk hj)]. Qed.
Lemma room k R d m : history k R d m -> arm_roomA d0 -> 0<=k<=32 ->
 0<zlength (d_prog d) /\ d_alloc_n d+20<2^31 /\ d_out_bytes d+239*3<2^63.
Proof.
 intros (_ & _ & hist) ((pc & tick & bytes) & prog) bound.
 pose proof (mf_alloc_nA _ _ _ hist);pose proof (mf_out_bytesA _ _ _ hist);rewrite (mf_progA _ _ _ hist).
 unfold ARM_TICKS_MAX,ARM_OUT_MAX,ARM_NOTES_MAX in *. lia.
Qed.
Definition post sv r s R ms := Zone.fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F FB 3 d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s R ms.
Lemma finish k R d m s c sv lo mid code ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
 history k R d m -> 0<=k<=64 -> 0<=code<=2 -> MemInvAc LR HP AI G R d s m c ->
 dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc ->
 post sv (code,d) s R
   (MS (arm_regsSAU F FB (wz code) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS)).
Proof. intros (fp & pr & mf) range good inv frame fk f0.
 split;[exact fp|]. unfold arm_postSAU. do 22 eexists;exists fr,fc,m,lo,mid. split;[reflexivity|]. split;[exact f0|]. split;[exact good|].
 split;[now exists c|]. split;[exact frame|]. split;[exact fk|]. split;[exact pr|]. exact (ModelFrameA.mf_arm_frameA _ _ _ mf range).
Qed.
End Stage.
Section Extras.
Context {rc:runConstT}.
Lemma keep_kit rep F R d s m mx c W : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> presFA AI F W m mx ->
 MemInvAc rep HP AI F R d s mx c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx.
Proof.
 intros kit keep (la & lb & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & global & _).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact keep|exact global].
Qed.
Lemma advance d p : dinv d -> d_pc d<=p<=d_fe d -> dinv (sd_pc d p) /\ mfSA 0 d (sd_pc d p).
Proof.
 intros di bound. split.
 - destruct di as [wf bl ar hd da ids]. constructor;try assumption.
   destruct wf;constructor;cbn;try assumption;lia.
 - pose proof (mf_reflA 0 d ltac:(lia) ltac:(lia)) as mf. destruct mf;constructor;first [assumption|change (d_pc d<=p<=d_fe d);lia].
Qed.
End Extras.
