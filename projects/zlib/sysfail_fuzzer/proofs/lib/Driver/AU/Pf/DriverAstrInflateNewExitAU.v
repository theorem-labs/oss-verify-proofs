(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateResetBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
Import ListNotations. Local Open Scope Z_scope.
Module P:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.
Section Arm.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
Definition history k R d m:= P.fpk (ac_L F) R0 R /\ presFA AI G (winArmSAU F FB) m0 m /\ ArmKitPA.mfSA k d0 d.
Definition result r s R ms:=P.fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F FB 14%N d0 m0 sv (wz(ac_gp F)) (wz RATP_A) r s R ms.
Lemma start : dinv d0 -> history 0 R0 d0 m0.
Proof. intros valid;split;[apply P.fpk_refl|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_refl|]. apply ArmKitPA.mf_reflA;[lia|pose proof (vw_cur _ (di_wf _ valid));lia]. Qed.
Lemma extend k j R R' d d' m m' : history k R d m -> 0<=k -> 0<=j -> P.fpk (ac_L F) R R' -> presFA AI G (winArmSAU F FB) m m' ->
 ArmKitPA.mfSA j d d' -> history (k+j) R' d' m'.
Proof. intros (a & b & c) kp jp h p f;split;[eapply P.fpk_trans;eassumption|]. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;eassumption|]. eapply ArmKitPA.mf_transA;eassumption. Qed.
Lemma limits k R d m : arm_roomA d0 -> history k R d m -> 0<=k<=40 ->
 d_alloc_n d+16<2^31 /\ d_out_bytes d+239<2^63 /\ 0<zlength(d_prog d).
Proof. intros [[pc [ticks output]] len] (_ & _ & mf) ran.
 pose proof (ArmKitPA.mf_alloc_nA _ _ _ mf);pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf).
 unfold ARM_TICKS_MAX,ARM_OUT_MAX,ARM_NOTES_MAX in *. rewrite (ArmKitPA.mf_progA _ _ _ mf);lia. Qed.
Lemma runtime rep k R d s m c :
 history k R d m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> MemInvAc rep HP AI G R d s m c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m.
Proof. intros (_ & p & _) kit inv;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact p|].
 clear -inv. destruct inv as (la & lb & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & global & _);exact global. Qed.
Lemma fixed_closed HA R d s m c :
 MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA) HP AI G R d s m c -> MemInvAc LR HP AI G R d s m c.
Proof. intros (la & lb & er & vat & rel & wf & chain & scratch & heap & [fixed buffer] & other).
 exists la,lb,er;repeat first [assumption|split;[assumption|]|split;[split;[exists HA;exact fixed|exact buffer]|]]. Qed.
Lemma finish k R d s m c fc lo mid n ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr:
 history k R d m -> 0<=k<=64 -> frm0 fc -> 0<=n<=2 -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
 result (n,d) s R (MS (arm_regsSAU F FB (wz n) ra (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS)).
Proof. intros (h & p & f) kbound fe nr inv frame fk. split;[exact h|]. unfold arm_postSAU.
 exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6,fr,fc,m,lo,mid.
 repeat first [reflexivity|assumption|split;[reflexivity|]|split;[assumption|]|split;[exists c;exact inv|]|apply (DeflateResetBodyA.mf_arm_frame13 k d0 d f kbound)].
Qed.
Lemma fresh_cell m q : rw_cells psegsAUS m q I.fresh_zstreamA -> rw_cells psegsAUS m (q+48) [C8(wz 0)].
Proof.
 intros [[wf bytes] wr]. split;[split;[repeat split|]|].
 - change (Mem.bytes_at psegsAUS m q (repeat (Z_to_bv 8 0) 48 ++ (cells_bytes [C8(wz 0)] ++ skipn 56 (cells_bytes I.fresh_zstreamA)))) in bytes.
   apply Mem.bytes_at_app in bytes as [_ bytes]. now apply Mem.bytes_at_app in bytes as [bytes _].
 - destruct wr as (l & h & mapped). change (q+112<=2^64) in h. split;[lia|]. split;[change(q+48+8<=2^64);lia|].
   intros i ran. replace (q+48+i) with (q+(48+i)) by lia. apply mapped. change (0<=i<8) in ran;change (0<=48+i<112);lia.
Qed.
End Arm.
