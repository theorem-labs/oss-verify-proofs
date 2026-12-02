(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrDropAU DriverAstrEndNoteAU DriverAstrFlagAU DriverAstrOperationsAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA EndWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA RuntimeInsertionProofA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverDispatchA DropRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require EndNoteA FlagOperandA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Theorem operation_25 {rc:runConstT} resv : DriverAstrOperationsAU.operation resv 25%N.
Proof.
 unfold DriverAstrOperationsAU.operation,arm_stmtSAUx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
   ok top fake fp (c & inv) len df fk di ((cur & ticks & bytes) & prog) _ reserved -> -> fr0 _ _ kit.
 match goal with |- implMDA _ _ _ ?q ?ms =>
   change (implMDA R (ZArmsGen.op_end (amallocD resv) afreeD psa_so set_so_psa d) s q ms) end.
 unfold ZArmsGen.op_end. apply (RuntimeInsertionProofA.implMDA_run_bind R _ FlagModel.flagD);[apply FlagModel.dsl_flag_run|].
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 eapply EndWalkA.enter. eapply ExecF.evtF_cut.
 - unfold EndWalkA.state,arm_regsSAU. eapply (DriverAstrFlagAU.call F FB R d s m c sv lo mid fr fc);eassumption.
 - intros ms (y1 & y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m1 & -> & inv1 & df1 & fk1 & pr1 & _).
   set (which:=fst (FlagModel.flagD d)) in *. set (d1:=snd (FlagModel.flagD d)) in *.
   pose proof (FlagModel.flagD_mf d cur) as mf1;fold d1 in mf1. pose proof (FlagModel.flagD_dinv d di) as di1;fold d1 in di1.
   pose proof (mf_progA _ _ _ mf1) as ps. pose proof (mf_alloc_nA _ _ _ mf1) as tk.
   assert (kit1:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m1).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact pr1|]. clear - inv1.
     destruct inv1 as (la & lb & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & glob & _);exact glob. }
   eapply EndWalkA.handle. apply ExecF.evtF_done. apply RuntimeInsertionProofA.implMDA_bindD_cps.
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
   + unfold EndWalkA.state,arm_regsSAU.
     change (if which then DslZlib.K_DEF else DslZlib.K_INF) with (EndWalkA.kind which).
     eapply (DriverAstrDropAU.run F FB R d1 s m1 _ sv lo mid resv (EndWalkA.kind which) (wz EndWalkA.drop_)
       (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz (Z.b2z which)) s7 s8 s9 (wz SHB) (wz (V_A F)));
       first [exact ok|exact top|exact fake|exact len|exact fp|exact inv1|exact df1|exact fk1|exact kit1|exact fr0|exact di1|now rewrite ps|solve [unfold ARM_TICKS_MAX,GzCloseM.GZCLOSE_TICKS_S in *;lia]|destruct which;cbn [EndWalkA.kind];auto].
   + intros [found d2] s2 R2 ms2 (fr2 & fc2 & m2 & c2 & w5 & w6 & w7 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 &
       -> & grown & fp2 & fr0' & inv2 & df2 & fk2 & keep2 & di2 & mf2).
     cbn [fst snd]. unfold DriverAstrDropAU.returned.
     apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
     eapply EndWalkA.print_. apply ExecF.evtF_done.
     assert (both:mfSA 0 d d2) by (eapply (mf_transA 0 0);[exact mf1|exact mf2|lia|lia]).
     pose proof (mf_out_bytesA _ _ _ both) as out2.
     eapply (DriverAstrEndNoteAU.note F FB R R2 d d2 s2 m m2 c2 sv lo mid which found);
       first [exact ok|exact top|exact fake|exact len|exact fp2|exact inv2|exact df2|exact fk2|exact fr0'|exact grown|exact both|exact di2|
              solve [eapply ASpPresSAU.presFA_trans;[exact pr1|exact keep2]]|unfold ARM_OUT_MAX,ARM_NOTES_MAX in *;lia].
Qed.
