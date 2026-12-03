(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAcquireAU DriverAstrDefHeaderPrefixAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPrefixAU DriverAstrDefHeaderAcquireAU DefHeaderEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel.
Section Arm.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition returned F FB R d m sv r sx Rx ms :=
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
 arm_postSAU LR HP AI F FB 8%N d m sv (wz(ac_gp F)) (wz RATP_A) r sx Rx ms.
Definition allocation_path := forall F FB R d m sv s8 s9 p (dx:DS) sx Rx ms,
 B.ctx13 resv F FB sv -> arm_roomA d -> gz_roomSAU d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
 DriverAstrDefHeaderPrefixAU.prepared F FB R d m sv s8 s9 (Some p,dx) sx Rx ms ->
 implMDA Rx (M.after_prepare resv (Some p) dx) sx (returned F FB R d m sv) ms.
Theorem from_allocation (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (tail:allocation_path) :
 DriverAstrOperationsAU.operation resv 8%N.
Proof.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
   ctx top fake fp (c & inv) len df fk di room nbits reserve -> -> f0 _ gz kit.
 match goal with |- implMDA _ _ _ _ ?ms => change (implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_header (amallocD resv) afreeD psa_so set_so_psa d) s (returned F FB R d m sv) ms) end.
 rewrite M.split. eapply B.implMDA_bindD13.
 - unfold arm_regsSAU. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.at_opcode.
   eapply (DriverAstrDefHeaderAcquireAU.acquire resv native F FB R d s m c lo mid sv);
     first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact (proj2 room)|exact f0|idtac].
   all: pose proof room as ((pc & ticks & space) & _);unfold ARM_TICKS_MAX,ARM_OUT_MAX,ARM_NOTES_MAX in *;lia.
 - intros w dx sx Rx ms selected. eapply B.implMDA_seq13.
   + eapply (DriverAstrDefHeaderPrefixAU.resume resv F FB R d m sv s6 s7 s8 s9 w dx sx Rx ms);
       [exact (conj ctx (conj top (conj fake (conj len reserve))))|exact room|exact gz|exact selected].
   + intros final prepared. unfold implMDA. rewrite M.resumed.
     destruct (M.resolve w dx) as [[p|] chosen] eqn:choice.
     * eapply (tail F FB R d m sv s8 s9 p chosen sx Rx final);
         [exact (conj ctx (conj top (conj fake (conj len reserve))))|exact room|exact gz|exact kit|exact prepared].
     * change (implMDA Rx (mret (2,chosen)) sx (returned F FB R d m sv) final).
       apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done;exact prepared.
Qed.
End Arm.
