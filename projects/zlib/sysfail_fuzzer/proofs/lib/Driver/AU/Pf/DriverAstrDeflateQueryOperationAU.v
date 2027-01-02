(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryLinkAU DriverAstrDefQuerySelectAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryPostA DeflatePrimeBodyA RealOutFrameAU DefQuerySelectA DefQueryLinkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpPresSAU DriverDispatchA DriverCloseSiteA DriverOperationsA WantSlotA WantResultA WantDefRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Q:=DeflatePrimeBodyA.
Local Open Scope Z_scope.
Theorem operation_11 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 11%N.
Proof.
 intros native. unfold DriverAstrOperationsAU.operation,arm_stmtSAUx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
   ctx top fake fp (c & inv) len df fk di room bits reserve -> -> f0 files gz kit.
 assert (cx:Q.ctx09 resv F FB sv) by exact (conj ctx (conj top (conj fake (conj len reserve)))).
 pose proof room as ((pc & ticks & bytes) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in bytes.
 lazymatch goal with |- _ _ _ _ _ ?ms => change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
   (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def (amallocD resv) afreeD psa_so set_so_psa) (fun w=>bindD dsl_u32 (DriverAstrDefQuerySelectAU.after w)) d) s (DriverAstrQueryPostAU.final F FB R d m sv) ms) end.
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU. rewrite <-sa11_entry_arm.
 destruct (DriverAstrWantSlotAU.cell F FB R d s m c lo mid sv ctx top fp inv df) as (v & align & cell & _ & rcell & _).
 pose proof ctx as (a32 & low0 & depth & height & ceil & _). pose proof top as base. unfold ARM_STACK_A,SAU_DS_FRAME in depth,base. pose proof (@ATOP_lo rc).
 assert (spalign:ac_s1 F mod 8=0) by (clear - base a32;Z.div_mod_to_equations;lia).
 pose proof inv as (la & lb & er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
 eapply (sa11_s0 _ R _ FB v);[lia|lia|exact spalign|exact mi|exact cell|exact rcell|].
 intros m1 mu wm mi1 cell1. replace (ac_s1 F+120) with (ac_s1 F+112+8) in mu by lia.
 destruct (DriverAstrWantSlotAU.write F FB R d s m c lo mid sv 0 m1 ctx top fake len fp inv df fk mu wm mi1 cell1) as (inv1 & ((l1 & j1 & df1) & _) & fk1 & keep1).
 assert (globals:glob_shzSAU m1).
 { destruct inv1 as (la1 & lb1 & er1 & h);destruct h as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sh & _);exact sh. }
 apply ExecF.evtF_done. unfold bindD at 1. eapply I.implMDA_bind.
 - eapply (DriverAstrWantDefRunAU.call_at true F FB R d s m1 c (wz SA11_RET_WD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
     (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+496)) (wz (FB+512)) s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6 fr fc l1 j1 sv resv native a2 a3 a4 a5 a6 a7);
    first [eassumption|lia|eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep _ _ m m1 kit keep1);exact globals].
 - intros [w dx] sx Rx msx (grow & pv & cv & mx & fx & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & ->) &
   f0x & fpx & invx & saved & fkx & keep2 & good & mf & hit).
   cbn [fst snd] in *. unfold DriverAstrWantResultAU.returned. rewrite (ret_pc_even SA11_RET_WD) by (vm_compute;intuition congruence).
   assert (result:exists hw,Q.frame09 F FB sv hw mx /\ Q.wres09 w dx cv pv hw).
   { destruct w as [[[[i n] z] ds]|];cbn [DriverAstrWantResultAU.number DriverAstrWantSlotAU.frame DriverAstrWantResultAU.handle] in *.
     - exists (wz n);split;[exact saved|]. destruct hit as [pos rest];exact (conj pos (conj eq_refl rest)).
     - destruct (RealOutFrameAU.open_frame F FB sv mx (ex_intro _ l1 (ex_intro _ j1 saved))) as (hw & l2 & j2 & fr2 & cell2 & _).
       exists hw;split;[exact (conj (ex_intro _ l1 (ex_intro _ j1 saved)) cell2)|exact hit]. }
   destruct result as (hw & saved' & source).
   eapply (DriverAstrDefQueryLinkAU.read resv F FB R d m sv Rx dx sx mx cv hw pv);first [eassumption|idtac].
   + exact (conj fpx (conj invx (conj saved' fkx))).
   + eapply ASpPresSAU.presFA_trans;[exact keep1|exact keep2].
   + exact (conj room (conj gz (conj mf good))).
Qed.
