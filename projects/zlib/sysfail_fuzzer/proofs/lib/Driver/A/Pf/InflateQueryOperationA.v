(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require QueryWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require QueryPostA QueryHitA QueryNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require InfResultA InfRunA WantSlotA DriverCloseSiteA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
Import ListNotations.
Local Open Scope Z_scope.
Module W:=QueryWalkA.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.

Definition after (w:option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh): DS -> Monad.M PStateA (Z*DS) :=
 match w with
 | None=>retD 2
 | Some (_,_,_,ist)=>let mark:=InflateApi2.inflateMark_m ist in
     bindD (znote psa_so set_so_psa (QueryNoteA.line mark)) (fun _=>retD (if mark =? -65536 then 1 else 0))
 end.
Theorem operation_21 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 21%N.
Proof.
 intros native. unfold DriverOperationsA.operation,arm_stmtSAx.
 intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
   ctx top fake fp (c & inv) len df fk di room bits reserve -> -> f0 files gz kit.
 pose proof room as ((pc & ticks & bytes) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in bytes.
lazymatch goal with |- _ _ _ _ _ ?ms => change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R
   (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf (amallocD resv) afreeD psa_so set_so_psa) after d) s (QueryPostA.final F FB R d m sv) ms) end.
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. eapply W.entry. apply ExecF.evtF_done.
 unfold bindD. eapply I.implMDA_bind.
 - eapply (InfRunA.call F FB R d s m c (wz W.wi) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB))
   (wz (V_A F)) (wz 2) (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 fr fc lo mid sv resv native a2 a3 a4 a5 a6 a7);
   first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact di|exact kit|exact prog|exact f0|lia].
 - intros [w dx] sx Rx msx (grow & pv & cx & mx & fx & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & ->) &
      f0x & fpx & invx & df' & fkx & keep & good & mf & found).
   cbn [fst snd] in *. destruct w as [[[[i n] z] ist]|];cbn [after InfResultA.handle InfResultA.number WantSlotA.frame] in *.
   + destruct found as (pos & small & nr & slot & addr). subst pv.
     pose proof (vw_cur _ (di_wf _ good)) as range. pose proof (mf_out_bytesA _ _ _ mf) as out.
     eapply (QueryHitA.found F FB R d m sv Rx dx sx mx cx lo mid (wz W.wi) y5 y6 y7 y11 y12 y13 y14 y15 y16 y17
       (wz FB) s7 s8 s9 s10 y28 y29 y30 y31 frx fx i n z ist);
       first [exact ctx|exact top|exact fake|exact len|exact fpx|exact invx|exact df'|exact fkx|exact f0x|exact grow|exact keep|exact mf|exact small|exact slot|exact pos|lia].
   + subst pv. apply I.implMDA_ret. eapply W.skip. apply ExecF.evtF_done.
     eapply (QueryPostA.done F FB R d m sv 21 2 dx sx Rx mx lo mid);
       first [exact grow|exact f0x|eexists;exact invx|exact df'|exact fkx|exact keep|exact mf|lia].
Qed.
