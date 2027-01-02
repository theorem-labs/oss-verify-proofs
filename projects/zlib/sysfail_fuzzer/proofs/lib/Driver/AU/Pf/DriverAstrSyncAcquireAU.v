(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfResultAU DriverAstrInfRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A22_proof SAU_A22_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfResultA InfRunA WantSlotA DriverRuntimeKitA DriverCloseSiteA DriverOperationsA.
Import ListNotations. Local Open Scope Z_scope.
Module W:=SAU_A22_walk. Module P:=SAU_A22_proof.
Theorem acquire {rc:runConstT} resv:
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> P.WI22_stmt resv DriverAstrRepAU.rep HP AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Proof.
 intros native F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc
  (ctx & top & fake & len & reserve) (c & fp & inv & (lo & mid & df) & fk) (room & gz & _ & di) kit f0.
 pose proof room as ((pc & ticks & bytes) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in bytes.
 unfold P.mWI22,arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfRunAU.call F FB R d s m c (wz W.SAU22_RET_WI) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB))
   (wz FB) (wz 2) s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6 fr fc lo mid sv resv native a2 a3 a4 a5 a6 a7);
   first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact di|exact kit|exact prog|exact f0|lia].
 - intros [w dx] sx Rx ms (grow & pv & cx & mx & fx & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y22 & y17 & y28 & y29 & y30 & y31 & frx & ->) &
      f0x & fpx & invx & df' & fkx & keep & good & mf & found).
   unfold P.wi_post22;cbn [fst snd]. split;[exact grow|]. exists pv,fx,mx,cx.
   split.
   + unfold P.ret22,arm_regsSAU. exists (wz W.SAU22_RET_WI),y5,y6,y7,y11,y12,y13,y14,y15,y22,y17,y28,y29,y30,y31,frx;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.returned. replace (MState.ret_pc (wz W.SAU22_RET_WI)) with (wz W.SAU22_RET_WI) by (apply bv_eq;vm_compute;reflexivity);reflexivity.
   + split;[exact f0x|]. split;[split;[exact fpx|];split;[exact invx|];split;[exists lo,mid;exact df'|exact fkx]|].
     split;[exact keep|]. split;[split;[exact room|];split;[exact gz|];split;[eapply ArmKitPA.mf_monoA;[exact mf|lia]|exact good]|].
     destruct w as [[[[i n] z] ist]|];cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.number] in *;[|exact found].
     destruct found as (pos & small & nr & slot & ptr);exact (conj pos (conj small (conj slot ptr))).
Qed.
