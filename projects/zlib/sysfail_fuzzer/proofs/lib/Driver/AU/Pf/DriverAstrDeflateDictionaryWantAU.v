(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateDictionaryBodyA DeflateDictionaryWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantResultA WantDefRunA WantSlotA DriverRuntimeKitA DriverCloseSiteA DriverOperationsA.
Import ListNotations. Local Open Scope Z_scope.
Module W:=DeflateDictionaryWalkAU. Module P:=DeflateDictionaryBodyA.
Theorem acquire {rc:runConstT} resv:
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> P.WANT6_stmt resv DriverAstrRepAU.rep HP AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Proof.
 intros native F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
  (ctx & top & fake & len & reserve) (c & fp & inv & (lo & mid & df) & fk) di (room & gz & _) kit f0.
 pose proof room as ((pc & ticks & bytes) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in bytes.
 unfold P.want6,arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantDefRunAU.call F FB R d s m c (wz W.SA6_RET_WD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB))
   (wz FB) (wz 2) s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6 fr fc lo mid sv resv native a2 a3 a4 a5 a6 a7);
   first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact di|exact kit|exact prog|exact f0|lia].
 - intros [w dx] sx Rx ms (grow & pv & cx & mx & fx & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & ->) &
      f0x & fpx & invx & df' & fkx & keep & good & mf & found).
   unfold P.want_post6;cbn [fst snd]. split;[exact grow|]. exists pv,fx,mx,cx.
   split.
   + unfold P.ret6,arm_regsSAU. exists (wz W.SA6_RET_WD),y5,y6,y7,y11,y12,y13,y14,y15,y16,y17,y28,y29,y30,y31,frx;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned. replace (MState.ret_pc (wz W.SA6_RET_WD)) with (wz W.SA6_RET_WD) by (apply bv_eq;vm_compute;reflexivity);reflexivity.
   + split;[exact f0x|]. split;[split;[exact fpx|];split;[exact invx|];split;[exists lo,mid;exact df'|exact fkx]|].
     split;[exact good|]. split;[exact keep|]. split;[exact (conj room (conj gz mf))|].
     destruct w as [[[[i n] z] ist]|];cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number] in *;[|exact found].
     destruct found as (pos & small & nr & slot & ptr);exact (conj pos (conj small (conj slot ptr))).
Qed.
