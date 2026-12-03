(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushCursorRunAU DriverAstrInflatePushKeepFinalAU DriverAstrSerializationFrameAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushCursorRunAU DriverAstrInflatePushFlagCallAU
  InflatePushCursorFrameA InflatePushCursorLayoutA InflatePushKeepHeaderA DriverAstrInflatePushKeepFinalAU InflatePushKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA ArmFrameKitSA.
Import ListNotations. Local Open Scope Z_scope.
Theorem remaining {rc:runConstT} resv (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushCursorRunAU.remaining resv.
Proof.
  intros F FB R0 d0 m0 sv R d s m hw pv slot hn z ist inp outp bytes cap fl dc mx cx
    ctx grow state room src buffers draw kit prior before setup st' zr dm Rm mm dh sh Rh mh
    header (fp & handle & space & data) (carried & progress & valid & prog & ticks) retained signed.
  set (G:=arm_ctxA F FB) in *.
  set (stored:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.write_fields
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorLayoutA.writes F pv inp outp bytes cap) mx) in *.
  pose proof state as (_ & _ & _ & fake).
  pose proof src as (_ & _ & small & _ & _ & pointer).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepHeaderA.prepare resv F FB sv R mx stored cx slot hn pv bytes cap fl (wz (ac_sp F)) (wz FB) (wz (shadow_of FB))
    (wz FB) st' zr dm Rm mm dh sh Rh mh ctx small pointer handle fake kit setup carried header)
    as ((v & closed & selected) & (lo & mid & real) & final_fk & final_kit).
  pose proof (DriverAstrSerializationFrameAU.cells _ _ _ _ _ _ _ _ _ closed retained) as strong_closed.
  destruct carried as (grown & saved & _ & spills).
  assert (total:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rh) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact grow|exact grown]).
  assert (client:presFA AI G (winArmSAU F FB) m0 (ms_mem mh)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.presFA_trans23;[exact prior|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.presFA_trans23;[exact before|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;
      [|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.presFA_trans23;[exact setup|exact saved]]. intros a inside;now right. }
  destruct data as (located & contents & typed & size & _).
  destruct header as (_ & _ & _ & _ & _ & _ & _ & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & rounding & machine).
  change (mh=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepA.at_header F (ms_mem mh) pv fl zr (wz (ac_sp F)) (wz FB) (wz (shadow_of FB)) (wz FB)
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc) in machine.
  rewrite machine.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepFinalAU.run F FB sv resv native R0 Rh d0 dh m0 (ms_mem mh) sh v lo mid pv outp fl zr 30
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx fp strong_closed valid prog ticks real final_fk
    final_kit located size contents typed spills signed rounding ltac:(lia) progress total client selected).
Qed.
