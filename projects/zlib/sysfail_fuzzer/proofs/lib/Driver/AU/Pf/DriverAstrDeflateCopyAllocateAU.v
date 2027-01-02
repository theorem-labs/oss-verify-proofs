(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateCopyStateAU DriverAstrRetainedGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrNewStreamStateAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU SAU_A12_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=DeflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateCopyStateA BufferGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InitCallerFrames14A ArmFrameKitSA AFpZoneSAU A_sitesA A_zsiteSAU NewStreamStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.

Module P:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Theorem call {rc:runConstT} resv : C.ZA12_stmt resv LR HP AI DriverAstrDeflateCopyStateAU.granted.
Proof.
 intros F FB R d0 d s m c sv hw idx hn z st pv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
 (ctx & top & fake & len & reserved) (fp & closed & ((lo & mid & frame) & out) & fk) (room & gz & budget & di) f0 src.
 pose proof src as (_ & -> & _). pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) closed) as (LA & LBL & er & inv).
 unfold C.mNS12,arm_regsSAU. eapply K.implMDA_mono.
 - pose proof (DriverAstrRetainedGrantAU.call resv F FB R d s m c 112 0 LA LBL er) as grant.
   unfold DriverAstrRetainedGrantAU.post in grant. rewrite !Z.sub_0_r in grant. eapply grant;first [exact ctx|exact top|exact fake|exact fp|exact inv|exact reserved|reflexivity|lia].
 - intros [ok dx] sx Rx ms (grow & y5 & y6 & y7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mx & -> & common & hull & step).
   pose proof (P.fpk_of_le (ac_L F) R Rx grow) as grown.
   assert (fp':fpA F Rx) by (change (fpA (arm_ctxA F FB) Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]).
   pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _).
   assert (save:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.above F m mx) by (intros B cs low high cell;now apply above).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m mx c LA LBL er lo mid sv LR ctx top fake len inv save pres frame fk) as (df' & fk' & kept).
   pose proof ctx as (_ & _ & _ & high & ceil & _). pose proof top as top';unfold SAU_DS_FRAME in top'.
   assert (out':rw_cells psegsAUS mx (ac_s1 F+112) [C8(wz hn)]) by (apply above;[exact out|lia|change (ac_s1 F+112+8<=2^47);lia]).
   pose proof (vw_cur _ (di_wf _ di)) as cur.
   replace (MState.ret_pc (wz SAU12_RET_ZA)) with (wz SAU12_RET_ZA) by (apply bv_eq;vm_compute;reflexivity).
   cbn [fst snd]. split;[exact grown|]. destruct ok.
   + destruct step as (p & A & -> & -> & block & live & vat & rel & wf & chain & scratch & heap & original & fresh & _).
     destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.granted (arm_ctxA F FB) d s sx R Rx m mx c LA LBL er (ac_s1 F) site inv grow hull common p A vat rel wf chain scratch heap original) as (HA & origin & opened).
     exists (A+16),fc,mx. split;[do 16 eexists;reflexivity|]. split;[exact f0|]. split;[exact kept|].
     split. { split;[exact room|]. split;[exact gz|]. split;[|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zgrantA_dinv;[exact di|lia|exact live]].
       replace 21 with (21+0) by lia. eapply mf_transA;[exact budget|apply FilingModel.granted;lia|lia|lia]. }
     split;[destruct block as (b & _);pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ b);lia|].
     exists d,(VmCells.set_arena c A (mv_live c+128)),p,A,LA,LBL,er,HA,lo,mid.
     repeat first [exact fresh|split;[reflexivity|]|split;[exact opened|]|split;[exact origin|]|split;[exact src|]|split;[exact fp'|]|split;[exact df'|]|split;[exact fk'|]|split;[exact out'|]].
   + destruct step as (-> & -> & vat & chain & scratch & heap & original).
     pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.refused (arm_ctxA F FB) d s sx R Rx m mx c LA LBL er (ac_s1 F) site inv grow hull common vat chain scratch heap original) as reopened.
     exists 0,fc,mx. split;[do 16 eexists;reflexivity|]. split;[exact f0|]. split;[exact kept|].
     split;[exact (conj room (conj gz (conj budget di)))|]. split;[reflexivity|].
     exists c. split;[exact fp'|]. split;[apply MemInvAc_iff;now exists LA,LBL,er|].
     split;[split;[now exists lo,mid|exact out']|exact fk'].
Qed.
