(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryMarkAU DriverAstrQueryNoteAU DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryMarkA QueryPostA QueryNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState.
Import ListNotations.
Local Open Scope Z_scope.
Module W:=QueryWalkA.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.

Section Tail.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0:ExecF.footprint) (d0:DS) (m0:mem) (sv:list word).
#[local] Abbreviation final:=(DriverAstrQueryPostAU.final F FB R0 d0 m0 sv).
Variables (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (lo mid:list BvBase.byte).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation VM:=(wz (V_A F)).
Variables (idx:N) (n:Z) (z:ZIface.zstrm) (ist:InflateState.inflate_state).
Let val:=InflateApi2.inflateMark_m ist.
Let code:=if val =? -65536 then 1 else 0.
Let pv:=nthN idx (pws c) 0.
Theorem found : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc DriverAstrRepAU.rep HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc ->
  d_pc d<=d_fe d -> d_out_bytes d+239<2^63 -> A.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F FB) m0 m -> mfSA 21 d0 d ->
  (idx<16)%N -> nthN idx (d_h d) h_empty={|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ist);h_n:=n|} -> 0<pv<2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
   (bindD (znote psa_so set_so_psa (DriverAstrQueryNoteAU.line val)) (fun _=>retD code) d) s final
   (W.state F FB m t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc (wz 2) ra (wz pv) a1 a2 (ret_pc (wz W.wi))).
Proof.
 intros ctx top fake len fp inv df fk f0 pc room grown pres mf hi entry pos.
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply W.found;[exact pos|].
 eapply ExecF.evtF_cut.
 { eapply (DriverAstrQueryMarkAU.call F FB R d s m c lo mid sv ctx top fake len fp inv df fk pc
     (wz W.mark) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB))
     (wz FB) (wz 2) s6 s7 s8 s9 s10 VM t3 t4 t5 t6 fr fc idx n z ist);
     first [exact hi|exact entry|exact f0|vm_compute;reflexivity]. }
 intros ms (bound & m1 & fc1 & (j5 & j6 & j7 & j11 & j12 & j13 & j14 & j15 & j16 & j17 & j28 & j29 & j30 & j31 & ->) &
  f1 & ci1 & df1 & fk1 & p1).
 eapply W.output. apply ExecF.evtF_done.
 unfold bindD. eapply I.implMDA_bind.
 - apply (DriverAstrQueryNoteAU.call F FB R d s m1 c lo mid sv val j5 j6 j7 j13 j14 j15 j16 j17 s6 s7 s8 s9 s10 j28 j29 j30 j31 fr fc1);
   assumption.
 - intros [u dx] sx Rx msx (grow2 & mx & fx & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx &
     -> & f0x & cix & dfx & fkx & px & mfx).
   apply I.implMDA_ret. eapply W.finish;[exact bound|]. intros arg. apply ExecF.evtF_done.
   eapply (DriverAstrQueryPostAU.done F FB R0 d0 m0 sv (21+1) code dx sx Rx mx lo mid);
   first [exact f0x|exact cix|exact dfx|exact fkx|solve [unfold code;destruct (val =? -65536);lia]|solve [lia]|
      eapply A.fpk_trans;[exact grown|exact grow2]|
      eapply ASpPresSAU.presFA_trans;[exact pres|eapply ASpPresSAU.presFA_trans;[exact p1|exact px]]|
      eapply mf_transA;[exact mf|exact mfx|lia|lia]].
Qed.
End Tail.
