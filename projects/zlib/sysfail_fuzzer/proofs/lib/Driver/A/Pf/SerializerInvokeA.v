(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerJoinedA SerializerPreparedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameEntSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module G:=SerializerRegionA.
Module J:=SerializerJoinedA.
Module P:=SerializerPreparedA.
Section Entry.
Context {rc:runConstT}.
Lemma invoke (Q:machine_state->Prop) F K SPE R d st c LA LBL errv m0 kind
  (ra gp t0 t1 t2 s0 s1 pv n out a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (FR:bvmap 5 word)(fc:bv 32) :
 spctx_okSA F K SPE -> fpA F R -> MemInvAo LR HP AI F R d st m0 c LA LBL errv ->
 (forall fk loc sp live md (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31:word),
  P.frame F R (psa_m st) (LBa F LA LBL) m0 (ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fk loc sp live (G.base F) md ->
  rw_cells psegsAS md (shadow_of loc) ser_shpatA ->
  evtF psegsAS R Q
   (MS (mkR y1 (wz sp) gp (wz RATP_A) y5 y6 y7 (wz(ac_sp F))(wz(ac_sp F-160))
    y10 y11 (wz 5) y13 y14 y15 y16 y17 (wz fk) out pv n (wz(kind+ -1)) (wz SHB) s8 s9 (wz(shadow_of loc))(wz loc) y28 y29 y30 y31)
   FR (wz A_SER_DISP) fc None md (seg_rom psegsAS))) ->
 evtF psegsAS R Q
  (MS (mkR ra (wz(ac_sp F)) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz kind) pv n out a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
   FR (wz A_SER) fc None m0 (seg_rom psegsAS)).
Proof.
 intros CTX FP MO CONT.
 pose proof (proj1 CTX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
 pose proof MO as (_ & _ & _ & _ & _ & H0 & _).
 pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m0 H0 FKA) as BK.
 eapply evtF_cut;[eapply J.enter;[exact CTX|exact FP|exact MO]|].
 intros ms (fk & loc & sp & live & me & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & -> & J0).
 eapply evtF_cut;[eapply P.poison with (sav:=ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);[exact CTX|exact FP|exact BK|reflexivity|exact J0]|].
 intros ms (md & z10 & z11 & z13 & z14 & z15 & z16 & -> & PF & SC);eapply CONT;eassumption.
Qed.
End Entry.
