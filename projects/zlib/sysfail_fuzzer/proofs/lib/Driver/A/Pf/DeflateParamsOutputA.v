(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsScopeA DeflateParamsOpenA
  DeflateParamsRegionA DeflateParamsBoundA DeflateParamsFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmNoteRetSA ArmFrameKitSA AFpZoneSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsBodyA.
Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.
Module Region:=DeflateParamsRegionA.
Section Output.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma room d0 k d : Q.room04 d0 k d -> 0<=k<=61 -> d_pc d<=d_fe d /\ d_out_bytes d+239<2^63.
Proof.
 intros (((pc & ticks & out) & prog) & gz & mf & di) kr.
 pose proof (ArmKitPA.mf_pcA _ _ _ mf). pose proof (ArmKitPA.mf_feA _ _ _ mf). pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf).
 unfold ARM_OUT_MAX,ARM_NOTES_MAX in out;lia.
Qed.
Lemma after F FB R d0 d s m c sv hw slot pv so oc outl w40 w56 p q rcw s7 s8 s9 s10 s11 ret k line r sx Rx ms z ds n :
 Q.ctx04 resv F FB sv -> DeflateParamsScopeA.frame F FB R d s m c sv hw p q -> Q.held04 d slot z ds n ->
 nthN slot (pws c) 0=pv -> 0<so<2^64 -> rw_cells psegsAS m SA4_SCOUT [C8(wz so)] ->
 (oc<=Q.CAPN04)%N -> 0<=zlength outl<=Z.of_N oc ->
 DeflateParamsBoundA.Native.zs_cursorsA m pv 0 0 (so+zlength outl) (Z.of_N oc-zlength outl) ->
 rw_cells psegsAS m so [CB (length outl) (to_bytes outl)] ->
 rw_cells psegsAS m (ac_s1 F+40) (DeflateParamsOpenA.saved pv w40 (wz (Z.of_N oc)) w56 (wz(pv+32))) ->
 Forall (fun b=>0<=b<256) outl -> Q.room04 d0 k d -> 0<=k<=61 -> 0<=zlength line<=239 -> ret_pc (wz ret)=wz ret ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R Rx ->
 Note.note_postA LR HP AI (arm_ctxA F FB) d c line m (ac_s1 F) (wz ret) (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz (V_A F)) rcw (wz pv) s7 s8 s9 s10 s11 r sx Rx ms ->
 Q.nt_post04 AI DeflateParamsBoundA.bounded F FB R d0 d m sv hw slot pv so oc outl w40 w56 p q rcw s7 s8 s9 s10 s11 ret k (snd r) sx Rx ms.
Proof.
 intros ctx old held ptr out global cap size curs bytes saved typed budget kr nline even grow post.
 destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & fx & mx &
   -> & f0x & eq & invx & prx & mu & wm & above).
 pose proof ctx as (ok & top & fake & _). pose proof old as (fp & inv & _). pose proof budget as (arm & gz & mf & di).
 pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
 destruct (room d0 k d budget kr) as (pc & ob).
 assert (oclim:Z.of_N oc<=16384) by (change (oc<=16384)%N in cap;lia).
 pose proof (Region.note_region resv F FB R d s m c sv slot z ds n pv so outl ctx inv held ptr (conj out global) ltac:(lia)) as range.
 destruct (Region.fields _ F m mx pv so oc outl w40 w56 range mu wm above global curs bytes saved) as (gc' & curs' & bytes' & saved').
 assert (fp':fpA (arm_ctxA F FB) Rx) by (eapply AFpZoneSA.fpA_fpk_minvc;[exact site|exact inv|exact grow|exact fp]).
 set (c':=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line))) in *.
 pose proof (DeflateParamsFrameA.vm_after resv _ F FB R Rx d (snd r) s sx m mx c c' sv hw p q ctx old fp' invx prx above) as new.
 assert (handles:d_h (snd r)=d_h d).
 { rewrite eq;unfold Note.vnote_dA;destruct (d_terse d);[reflexivity|destruct (262144 <? d_out_written d+zlength line);reflexivity]. }
 split;[exact grow|]. exists y10,fx,mx. split;[unfold Q.ret04;rewrite even;do 16 eexists;reflexivity|].
 split;[exact f0x|]. split.
 - exists c',z,ds,n. split;[exact new|]. split;[destruct held as [sm mh];split;[exact sm|rewrite handles;exact mh]|].
   split;[unfold c',U_vnote.vnote_vmc;destruct (U_vnote.vnote_emitted c (zlength line));exact ptr|].
   exact (conj out (conj gc' (conj cap (conj size (conj curs' (conj bytes' (conj saved' typed))))))).
 - split;[eapply ArmFrameKitSA.presFA_weakenSA;[|exact prx];intros a w;now right|]. split;[|exact handles].
   split;[exact arm|]. split;[exact gz|]. rewrite eq;split.
   + eapply (ArmKitPA.mf_transA k 1 d0 d);[exact mf|eapply ArmNoteRetSA.mf_vnoteA;lia|lia|lia].
   + exact (ArmNoteRetSA.dinv_vnoteA line d nline ob di).
Qed.
End Output.
