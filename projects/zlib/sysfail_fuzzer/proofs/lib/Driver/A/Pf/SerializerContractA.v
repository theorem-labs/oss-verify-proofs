(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerRangesA SerializerExitRangesA SerializerReturnA SerializerPreparedA SerializerRestoreA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA A_vnvA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module G:=SerializerRegionA.
Module P:=SerializerPreparedA.
Module T:=SerializerReturnA.
Module E:=SerializerExitRangesA.
Definition scope_subset F : forall x, outside (G.dict F) x -> outside (G.base F) x.
Proof. intros x O. unfold G.dict,G.base,A_vnvA.vnv_entW in *. cbn [app outside] in *;tauto. Qed.
Section Caller.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(d:DS)(st:PStateA)(m0:mem)(c:vmc)(LA LBL:list (AsanCtrl.aptr * Z * Z)%type)(errv:word).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(MO:MemInvAo LR HP AI F R d st m0 c LA LBL errv).
Let LB:=LBa F LA LBL.
Local Ltac facts :=
  pose proof (proj1 CTX) as (A & L & W & B & HI & _ & _ & _ & FK & _);
  pose proof (@ATOP_lo rc) as TL;pose proof (@ATOP_hi rc) as TH;
  unfold G.base,A_vnvA.vnv_entW,G.slot,SA_TR_SER in *;cbn [disjoint_from outside];
  unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,ARM_STACK_A,SHB in *;
  rewrite ?ShzArithA.shadow_of_div in *; unfold SHB in *;repeat split;try exact I;Z.div_mod_to_equations;lia.
Lemma clean_dictionary m : A_serKeptA.ser_keepA LB (G.base F) m0 m -> SerializerRestoreA.dictionary_storage m.
Proof.
 intros KE. pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & bs & B) & _).
 exists bs. eapply ASpPresSA.rw_cells_munchD;[exact B|eapply A_serKeptA.ser_keep_munchA;exact KE|].
 change (disjoint_from (G.base F) AddrAS.d_ser_win 32768). clear KE MO B. facts.
Qed.
Lemma base_slot a : G.slot F<=a<G.slot F+20 -> outside (G.base F) a.
Proof. intros H;facts. Qed.
Lemma correct m : T.returned F R (psa_m st) LB (G.dict F) m0 m -> SerializerRestoreA.dictionary_storage m ->
 MemInvA LR HP AI F R d st m /\ presFA AI F (SA_ser_callS.winSerSA F) m0 m /\
 (forall a, G.slot F<=a<G.slot F+20 -> m(wa(shadow_of a))=m0(wa(shadow_of a)) /\
 (wview psegsAS m0 (wa(shadow_of a))<>None -> wview psegsAS m (wa(shadow_of a))<>None)).
Proof.
 intros [H KP WM MI SZ] BUF. destruct (SerializerRestoreA.gz_return_restoreSA LR HP AI LibRepFullA.lib_lawsA_full F K SPE R d st c LA LBL errv m0 m CTX MO KP WM MI H SZ BUF) as (MC & PP & SH).
 split;[exists c;exact MC|auto].
Qed.
Lemma correct_bad m : T.returned F R (psa_m st) LB (G.base F) m0 m ->
 MemInvA LR HP AI F R d st m /\ presFA AI F (winVA F) m0 m.
Proof.
 intro RET. pose proof RET as [H KP WM MI SZ]. assert (RW:T.returned F R (psa_m st) LB (G.dict F) m0 m).
 { constructor;try assumption. intros x XR Y. apply KP;[exact XR|eapply A_serKeptA.ser_kept_sub;[apply scope_subset|exact Y]]. }
 destruct (correct m RW (clean_dictionary m KP)) as [MC [PR SH]]. split;[exact MC|].
 assert (RAW:forall a, 0<=a<2^64 -> G.slot F<=a<G.slot F+20 -> m(wa a)=m0(wa a) /\
   (wview psegsAS m0 (wa a)<>None -> wview psegsAS m (wa a)<>None)).
 { intros a A B. split;[apply KP;[exact A|left;apply base_slot;exact B]|exact(WM _)]. }
 assert (RG:forall a, {G.slot F<=a<G.slot F+20}+{~(G.slot F<=a<G.slot F+20)}).
 { intros a. destruct (Z_le_dec (G.slot F) a),(Z_lt_dec a (G.slot F+20));[left|right|right|right];lia. }
 intros a A C. destruct C as [[X N]|[C|[(b & I & X & N)|[C|(x & X & N & ->)]]]].
 - destruct (RG a) as [Y|Y];[exact(RAW _ A Y)|]. apply PR;[exact A|left;split;[exact X|]]. unfold SA_ser_callS.winSerSA;tauto.
 - apply PR;[exact A|right;left;exact C].
 - destruct (RG a) as [Y|Y];[exact(RAW _ A Y)|]. apply PR;[exact A|right;right;left;exists b;split;[exact I|split;[exact X|]]].
   unfold SA_ser_callS.winSerSA;tauto.
 - apply PR;[exact A|right;right;right;left;exact C].
 - destruct (RG x) as [Y|Y];[exact(SH _ Y)|]. apply PR;[exact A|right;right;right;right;exists x;split;[exact X|split;[|reflexivity]]].
   unfold SA_ser_callS.winSerSA;tauto.
Qed.
Lemma bad m fk loc sp live 
 (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
 (y1 y2 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31:word)
 (FR:bvmap 5 word)(fc:bv 32) :
 P.frame F R (psa_m st) LB m0 (ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fk loc sp live (G.base F) m -> frm0 fc ->
 evtF psegsAS R (SA_ser_callS.ser_badpostSA LR HP AI F R m0 d st ra (wz(ac_sp F)) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
 (MS (mkR y1 y2 gp (wz RATP_A) y5 y6 y7 (wz(ac_sp F)) y9 (wz 1) y11 y12 y13 y14 y15 y16 y17 (wz fk) y19 y20 y21 y22 y23 y24 y25 (wz(shadow_of loc))(wz loc) y28 y29 y30 y31) FR (wz A_SER_REL) fc None m (seg_rom psegsAS)).
Proof.
 intros PF FC .
 pose proof (proj1 CTX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
 pose proof MO as (_ & _ & _ & _ & _ & H0 & _).
 pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m0 H0 FKA) as BK.
 eapply evtF_mono;[eapply T.machine;[exact CTX|exact FP|exact BK|exact PF|auto]|].
 intros ms (mf & a1 & -> & RT & MU & WM).
 destruct (correct_bad mf RT) as [MC PR]. unfold SA_ser_callS.ser_badpostSA. do 17 eexists. split;[reflexivity|auto].
Qed.
Lemma supported m fk loc sp live stream
 (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
 (y1 y2 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31:word)
 (FR:bvmap 5 word)(fc:bv 32) :
 P.frame F R (psa_m st) LB m0 (ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fk loc sp live (G.dict F) m -> frm0 fc ->
 SA_ser_callS.PS_cellsNSA m F stream -> SerializerRestoreA.dictionary_storage m ->
 evtF psegsAS R (SA_ser_callS.ser_postSA LR HP AI F R m0 stream d st ra (wz(ac_sp F)) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
 (MS (mkR y1 y2 gp (wz RATP_A) y5 y6 y7 (wz(ac_sp F)) y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 (wz fk) y19 y20 y21 y22 y23 y24 y25 (wz(shadow_of loc))(wz loc) y28 y29 y30 y31) FR (wz A_SER_REL) fc None m (seg_rom psegsAS)).
Proof.
 intros PF FC PS BUF.
 pose proof (proj1 CTX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
 pose proof MO as (_ & _ & _ & _ & _ & H0 & _).
 pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m0 H0 FKA) as BK.
 eapply evtF_mono;[eapply T.machine;[exact CTX|exact FP|exact BK|exact PF|apply scope_subset]|].
 intros ms (mf & a1 & -> & RT & MU & WM).
 pose proof PF as [PL H _ _ _ _ _ _ _ _ _ _].
 destruct (E.restore_cells F K SPE LB CTX fk loc sp live R (psa_m st) m PL H) as [DS DB].
 destruct BUF as [bs BUF]. assert (BF:SerializerRestoreA.dictionary_storage mf).
 { exists bs. eapply ASpPresSA.rw_cells_munchD;[exact BUF|exact MU|exact DB]. }
 destruct (correct mf RT BF) as [MC [PR SH]].
 assert (PSF:SA_ser_callS.PS_cellsNSA mf F stream) by (eapply ASpPresSA.rw_cells_munchD;[exact PS|exact MU|exact DS]).
 unfold SA_ser_callS.ser_postSA. do 17 eexists. split;[reflexivity|auto 8].
Qed.
End Caller.
