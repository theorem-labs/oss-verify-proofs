(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerPreparedA SerializerJoinedA SerializerRegionA SerializerRangesA SerializerExitRangesA SerializerReleaseA SerializerStorageA SnapshotPrivateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFkwrInstSA AddrAS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Module D:=SerializerRangesA.
Module E:=SerializerExitRangesA.
Module P:=SerializerPreparedA.
Definition changes F fk loc := if fk=?0 then E.real loc else E.fake (ac_L F) loc.
Record returned {rc:runConstT} F R st LB W m0 m : Prop := {
 heap : AMalloc_iface.AHEAP AI (ac_L F) R st LB m;
 kept : A_serKeptA.ser_keepA LB W m0 m;
 writable : wmono psegsAS m0 m;
 memory : mem_inv psegsAS m;
 shadow : stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A
}.
Section Return.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB:list ABase.ablock).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB).
Local Lemma finish W m0 m m' sav fk loc sp live :
 P.frame F R st LB m0 sav fk loc sp live W m ->
 (forall x, outside W x -> outside (G.base F) x) ->
 munch (changes F fk loc) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
 AMalloc_iface.AHEAP AI (ac_L F) R st LB m' -> (fk=0 -> shz0 psegsAS m' loc 192) ->
 returned F R st LB W m0 m'.
Proof.
 intros [PL HA KP WM MI ST CH UP REC SW TAIL SAV] SUB MU WM1 MI1 H1 ZLOC.
 assert (FLAG:fk<>0 -> ABase.ablk (AFake_iface.fflag (ac_L F) 2 loc) (AFake_iface.fflag (ac_L F) 2 loc+1)).
 { intros N. destruct PL as [(E & _)|(-> & _ & _ & _ & _ & _ & _ & ->)];[contradiction|].
   exact (proj1 (proj2 (proj2 (GzFkwrInstSA.gzv_fake_flag_SA _ _ _ _ _ 2 loc 256 HA (or_introl eq_refl))))). }
 pose proof (E.restore_shadows F K SPE LB CTX fk loc sp live PL FLAG) as [CD UD].
 constructor;[exact H1| |eapply wmono_trans;eassumption|exact MI1|].
 - eapply A_serKeptA.ser_keep_stepA;[exact KP|exact MU|]. intros x X H.
   assert (HP:A_serKeptA.ser_keptA LB (G.base F) x) by (eapply A_serKeptA.ser_kept_sub;[exact SUB|exact H]).
   unfold changes. destruct PL as [(-> & L & S & ->)|(-> & P & M & B & FI & FE & SP & ->)].
   + change (outside (E.real loc) x). eapply (E.protected_real F K SPE LB CTX loc sp);[left;tauto|exact BK|exact X|exact HP].
   + replace (loc=?0) with false by (symmetry;apply Z.eqb_neq;lia).
     eapply E.protected_fake;[exact HA|exact BK|exact M|exact B|exact X|exact HP].
 - pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & _ & _ & MD & _).
   eapply (E.top_stack F K SPE CTX sp loc);[unfold G.placement in PL;tauto|lia| | |].
   + eapply ASpPresSA.shz0_munchA;[exact CH|exact MU|exact CD].
   + eapply ASpPresSA.shz0_munchA;[exact UP|exact MU|exact UD].
   + destruct PL as [(E & -> & _)|(E & _ & _ & _ & _ & _ & -> & _)];[right;apply ZLOC,E|left;reflexivity].
Qed.
Lemma machine W m0 m fk loc sp live
 (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
 (y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31:word)
 (FR:bvmap 5 word)(fc:bv 32):
 P.frame F R st LB m0 (ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fk loc sp live W m ->
 (forall x, outside W x -> outside (G.base F) x) ->
 evtF psegsAS R (fun ms=>exists mf a1, ms=MS
   (mkR ra (wz(ac_sp F)) gp tp y5 y6 y7 s0 s1 y10 a1 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
   FR (ret_pc ra) fc None mf (seg_rom psegsAS) /\ returned F R st LB W m0 mf /\ munch (changes F fk loc) m mf /\ wmono psegsAS m mf)
  (MS (mkR y1 y2 gp tp y5 y6 y7 (wz(ac_sp F)) y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz fk) y19 y20 y21 y22 y23 y24 y25 (wz(shadow_of loc))(wz loc) y28 y29 y30 y31)
   FR (wz A_SER_REL) fc None m (seg_rom psegsAS)).
Proof.
 intros STATE SUB. pose proof STATE as [PL HA KP WM MI ST CH UP REC SW TAIL SAV].
 pose proof (proj1 CTX) as (M32 & LO & ROOM & AB & HI & _). pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (GI & GQ & LOW & SS & WS & _ & _).
 destruct (D.ranges F K SPE LB live fk loc sp CTX PL R FP) as (RL & RS & FRNG & RST).
 destruct (SnapshotPrivateA.word8 m loc (loc+SerializerJoinedA.frame_size fk) loc REC ltac:(lia)
   ltac:(unfold SerializerJoinedA.frame_size;destruct(fk=?0);lia)) as [hdr HD].
 unfold shw in SW.
 destruct PL as [(-> & -> & -> & ->)|(-> & P0 & MD & BK0 & FI & FE & -> & ->)].
 - change (SerializerJoinedA.frame_size 0) with 192 in SW.
   assert (N:nshz (ac_sp F-160-192) 192=24%nat) by
    (apply Nat2Z.inj;rewrite ShzArithA.nshz_val by lia;change (Z.of_nat 24) with 24;Z.div_mod_to_equations;lia).
   rewrite N in SW. destruct (SerializerStorageA.writable24 m _ GQ SW) as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b18 & b19 & b20 & b21 & b22 & b23 & B).
   eapply SerializerReleaseA.ser_rel_realA with (hdr:=hdr)(L:=ac_L F)(LB:=LB)(st:=st);
     try eassumption;try solve [unfold ARM_STACK_A in *;Z.div_mod_to_equations;lia|eapply rng_sub;[exact RL|lia|lia]].
   intros mf a1 MU GR MM HH ZERO. exists mf,a1;split;[reflexivity|].
   pose proof (ShadowKitA.wmono_grow psegsAS _ _ GR) as WM1.
   split;[|exact(conj MU WM1)]. eapply finish;[exact STATE|exact SUB|exact MU|exact WM1|exact MM|exact HH|].
   intros _. eapply E.zero_frame;[lia|Z.div_mod_to_equations;lia|exact ZERO].
 - assert (POS:loc<>0) by lia. specialize (FRNG POS) as [RF RQ]. specialize(TAIL POS).
   assert (SCH:SerializerJoinedA.frame_size loc=256) by
     (unfold SerializerJoinedA.frame_size;destruct (Z.eqb_spec loc 0);lia). rewrite SCH in SW.
   assert (N:nshz loc 256=32%nat) by
    (apply Nat2Z.inj;rewrite ShzArithA.nshz_val by lia;change (Z.of_nat 32) with 32;Z.div_mod_to_equations;lia).
   rewrite N in SW. destruct (SerializerStorageA.writable32 m _ GQ SW) as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b18 & b19 & b20 & b21 & b22 & b23 & b24 & b25 & b26 & b27 & b28 & b29 & b30 & b31 & B).
   destruct (GzFkwrInstSA.gzv_fake_flag_SA _ _ _ _ _ 2 loc 256 HA (or_introl eq_refl)) as (FL & RG & FA & FT & FS & _).
   specialize (FS (G.block loc) (or_introl eq_refl)). change (AFake_iface.fflag (ac_L F) 2 loc +1<=loc \/ loc+256<=AFake_iface.fflag (ac_L F) 2 loc) in FS.
   assert (FSH:AFake_iface.fflag (ac_L F) 2 loc+1<=shadow_of loc \/ shadow_of loc+32<=AFake_iface.fflag (ac_L F) 2 loc) by
   (clear - FA BK0 TL TH;rewrite ShzArithA.shadow_of_div;unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,SHB in *;Z.div_mod_to_equations;lia).
   eapply (SerializerReleaseA.ser_rel_fakeA AI GzFkwrInstSA.gzv_frel_SA) with (hdr:=hdr)(L:=ac_L F)(LB:=LB)(st:=st);
      first [eassumption|solve [unfold ARM_STACK_A,ABase.ablk,ABase.AIMG_HI in *;lia]|idtac].
   intros mf a1 MU GR MM HH. exists mf,a1;split;[reflexivity|].
   pose proof (ShadowKitA.wmono_grow psegsAS _ _ GR) as WM1.
   assert (M:munch (changes F loc loc) m mf) by
     (unfold changes;replace (loc=?0) with false by (symmetry;apply Z.eqb_neq;lia);exact MU).
   split;[|exact(conj M WM1)]. eapply finish;[exact STATE|exact SUB|exact M|exact WM1|exact MM|exact HH|contradiction].
Qed.
End Return.
