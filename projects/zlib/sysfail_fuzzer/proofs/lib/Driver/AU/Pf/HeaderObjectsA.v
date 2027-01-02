(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderNewTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation ablk3 := (aptrA*Z*Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderRangesA.
Section Register.
Context {rc:runConstT}.
Lemma from_blocks F R base lb ps (d:DS) s m pre (p:aptrA) A (gh:gz_header) exa nma cma :
 let ex:=gzh_extra gh in let nm:=gzh_name gh in let cm:=gzh_comment gh in
 let hid:=zt_next_hid (d_t d) in
 AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F (pre++base) lb) m ->
 LR m d ps base lb -> actx_siteA F ->
 a8A_bufsA pre (p,A,96) m ex nm cm exa nma cma ->
 (forall HA, 0<A+16 -> (A+16) mod 8=0 -> A+16+2^8<=2^64 ->
   ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA hid 1) ex exa ->
   ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA hid 2) nm nma ->
   ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA hid 3) cm cma ->
   ZtRepA.gzh_cellsA m HA hid (A+16) gh) ->
 exists HA, HA hid=Some (A+16) /\ 0<hid
 /\ ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA hid 1) ex exa
 /\ ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA hid 2) nm nma
 /\ ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA hid 3) cm cma
 /\ LibRepFullA.librepFullAH HA m (sd_t d (snd (zt_new_head (d_t d) gh))) ps (pre++base) lb
 /\ zt_heads (snd (zt_new_head (d_t d) gh)) = zt_heads (d_t d) ++ [(hid,gh)]
 /\ ~In hid (map fst (zt_heads (d_t d))) /\ ~In hid (map fst (zt_ibufs (d_t d))).
Proof.
 intros ex nm cm hid HP [HA2 LXd] AOK BUFS layout.
 pose proof LXd as (_ & _ & _ & _ & _ & L4 & _ & _ & _ & ZTI & _).
    pose proof ZTI as ((HF & H1) & IB & _).
    assert (NIH : ~ In hid (map fst (zt_heads (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k g] & Ek & He). rewrite Forall_forall in HF.
      specialize (HF _ He). cbn [fst] in Ek, HF. subst hid. lia. }
    assert (NIB : ~ In hid (map fst (zt_ibufs (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k b] & Ek & He). cbn [fst] in Ek. subst k. exact (NIH (IB _ _ He)). }
    assert (HD1 : zt_heads (snd (zt_new_head (d_t d) gh)) = zt_heads (d_t d) ++ [(hid, gh)]).
    { unfold zt_new_head. cbn [snd zt_heads]. apply HeaderNewTableA.hd_update_freshLA. exact NIH. }
    assert (HID0 : 0 < hid) by (subst hid; lia).
    destruct BUFS as (qe & qn & qc & EPRE & OE & ON & OC).
    assert (INH : In (p, A, 96) pre)
      by (rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    assert (SUBE : forall b, In b qe -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBN : forall b, In b qn -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBC : forall b, In b qc -> In b pre) by (intros b Hb; rewrite EPRE; apply in_or_app; left; exact Hb).
    pose proof (blkA_range AI _ _ _ F (pre++base) lb m (p,A,96) HP (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_or_app _ _ _ (or_introl INH))))))) as (BR & _ & HTOP).
    assert (live: In (to_ablock(p,A,96)) (LBa F (pre++base) lb)) by
      (apply In_LBa_l;apply in_or_app;right;apply in_or_app;left;apply in_or_app;now left).
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p A 96 HP live) as (_ & (_ & _ & _ & H16) & _).
    pose proof (ABase.ablk_lin _ _ BR) as [HA16 _]. unfold ABase.AIMG_HI in HA16. cbn [ab3_addr ab3_size fst snd] in HA16, HTOP, H16.
    set (HA' := fun k => if k =? hid then Some (A + 16)
                         else if k =? ZtRepA.hkeyA hid 1 then (if osomeA ex then Some exa else HA2 k)
                         else if k =? ZtRepA.hkeyA hid 2 then (if osomeA nm then Some nma else HA2 k)
                         else if k =? ZtRepA.hkeyA hid 3 then (if osomeA cm then Some cma else HA2 k)
                         else HA2 k).
    assert (HA'0 : HA' hid = Some (A + 16)) by (unfold HA'; rewrite Z.eqb_refl; reflexivity).
    assert (HA'1 : HA' (ZtRepA.hkeyA hid 1) = if osomeA ex then Some exa else HA2 (ZtRepA.hkeyA hid 1)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 1) hid)) by (unfold ZtRepA.hkeyA; lia). rewrite Z.eqb_refl.
      reflexivity. }
    assert (HA'2 : HA' (ZtRepA.hkeyA hid 2) = if osomeA nm then Some nma else HA2 (ZtRepA.hkeyA hid 2)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 2) hid)) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 2) (ZtRepA.hkeyA hid 1))) by (unfold ZtRepA.hkeyA; lia).
      rewrite Z.eqb_refl. reflexivity. }
    assert (HA'3 : HA' (ZtRepA.hkeyA hid 3) = if osomeA cm then Some cma else HA2 (ZtRepA.hkeyA hid 3)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) hid)) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) (ZtRepA.hkeyA hid 1))) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) (ZtRepA.hkeyA hid 2))) by (unfold ZtRepA.hkeyA; lia).
      rewrite Z.eqb_refl. reflexivity. }
    assert (AGR : forall k, k <> hid -> k <> ZtRepA.hkeyA hid 1 -> k <> ZtRepA.hkeyA hid 2 -> k <> ZtRepA.hkeyA hid 3 ->
                    HA' k = HA2 k).
    { intros k N0 N1 N2 N3. unfold HA'. rewrite (proj2 (Z.eqb_neq k hid) N0), (proj2 (Z.eqb_neq k _) N1),
        (proj2 (Z.eqb_neq k _) N2), (proj2 (Z.eqb_neq k _) N3). reflexivity. }
     
    assert (OBP : forall q o a key, obufA q o a m -> HA' key = (if osomeA o then Some a else HA2 key) ->
                    ZtRepA.obuf_ptrA HA' key o a).
    { intros q [l|] a key OB HK; [exact HK| exact (proj2 OB)]. }
    assert (OBF : forall q o a key, (forall b, In b q -> In b pre) -> obufA q o a m ->
                    HA' key = (if osomeA o then Some a else HA2 key) -> ZtRepA.obuf_cellsA m (pre ++ base) HA' key o).
    { intros q [l|] a key SUB OB HK; [| exact I].
      destruct (obufA_facts F R s pre base lb m q (Some l) a HP AOK SUB OB ltac:(discriminate))
        as (b & Eq & Hb & Ea & Sb & B0 & BT).
      destruct OB as (pb & Ab & Eq' & Ea' & RC & BY & LN). exists a. split; [exact HK|].
      pose proof (@ATOP_hi rc) as AH. unfold olenA, zlength in *.
      split; [exists b; split; [apply in_pre_pay_arenaA; [exact Hb| exact L4]| split; [exact Ea| lia]]|].
      split; [rewrite Ea'; exact RC|]. split; [lia|]. split; [lia|]. split; [lia| exact BY]. }
    assert (OLN : forall q o a, obufA q o a m -> 0 <= olenA o <= 256).
    { intros q [l|] a OB; [destruct OB as (_ & _ & _ & _ & _ & _ & LN); unfold olenA, zlength in *; lia| unfold olenA; lia]. }
     
    assert (HR : ZtRepA.head_repA m (pre ++ base) HA' (hid, gh)).
    { unfold ZtRepA.head_repA. split; [exact HID0|]. split; [| split; [| split]].
      - exists (A + 16). split; [exact HA'0|]. split.
        + exists (p, A, 96). split; [apply in_pre_pay_arenaA; [exact INH| exact L4]|].
          change (Z.of_N SIZEOF_gz_header) with 80. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
        + apply layout; first [exact (OBP _ _ _ _ OE HA'1)|exact (OBP _ _ _ _ ON HA'2)|exact (OBP _ _ _ _ OC HA'3)|clear - H16;Z.div_mod_to_equations;lia|pose proof (@ATOP_hi rc);lia].
      - apply (OBF _ _ _ _ SUBE OE). exact HA'1.
      - apply (OBF _ _ _ _ SUBN ON). exact HA'2.
      - apply (OBF _ _ _ _ SUBC OC). exact HA'3. }
     
    assert (HRG : ZtRepA.head_rangesA HA' (hid, gh)
                  = hdr_rngsA (osomeA ex) (osomeA nm) (osomeA cm) (A + 16) exa (olenA ex) nma (olenA nm) cma (olenA cm)).
    { unfold ZtRepA.head_rangesA, hdr_rngsA. cbn [fst snd]. fold ex nm cm. rewrite HA'0.
      unfold ZtRepA.obuf_rangeA. rewrite HA'1, HA'2, HA'3. change (Z.of_N SIZEOF_gz_header) with 80.
      destruct ex, nm, cm; reflexivity. }
    assert (SOME : forall o, osomeA o = true -> o <> None) by (intros [l|] E; [discriminate| discriminate E]).
     
    assert (RAPP : forall q1 b1 q2 b2 q3 a1 n1 a2 n2, pre = q1 ++ b1 :: q2 ++ b2 :: q3 ->
                     ab3_addr b1 <= a1 -> a1 + n1 <= ab3_addr b1 + ab3_size b1 ->
                     ab3_addr b2 <= a2 -> a2 + n2 <= ab3_addr b2 + ab3_size b2 -> 0 <= n1 -> 0 <= n2 ->
                     rapA a1 n1 a2 n2 /\ rapA a2 n2 a1 n1).
    { intros q1 b1 q2 b2 q3 a1 n1 a2 n2 E X1 Y1 X2 Y2 N1 N2.
      pose proof (pre_apart_genA F R s pre base lb m q1 b1 q2 b2 q3 HP E) as D. unfold rapA. lia. }
    assert (RN : ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA' (hid, gh))).
    { rewrite HRG. pose proof (OLN _ _ _ OE). pose proof (OLN _ _ _ ON). pose proof (OLN _ _ _ OC).
      apply hdr_rngs_apartA; [lia| lia| lia| | |].
      - intros E. destruct (obufA_facts F R s pre base lb m qe ex exa HP AOK SUBE OE (SOME _ E)) as (be & -> & _ & Ee & Se & _).
        refine (proj1 (RAPP (qc ++ qn) be [] (p, A, 96) [] exa (olenA ex) (A + 16) 80 _ _ _ _ _ _ _));
          [rewrite EPRE, <- app_assoc; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia| lia].
      - intros E. destruct (obufA_facts F R s pre base lb m qn nm nma HP AOK SUBN ON (SOME _ E)) as (bn & -> & _ & En & Sn & _).
        split.
        + refine (proj1 (RAPP qc bn qe (p, A, 96) [] nma (olenA nm) (A + 16) 80 _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia| lia].
        + intros E'. destruct (obufA_facts F R s pre base lb m qe ex exa HP AOK SUBE OE (SOME _ E'))
            as (be & -> & _ & Ee & Se & _).
          refine (proj1 (RAPP qc bn [] be [(p, A, 96)] nma (olenA nm) exa (olenA ex) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia].
      - intros E. destruct (obufA_facts F R s pre base lb m qc cm cma HP AOK SUBC OC (SOME _ E)) as (bc & -> & _ & Ec & Sc & _).
        split; [| split].
        + refine (proj1 (RAPP [] bc (qn ++ qe) (p, A, 96) [] cma (olenA cm) (A + 16) 80 _ _ _ _ _ _ _));
            [rewrite EPRE, <- app_assoc; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia
            | lia| lia].
        + intros E'. destruct (obufA_facts F R s pre base lb m qe ex exa HP AOK SUBE OE (SOME _ E'))
            as (be & -> & _ & Ee & Se & _).
          refine (proj1 (RAPP [] bc qn be [(p, A, 96)] cma (olenA cm) exa (olenA ex) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia].
        + intros E'. destruct (obufA_facts F R s pre base lb m qn nm nma HP AOK SUBN ON (SOME _ E'))
            as (bn & -> & _ & En & Sn & _).
          refine (proj1 (RAPP [] bc [] bn (qe ++ [(p, A, 96)]) cma (olenA cm) nma (olenA nm) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia]. }
    assert (RIB : HeaderNewTableA.ranges_in_blocksA (ZtRepA.head_rangesA HA' (hid, gh)) pre).
    { rewrite HRG. eapply hdr_rngs_inA; [exact INH| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| | |].
      - intros E. destruct (obufA_facts F R s pre base lb m qe ex exa HP AOK SUBE OE (SOME _ E)) as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia].
      - intros E. destruct (obufA_facts F R s pre base lb m qn nm nma HP AOK SUBN ON (SOME _ E)) as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia].
      - intros E. destruct (obufA_facts F R s pre base lb m qc cm cma HP AOK SUBC OC (SOME _ E)) as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia]. }
    assert (BAP : HeaderNewTableA.blocks_apartA pre base).
    { intros b1 b2 H1' H2'. exact (pre_old_apartA F R s pre base lb m b1 b2 HP H1' H2'). }
    exists HA'. split;[exact HA'0|]. split;[exact HID0|].
    split;[exact (OBP _ _ _ _ OE HA'1)|]. split;[exact (OBP _ _ _ _ ON HA'2)|]. split;[exact (OBP _ _ _ _ OC HA'3)|].
    split;[exact (HeaderNewTableA.register m d ps base lb pre HA2 HA' gh LXd AGR HR RN RIB BAP)|].
    exact (conj HD1 (conj NIH NIB)).
Qed.
End Register.
