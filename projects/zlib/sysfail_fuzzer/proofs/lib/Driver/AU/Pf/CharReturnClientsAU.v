(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Frame Mem Cells Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharCalleePreAU CharLiveReturnAU CharNativeCleanupAU CharNativeMemoryAU CharNativeClientsAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation blocks := GzCallAU.gz_blocksA.
#[local] Abbreviation live fake bs := (if fake=?0 then bs else ABase.mkABlock (ABase.ABFake 0) fake 64::bs).
#[local] Abbreviation nested fake FK := (CharCalleePreAU.nested_fake fake FK).
Section Clients.
  Context {rc:runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation heap := (AMalloc_iface.AHEAP AI).
  #[local] Abbreviation apron := (GzCallInstSAU.gzc_apresA AI).

  Lemma outer_list LB bs FK fake sp q X mm mid :
    q<=sp -> apron (blocks LB bs (nested fake FK)) q X mm mid -> apron (blocks LB bs FK) sp X mm mid.
  Proof.
    intros LE M. eapply GzCallInstSAU.gzc_apres_listA.
    - eapply GzCallInstSAU.gzc_apres_monoA;[exact M|exact LE|trivial].
    - intros k I. left. unfold blocks,nested in *. destruct (fake=?0);[exact I|].
      apply in_app_or in I;apply in_or_app;destruct I as [I|I];[now left|right;right;exact I].
  Qed.

  Lemma return_clients L R st LB bs bs' FK lo sp q top fake orig entered mid mf X Y :
    let before:=blocks LB bs FK in let after:=blocks LB bs' FK in
    let sh:=shadow_of (if fake=?0 then top-64 else fake) in
    ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 -> top mod 8=0 -> q<=sp ->
    heap L R st (live fake after) mid ->
    munch (CharNativeMemoryAU.entered (ABase.al_fake L) lo sp top fake) orig entered -> wmono psegsAUS orig entered ->
    (forall id b n,In (ABase.mkABlock (ABase.ABHeap id) b n) before -> 0<n /\
      forall a,b<=a<b+n -> entered (wz a)=orig (wz a) /\ entered (wz (shadow_of a))=orig (wz (shadow_of a))) ->
    CharNativeClientsAU.keeps_fake before orig entered ->
    apron (blocks LB bs (nested fake FK)) q Y entered mid ->
    (forall a,Y a -> X a \/ ~GzCallInstSAU.gzc_aclientA AI before sp a) ->
    (forall k,In k bs -> In k bs' \/ forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> X a) ->
    munch (CharNativeCleanupAU.writes L top fake) mid mf -> wmono psegsAUS mid mf ->
    rw_cells psegsAUS orig (shadow_of (top-64)) [CB 8 (repeat (Z_to_bv 8 0) 8)] ->
    (fake=0 -> rw_cells psegsAUS mf sh (repeat (C1 (Z_to_bv 8 0)) 8)) ->
    apron before sp X orig mf.
  Proof.
    intros before after sh LOW ROOM TOP HIGH AL Q HE OPEN WOPEN REG OLD POST NARROW RETAIN CLOSE WCLOSE ZERO END a RANGE CLIENT OFF.
    destruct (outer_list LB bs FK fake sp q Y entered mid Q POST a RANGE CLIENT ltac:(intros yes;destruct (NARROW a yes);contradiction)) as [MID WR].
    split;[|intro available;apply WCLOSE,WR,WOPEN;exact available].
    assert (keep:forall blk,In blk before -> In blk after \/ forall a,ABase.ab_addr blk<=a<ABase.ab_addr blk+ABase.ab_size blk -> X a).
    { intros blk I. unfold before,after,blocks in *. apply in_app_or in I. destruct I as [I|I];[|left;apply in_or_app;auto].
      apply in_map_iff in I. destruct I as (k & <- & I). apply in_app_or in I. destruct I as [shared|local].
      - left;apply in_or_app;left;apply in_map;apply in_or_app;now left.
      - destruct (RETAIN k local) as [old|gone];[left;apply in_or_app;left;apply in_map;apply in_or_app;now right|now right]. }
    assert (fake_kept:forall cls b n,In (ABase.mkABlock (ABase.ABFake cls) b n) before -> In (ABase.mkABlock (ABase.ABFake cls) b n) after).
    { intros cls b n I. unfold before,after,blocks in *. apply in_app_or in I;apply in_or_app;right. destruct I as [I|I];[|exact I].
      apply in_map_iff in I. destruct I as ([[id addr] size] & E & _);discriminate. }
    pose proof (CharNativeCleanupAU.previous L R st after mid mid mf lo sp top fake LOW ROOM TOP HIGH AL HE
      (fun _ _ _ _ _ _=>conj eq_refl eq_refl) CLOSE) as FKEPT.
    assert (outside_safe: (sp<=a \/ 0<=a<ABase.AIMG_HI \/ (exists y,ATOP<=y<2^47 /\ a=AsanEmbed.shad y) \/
        (exists y,0<=y<ABase.AIMG_HI /\ a=AsanEmbed.shad y)) -> mf (wa a)=orig (wa a)).
    { intros safe. eapply (CharNativeCleanupAU.footprint_at L R st after orig entered mid mf lo sp top fake);
        try solve [eassumption].
      rewrite wa_unsigned by exact RANGE. unfold CharNativeMemoryAU.completed. cbn [outside fst snd].
      repeat split; first [solve [trivial]|eapply (GzCallInstSAU.gzc_fk_win_out AI L R st (live fake after) mid lo sp _ _ a HE LOW ltac:(lia));
        [cbn;intuition lia|exact safe]]. }
    destruct CLIENT as [on_stack|[(iv & contains & bounds)|[(blk & member & range)|(y & who & at_y)]]].
    - apply outside_safe. left;lia.
    - apply outside_safe. right;left. pose proof (AMalloc_iface.AI_aci_img AI iv contains);lia.
    - destruct (keep blk member) as [kept|gone];[|exfalso;apply OFF;now apply gone].
      destruct blk as [[id|cls] b n].
      + pose proof (CharNativeMemoryAU.allocated_bytes L R st (live fake after) mid mf lo sp top HE LOW ROOM TOP HIGH AL
          (CharLiveReturnAU.coarsen L R st after mid mf lo sp top fake LOW ROOM TOP HE CLOSE)) as physical.
        assert (listed:In (ABase.mkABlock (ABase.ABHeap id) b n) (live fake after)) by (destruct (fake=?0);[exact kept|now right]).
        cbn in range. rewrite (proj1 (proj2 (physical id b n listed) a range)), MID. exact (proj1 (proj2 (REG id b n member) a range)).
      + cbn in range. rewrite (proj1 (FKEPT cls b n a kept range)),MID. exact (proj1 (OLD cls b n a member range)).
    - destruct who as [stack|[(iv & contains & bounds)|(cls & b & n & member & range)]].
      + apply outside_safe. right;right;left;exists y;auto.
      + apply outside_safe. right;right;right;exists y;split;[|exact at_y]. pose proof (AMalloc_iface.AI_aci_img AI iv contains).
        pose proof (AMalloc_iface.AI_aci_lo AI iv contains);lia.
      + rewrite <-GzCallInstSAU.gzc_shadow_of_shad in at_y. subst a. rewrite (proj2 (FKEPT cls b n y (fake_kept cls b n member) range)),MID.
        exact (proj2 (OLD cls b n y member range)).
  Qed.
End Clients.
