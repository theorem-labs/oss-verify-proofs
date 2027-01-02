(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzWriteRun GzSetparamsRunWPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzRepsCKeepAU GzStateAU GzCallAU GzSetparamsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafKeepAU.
Module Keep := GzLeafKeepAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
#[local] Abbreviation updated g lv sv := (gz_set_strategy sv (gz_set_level lv g)).

Section Update.
Context {rc:runConstT}.

Lemma replace_pair p m m' a b c d prefix suffix :
  Z.of_nat (cells_size prefix)=96 ->
  rw_cells segs m p (prefix ++ a::b::suffix) -> csize a=4%nat -> csize b=4%nat ->
  rw_cells segs m' (p+96) [c] -> csize c=4%nat ->
  rw_cells segs m' (p+100) [d] -> csize d=4%nat ->
  munch [(p+96,p+104)] m m' -> wmono segs m m' ->
  rw_cells segs m' p (prefix ++ c::d::suffix).
Proof.
  intros size cells sa sb cellc sc celld sd mu mono.
  apply ABytes.rw_cells_app in cells as [pre tail]. rewrite size in tail.
  change (rw_cells segs m (p+96) ([a;b]++suffix)) in tail.
  apply ABytes.rw_cells_app in tail as [_ last].
  assert (n0:Z.of_nat (cells_size [a;b])=8) by (cbn [cells_size];rewrite sa,sb;reflexivity).
  assert (n1:Z.of_nat (cells_size [c;d])=8) by (cbn [cells_size];rewrite sc,sd;reflexivity).
  rewrite n0 in last. replace (p+96+8) with (p+104) in last by lia.
  apply ABytes.rw_cells_app. split.
  - eapply rw_cells_transport;[exact pre|exact mu|exact mono|]. cbn [disjoint_from fst snd]. rewrite size. auto with zarith.
  - rewrite size. change (rw_cells segs m' (p+96) ([c;d]++suffix)).
    apply ABytes.rw_cells_app. split.
    + change (rw_cells segs m' (p+96) ([c]++[d])). apply ABytes.rw_cells_app. split;[exact cellc|].
      replace (p+96+Z.of_nat (cells_size [c])) with (p+100) by (cbn [cells_size];rewrite sc;lia). exact celld.
    + rewrite n1. replace (p+96+8) with (p+104) by lia.
      eapply rw_cells_transport;[exact last|exact mu|exact mono|]. cbn [disjoint_from fst snd];auto with zarith.
Qed.

Lemma representation m m' L p g lv sv :
  rep m L p g -> gz_s32 lv -> gz_s32 sv ->
  (forall b k, In b (GzStateBlkA.gz_ownedA g) -> L b=Some k ->
     0<=LibBlkMapA.ab3_addr k<2^47 /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=2^47) ->
  munch [(p+96,p+104)] m m' -> wmono segs m m' ->
  rw_cells segs m' (p+96) [C4 (wz lv)] -> rw_cells segs m' (p+100) [C4 (wz sv)] ->
  rep m' L p (updated g lv sv).
Proof.
  intros original lr sr bounds mu mono level strategy.
  pose proof original as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & p1 & p2 & z1 & z2 & ranges & rest & buffers & mode & apart & block).
  eapply Keep.gzrepA_rebuild_dropK with (g:=g)(m:=m)(L:=L)(nx:=nx)(st:=st)(jk:=jk)(hw:=hw)(ef:=ef)(rs:=rs)(fn:=fn)
    (ni:=ni)(no:=no)(ao:=ao)(pad1:=pad1)(pad2:=pad2)(zr1:=zr1)(zr2:=zr2)(pa:=pa)(ma:=ma)(ia:=ia)(oa:=oa);
    first [exact GzRepsCKeepAU.gz_defrepCA_keepA|exact GzRepsCKeepAU.gz_infrepCA_keepA|exact original|
      exact rest|exact buffers|exact mode|exact p1|exact p2|exact z1|exact z2|solve [intros;reflexivity]|idtac].
  - unfold GzStateRebuildP.gz_same_blocks. repeat split;try reflexivity. left;reflexivity.
  - unfold gz_ranges in *. cbn [gz_set_level gz_set_strategy] in *. tauto.
  - intros a _ wrote. exact (mono (wa a) wrote).
  - destruct block as (_ & _ & ordinary).
    assert (pbound:0<=p /\ p+248<=2^47) by (unfold amem_rng,HIGHMEM_LO,SHB in ordinary;lia).
    assert (shadow:forall a,0<=a<2^47 -> m' (wa (shadow_of a))=m (wa (shadow_of a))).
    { intros a range. apply mu. cbn [outside fst snd]. unfold shadow_of.
      rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. clear -ordinary range. unfold amem_rng,HIGHMEM_LO,SHB in *.
      rewrite wa_unsigned by (Z.div_mod_to_equations;lia). split;[destruct ordinary;Z.div_mod_to_equations;lia|exact I]. }
    split.
    + intros a member untouched. apply mu. cbn [outside fst snd].
      assert (0<=a<2^47).
      { destruct member as [range|(b & k & member & at_b & inside)];[lia|].
        destruct (bounds b k member at_b). lia. }
      rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in untouched;lia.
    + split.
      * intros a [range|(b & k & member & at_b & inside)];apply shadow;[lia|].
        destruct (bounds b k member at_b). lia.
      * intros b k member at_b. apply shadow. exact (proj1 (bounds b k member at_b)).
  - unfold GzStateP.gz_cells in cells |- *.
    eapply replace_pair with (prefix:=[_;_;_;_;_;_;_;_;_;_;_;_;_;_;_;_;_;_]);[reflexivity|exact cells|
      reflexivity|reflexivity|exact level|reflexivity|exact strategy|reflexivity|exact mu|exact mono].
Qed.
Lemma write_handle m m' d blocks p g lv sv rhin :
  let L:=GzSetparamsSAU.gzsp_LA d blocks in
  let live:=GzSetparamsSAU.gzsp_handleA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA rhin in
  live m d blocks p g -> gz_mode g=GZ_WRITE -> gz_s32 lv -> gz_s32 sv ->
  (forall k,In k blocks -> 0<=LibBlkMapA.ab3_addr k<2^47 /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=2^47) ->
  munch [(p+96,p+104)] m m' -> wmono segs m m' ->
  rw_cells segs m' (p+96) [C4 (wz lv)] -> rw_cells segs m' (p+100) [C4 (wz sv)] -> live m' d blocks p (updated g lv sv).
Proof.
  intros L live ((original & read & write) & heap) mode lr sr bounds changed mono level strategy.
  split;[|exact heap]. split.
  - eapply representation;[exact original|exact lr|exact sr| |exact changed|exact mono|exact level|exact strategy].
    intros b k _ matchb. apply bounds. eapply LibBlkMapA.bmapA_In;exact matchb.
  - split;[intro rd;change (gz_mode g=GZ_READ) in rd;rewrite mode in rd;discriminate|]. intros _.
    destruct (write mode) as (hv & writer & input). split;[exact hv|]. split.
    + apply GzSetparamsRunWPf.setlv_wokw;exact writer.
    + intros ready. destruct (input ready) as (b & bytes & k & model & listed & cell).
      exists b,bytes,k. split;[exact model|]. split;[exact listed|].
      eapply rw_cells_transport;[exact cell|exact changed|exact mono|]. cbn [disjoint_from fst snd]. auto with zarith.
Qed.
End Update.
