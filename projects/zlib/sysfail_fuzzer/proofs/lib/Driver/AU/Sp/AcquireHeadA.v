(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ZtRepLawsA ZtRepA LibRepFullA GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation blk := (AsanCtrl.aptr * Z * Z)%type.

Lemma different F (b : blk) LA LBL c : NoDup (LBa F (b :: LA) LBL) -> In c (LA ++ LBL) -> to_ablock b <> to_ablock c.
Proof.
  intros ND Hb E. unfold LBa in ND. rewrite map_app in ND. cbn [app map] in ND.
  rewrite map_app in ND. cbn [app map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
  apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. rewrite E. apply in_or_app. left.
  rewrite <- map_app. now apply in_map.
Qed.

Lemma fresh_payload {rc : runConstT} AI F R st m (b : blk) LA LBL m0 d ps HA n :
  AMalloc_iface.AHEAP AI (ac_L F) R st (LBa F (b :: LA) LBL) m ->
  LibRepFullA.librepFullAH HA m0 d ps LA LBL -> (4 <= length LA)%nat -> 0 < n -> 16 + n <= ab3_size b ->
  (forall a, ab3_addr b+16<=a<ab3_addr b+16+n -> ~ ZtRepA.tfpA (d_t d) (b :: LA) HA a) /\
  (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> ab3_addr b + 16).
Proof.
  intros heap (_ & (TR & slots) & _) length nonneg size.
  pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as ND.
  assert (head : In (to_ablock b) (LBa F (b :: LA) LBL)).
  { apply In_LBa_l. apply in_or_app; right; now left. }
  pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap head) as (img & _).
  change (ABase.AIMG_HI <= ab3_addr b) in img.
  assert (apart : forall c, In c (LA ++ LBL) ->
      ab3_addr b + ab3_size b <= ab3_addr c \/ ab3_addr c + ab3_size c <= ab3_addr b).
  { intros c Hin. assert (Hc : In (to_ablock c) (LBa F (b :: LA) LBL)) by (apply In_LBa_l; apply in_or_app; right; now right).
    pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap head Hc (different F b LA LBL c ND Hin)) as H.
    destruct b as [[??]?], c as [[??]?]. exact H. }
  assert (inside : forall c, In c (A_hsiteS.pay_arenaA LA) -> In c (LA ++ LBL)).
  { intros c H. apply in_or_app; left. apply In_lib_arenaA, LibRepAP.pay_arenaA_sub; exact H. }
  split.
  - intros a Hs HT. destruct (ZtRepLawsA.trepA_arena m0 (d_t d) LA HA b TR ltac:(lia)) as [_ incl].
    destruct (ZtRepLawsA.trepA_fp m0 (d_t d) LA HA a TR (incl a HT)) as [I | (c & Hc & HC)].
    + unfold ihdr_rangeA in I. assert (AddrAUS.d_ihdr + 48 <= ABase.AIMG_HI) by (vm_compute; discriminate). lia.
    + pose proof (apart c (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ Hc)))). lia.
  - intros j J occ. pose proof (slots j J) as (_ & _ & H).
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st'|g|fd]|]; [| | | | | |exfalso; exact (occ eq_refl)].
    1-4: first [destruct H as (_ & _ & c & Hin & E & N)|destruct H as ((c & Hin & E & N) & _)];
      pose proof (apart _ (inside c Hin)); try assert (0 <= Prelim.zlength bs) by (unfold Prelim.zlength; lia); lia.
    + destruct H as ((H & _) & _). unfold GzStateAU.gzrepA in H. do 18 destruct H as [? H].
      destruct H as [(c & lookup & pos & gzsize) _]. pose proof (apart c (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ lookup)))). change (248 <= ab3_size c) in gzsize. change (ab3_addr c = nth j ps 0) in pos. lia.
    + destruct H as (E & _ & range). unfold SysState.FD_BASE, SysState.NFD in range.
      assert (128 <= ABase.AIMG_HI) by (vm_compute; discriminate). lia.
Qed.

Lemma fresh {rc : runConstT} AI F R st m (b : blk) LA LBL m0 d ps HA :
  AMalloc_iface.AHEAP AI (ac_L F) R st (LBa F (b :: LA) LBL) m ->
  LibRepFullA.librepFullAH HA m0 d ps LA LBL -> (4 <= length LA)%nat -> 16 + 112 <= ab3_size b ->
  (forall a, fp_strmA (ab3_addr b + 16) a -> ~ ZtRepA.tfpA (d_t d) (b :: LA) HA a) /\
  (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> ab3_addr b + 16).
Proof. intros heap rep len size; exact (fresh_payload AI F R st m b LA LBL m0 d ps HA 112 heap rep len ltac:(lia) size). Qed.
