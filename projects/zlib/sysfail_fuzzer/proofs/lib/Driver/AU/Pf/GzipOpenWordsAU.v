(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AInstLawsSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP A_minvA KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenInsertAU.
Module H := AMalloc_iface.
#[local] Abbreviation block := (AsanCtrl.aptr*Z*Z)%type.
Local Open Scope Z_scope.
Section Words.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Lemma distinct L R st m lb LA NL tail fk d ps HA k :
  H.AHEAP AI L R st (GzCallAU.gz_blocksA (lb++LA) (NL++tail) fk) m ->
  LibRepFullA.librepFullAH HA m d ps LA tail -> In k NL -> GzipOpenInsertAU.words d ps (ab3_addr k).
Proof.
  intros heap (_ & (_ & slots) & _) created.
  pose proof (H.AI_blocks_nodup AI _ _ _ _ _ heap) as distinct.
  unfold GzCallAU.gz_blocksA in distinct. apply NoDup_app_remove_r in distinct.
  rewrite map_app in distinct. pose proof (NoDup_app_remove_l _ _ distinct) as siblings. rewrite map_app in siblings.
  assert (hk : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA (lb++LA) (NL++tail) fk))
    by (apply in_or_app;left;apply in_map;apply in_or_app;right;apply in_or_app;now left).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap hk) as (low & size & high).
  change (ABase.AIMG_HI<=ab3_addr k) in low. change (0<=ab3_size k) in size.
  assert (gap : forall v, In v LA \/ In v tail -> ab3_addr v+ab3_size v<ab3_addr k \/ ab3_addr k+ab3_size k<ab3_addr v).
  { intros v old. assert (hv : In (GzCallAU.to_ablockS v) (GzCallAU.gz_blocksA (lb++LA) (NL++tail) fk)).
    { apply in_or_app;left;apply in_map;apply in_or_app;destruct old;[left;apply in_or_app;now right|right;apply in_or_app;now right]. }
    apply (AInstLawsSAU.gap_at_AI_SA L R st _ m v (GzCallAU.to_ablockS k) heap hv hk).
    destruct old as [arena|old].
    - intros eq. apply (KillKitSA.nodup_app_apartK _ _ (GzCallAU.to_ablockS v) (GzCallAU.to_ablockS k) distinct
        (in_map _ _ _ (in_or_app _ _ _ (or_intror arena))) (in_map _ _ _ (in_or_app _ _ _ (or_introl created))));symmetry;exact eq.
    - exact (KillKitSA.nodup_app_apartK _ _ (GzCallAU.to_ablockS k) (GzCallAU.to_ablockS v) siblings
        (in_map _ _ _ created) (in_map _ _ _ old)). }
  intros j small live eq. pose proof (slots j small) as (_ & _ & represented).
  destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z iz|gz|fd]|] eqn:chosen;[| | | | | |exact (live eq_refl)].
  1-4: first [destruct represented as (_ & _ & arena)|destruct represented as (arena & _)];
    destruct arena as (v & pay & ptr & cap);
    pose proof (gap v (or_introl (A_minvA.In_lib_arenaA _ _ (LibRepAP.pay_arenaA_sub _ _ pay)))) as other;
    unfold Prelim.zlength in *;lia.
  - destruct represented as ((physical & _) & _). destruct physical as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & (v & lookup & same & cap) & _).
    pose proof (gap v (or_intror (LibRepAP.bmapA_In _ _ _ _ lookup)));change (ab3_addr v=nth j ps 0) in same;change (248<=ab3_size v) in cap;lia.
  - destruct represented as (ptr & _ & range). unfold SysState.FD_BASE,SysState.NFD in range. unfold ABase.AIMG_HI in low;lia.
Qed.
End Words.
