(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzOpenRunNoWf GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg ShadowA ArmStmtSAU GzCallAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDescriptorSurviveAU.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzStateS.
Module H := AMalloc_iface.
#[local] Abbreviation gd := GzRepsCAU.gz_defrepCA.
#[local] Abbreviation gi := GzRepsCAU.gz_infrepCA.
#[local] Abbreviation rh := GzRhinvCAU.gz_rhinvCA.
#[local] Abbreviation wh := (GzCallAU.gz_whinvA DAUSImg.psegsAUS).

Lemma handle m ix p self id path gm fd start :
  let g := G.gz_opened self id path gm fd start in
  GzStateAU.gzrepA gd gi m ix p g -> GzOpenRunNoWf.gz_open_ok g ->
  GzStateAU.gz_handle_invA gd gi rh wh m ix p g.
Proof.
  intros g physical (ok & _). split;[exact physical|]. split.
  - intros read. split.
    + destruct ok as [[_ ok]|[write _]];[exact ok|]. rewrite read in write. discriminate.
    + unfold OIdef.WQ, OIdef.GzUI, OIdef.GzWB, g, G.gz_opened. destruct (G.gm_mode gm =? G.GZ_READ);
        cbn; repeat split; intros; first [discriminate|reflexivity|exact I|lia].
  - intros write. split;[reflexivity|]. split.
    + destruct ok as [[read _]|[_ ok]];[rewrite write in read;discriminate|exact ok].
    + intros size;exfalso;apply size;reflexivity.
Qed.

Section Slot.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Lemma outside L R st m lb lbl fk ix g :
  H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lbl fk) m -> GzStateBlkA.gz_in_heapA ix g lbl ->
  forall a, LibRepA.with_shadowA (LibRepA.fp_blksA ix (G.gz_blks g)) a ->
    ~ (LibRepA.statics_rngA a \/ LibRepA.ihdr_rangeA a).
Proof.
  intros heap (_ & owned & _).
  assert (base : forall a, LibRepA.fp_blksA ix (G.gz_blks g) a -> ABase.AIMG_HI<=a).
  { intros a (b & k & listed & lookup & loc). destruct (owned b listed) as (v & eq & member). rewrite lookup in eq;inversion eq;subst v.
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap (GzipDescriptorSurviveAU.listed lb lbl fk k member)) as (min & _).
    change (ABase.AIMG_HI<=ArmStmtSAU.ab3_addr k) in min;lia. }
  intros a touched global. assert (cap : a<ArmStmtSAU.A_DSLC_HI).
  { destruct global as [global|global];first [apply LibRepAP.statics_rngA_dslc in global|apply LibRepAP.ihdr_rangeA_dslc in global];lia. }
  destruct touched as [data|(x & data & ->)];apply base in data.
  - unfold ABase.AIMG_HI,ArmStmtSAU.A_DSLC_HI in *;lia.
  - unfold ShadowA.shadow_of in cap;rewrite Z.shiftr_div_pow2 in cap by lia. change (2^3) with 8 in cap.
    unfold ABase.AIMG_HI,ArmStmtSAU.A_DSLC_HI,ShadowA.SHB in *;lia.
Qed.

Lemma slot sd si L R st m lb lbl fk ix HA LA p self id path gm fd start n :
  let g := G.gz_opened self id path gm fd start in
  H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lbl fk) m -> GzStateBlkA.gz_in_heapA ix g lbl ->
  GzStateAU.gzrepA gd gi m ix p g -> GzOpenRunNoWf.gz_open_ok g ->
  LibRepA.slot_repA sd si gd gi rh m ix HA LA p
    {| DslState.h_kind := DslZlibS.K_GZ; DslState.h_p := Some (DslZlibS.ZO_gz g); DslState.h_n := n |}.
Proof.
  intros g heap owned physical ok. split;[reflexivity|]. split.
  - destruct physical as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & (k & atself & addr & sz) & _).
    pose proof owned as (_ & listed & _). destruct (listed (G.gz_self g) ltac:(now left)) as (v & eq & member).
    rewrite atself in eq;inversion eq;subst v. pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap (GzipDescriptorSurviveAU.listed lb lbl fk k member)) as (low & _ & high).
    change (ABase.AIMG_HI<=LibBlkMapA.ab3_addr k) in low. change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in high.
    change (0<p<2^64). unfold ABase.AIMG_HI in low. pose proof (@ATOP_hi rc);lia.
  - split;[now apply handle|]. split;[eapply outside;eassumption|]. split;intros b s eq;discriminate.
Qed.
End Slot.
