(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipBufferedUngetc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcShadowA GzUngetcCellsA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcInputsAU GzipUngetcSlideBufferAU GzipUngetcHandleAU.
Section Slide.
Context {rc:runConstT}.
Theorem source_with_space layout R allocator blocks fk m L p g a bid data spz :
    GzCallInstSAU.gzc_AHEAPA AI layout R allocator (map GzCallAU.to_ablockS blocks ++ fk) m ->
    gz_in_heapA L g blocks -> gz_apartA L g p -> ATOP <= spz-64 ->
    GzipUngetcTail.space g -> 0<gz_have g -> gz_next g=0 ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    GzLeafStateAU.buf_okA m L (gz_out g) a (fst (gz_out_live g)) (snd (gz_out_live g)) ->
    let w:=length data in let n:=Z.to_nat (gz_have g) in
    0<a /\ a+Z.of_nat w<=2^47 /\ (a+Z.of_nat w<=p \/ p+248<=a) /\ a+Z.of_nat w<=spz-64 /\
    (forall id k x, In id (gz_ownedA (gz_set_out None g)) -> L id=Some k -> ab3_addr k<=x<ab3_addr k+ab3_size k -> x<a \/ a+Z.of_nat w<=x) /\
    (forall b k, In b (gz_ownedA g) -> L b=Some k -> 0<=ab3_addr k<2^47 /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=2^47) /\
    amem_rng a (Z.of_nat w) /\ rng R a (Z.of_nat w) /\ rng R (shadow_of a) (Z.of_nat (nshz a (Z.of_nat w))) /\
    exists r bytes, shz_last_ok a (Z.of_nat w) r /\ u8ro psegsAUS m (shadow_of a) (shz_bytes a (Z.of_nat w) r) /\
      length bytes=w /\ rw_cells psegsAUS m a [CB w bytes] /\ firstn n bytes=GzStateP.zbytes (firstn n data).
Proof.
    intros heap (distinct & present & unique) apart stack (mode & size & room) positive next out width buf w n.
    rewrite out in buf. unfold gz_out_live in buf. rewrite mode,Z.eqb_refl,(proj2 (Z.ltb_lt 0 (gz_have g)) positive),next in buf.
    cbn [fst snd] in buf;rewrite Z.add_0_l in buf. pose proof buf as ((outblock & at_out & base & fits) & _ & _ & _ & (shadow & client)).
    assert (eqn:gz_have g=Z.of_nat n) by (unfold n;lia).
    rewrite eqn in buf. destruct (GzipUngetcSlideBufferAU.source m L bid data a w n eq_refl ltac:(unfold w;lia) buf) as (bytes & len & whole & live).
    assert (owned_out:In bid (gz_ownedA g)) by (eapply GzStateP.in_owned_out;exact out).
    assert (listed:forall b k, In b (gz_ownedA g) -> L b=Some k ->
      In (GzCallAU.to_ablockS k) (map GzCallAU.to_ablockS blocks ++ fk)).
    { intros b k owned at_block. assert (in_g:In b (gz_blks g)) by (change (gz_blks g) with (gz_self g::gz_ownedA g);now right).
      destruct (present b in_g) as (k' & E & member). rewrite at_block in E;injection E as <-. apply in_or_app;left;now apply in_map. }
    pose proof (listed bid outblock owned_out at_out) as out_mem.
    assert (bounds:forall b k, In b (gz_ownedA g) -> L b=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
    { intros b k owned at_block. exact (GzCallInstSAU.gzc_aheap_below_lawA AI layout R allocator _ m _ heap (listed b k owned at_block)). }
    pose proof (bounds bid outblock owned_out at_out) as range.
    pose proof (apart bid outblock owned_out at_out) as disjoint.
    pose proof (GzCallInstSAU.gzc_aheap_posA AI AciLocaleSAU.LOCP_SAU ltac:(vm_compute;split;discriminate)
      layout R allocator _ m _ heap out_mem) as low.
    change (0<ab3_addr outblock) in low. pose proof (GzCallInstSAU.gzc_aheap_fp_lawA AI layout R allocator _ m outblock heap out_mem)
      as (area & sh_area). rewrite base in area,sh_area,low,range,disjoint. pose proof (@ATOP_hi rc) as ceiling.
    split;[exact low|]. split;[unfold w;lia|]. split;[unfold w;lia|]. split;[unfold w;lia|]. split.
    { intros id k x owned at_block point. pose proof (GzipUngetcHandleAU.other_blocks g id owned) as in_rest.
      pose proof (GzipUngetcInputsAU.outside_output g bid data id out distinct owned) as diff.
      destruct (Z_lt_dec x a);[now left|right]. destruct (Z_le_dec (a+Z.of_nat w) x);[assumption|exfalso].
      assert (eqk:outblock=k).
      { eapply GzCallInstSAU.gzc_aheap_blk_eqA with (a:=x);[exact heap|exact out_mem|exact (listed id k in_rest at_block)|
          rewrite base;unfold w in *;lia|exact point]. }
      apply diff. eapply unique with (k1:=k)(k2:=outblock);
        [change (gz_blks g) with (gz_self g::gz_ownedA g);now right|
         change (gz_blks g) with (gz_self g::gz_ownedA g);now right|exact at_block|exact at_out|now rewrite eqk]. }
    split;[intros b k owned at_block;specialize (bounds b k owned at_block);lia|].
    split;[exact client|]. split;[eapply rng_sub;[exact area|lia|unfold w;lia]|].
    split.
    { eapply rng_sub;[exact sh_area|lia|]. unfold nshz. unfold w. rewrite !Z.shiftr_div_pow2 by lia.
      change (2^3) with 8. Z.div_mod_to_equations;lia. }
    destruct shadow as (r & last & sh). exists r,bytes;exact (conj last (conj sh (conj len (conj whole live)))).
Qed.

Theorem source layout R allocator blocks fk m L p g a bid data spz :
    GzCallInstSAU.gzc_AHEAPA AI layout R allocator (map GzCallAU.to_ablockS blocks ++ fk) m ->
    gz_in_heapA L g blocks -> gz_apartA L g p -> ATOP <= spz-64 ->
    GzipBufferedUngetc.initialized g -> 0<gz_have g -> gz_next g=0 ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    GzLeafStateAU.buf_okA m L (gz_out g) a (fst (gz_out_live g)) (snd (gz_out_live g)) ->
    let w:=length data in let n:=Z.to_nat (gz_have g) in
    0<a /\ a+Z.of_nat w<=2^47 /\ (a+Z.of_nat w<=p \/ p+248<=a) /\ a+Z.of_nat w<=spz-64 /\
    (forall id k x, In id (gz_ownedA (gz_set_out None g)) -> L id=Some k -> ab3_addr k<=x<ab3_addr k+ab3_size k -> x<a \/ a+Z.of_nat w<=x) /\
    (forall b k, In b (gz_ownedA g) -> L b=Some k -> 0<=ab3_addr k<2^47 /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=2^47) /\
    amem_rng a (Z.of_nat w) /\ rng R a (Z.of_nat w) /\ rng R (shadow_of a) (Z.of_nat (nshz a (Z.of_nat w))) /\
    exists r bytes, shz_last_ok a (Z.of_nat w) r /\ u8ro psegsAUS m (shadow_of a) (shz_bytes a (Z.of_nat w) r) /\
      length bytes=w /\ rw_cells psegsAUS m a [CB w bytes] /\ firstn n bytes=GzStateP.zbytes (firstn n data).
Proof.
  intros heap owned apart stack ready.
  eapply source_with_space;try eassumption. exact (GzipUngetcTail.space_at_entry g ready).
Qed.
End Slide.
