(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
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

Lemma outside_output g bid data id :
  gz_out g = Some (bid,data) -> stdpp.base.NoDup (gz_blks g) ->
  In id (gz_ownedA (gz_set_out None g)) -> id <> bid.
Proof.
  intros out distinct. pose proof (GzUngetcRepP.blks_not_out g bid data distinct out)
    as (path & input & message & strm).
  unfold gz_ownedA, gz_blks. cbn [tl app gz_set_out gz_path_blk gz_in gz_out gz_msg gz_strm].
  intros [<-|other]; [exact path|]. apply in_app_iff in other as [i|other].
  - destruct (gz_in g) as [[b bs]|] eqn:e; [destruct i as [<-|[]]; exact (input b bs eq_refl)|contradiction].
  - apply in_app_iff in other as [msg|stream]; [|exact (strm id stream)].
    destruct (gz_msg g) as [|b bs] eqn:e; [contradiction|destruct msg as [<-|[]]; exact (message b bs eq_refl)].
Qed.

Section Call.
  Context {rc : runConstT}.
  Theorem output_slot_with_space layout R allocator blocks fk m L p g a bid data spz :
    GzCallInstSAU.gzc_AHEAPA AI layout R allocator (map GzCallAU.to_ablockS blocks ++ fk) m ->
    gz_in_heapA L g blocks -> gz_apartA L g p -> ATOP <= spz-64 ->
    GzipUngetcTail.space g -> gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (0 < gz_have g -> 0 < gz_next g) ->
    GzLeafStateAU.buf_okA m L (gz_out g) a (fst (gz_out_live g)) (snd (gz_out_live g)) ->
    let dst := a + (if gz_have g =? 0 then 2*gz_size g else gz_next g)-1 in
    0 < a /\ a+2*gz_size g <= 2^47 /\ (a+2*gz_size g <= p \/ p+248 <= a) /\ dst+1 <= spz-64
    /\ gz_wr_apartA L (gz_ownedA (gz_set_out None g)) dst 1
    /\ (forall b k, In b (gz_ownedA g) -> L b = Some k ->
        0 <= ab3_addr k < 2^47 /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= 2^47)
    /\ amem_rng dst 1 /\ rng R dst 1 /\ rng R (shadow_of dst) 1
    /\ exists old k, rw_cells psegsAUS m dst [C1 old] /\
         u8ro psegsAUS m (shadow_of dst) [Z_to_bv 8 k] /\ addr_ok dst k.
  Proof.
    intros heap (distinct & present & unique) apart stack (mode & size & room) out width next buf dst.
    rewrite out in buf. destruct buf as ((outblock & at_out & base & fits) & live & upper &
       (prefix & suffix & storage) & (shadow & client)).
    assert (owned_out : In bid (gz_ownedA g)) by (eapply GzStateP.in_owned_out; exact out).
    assert (listed : forall b k, In b (gz_ownedA g) -> L b = Some k ->
      In (GzCallAU.to_ablockS k) (map GzCallAU.to_ablockS blocks ++ fk)).
    { intros b k owned at_block. assert (in_g : In b (gz_blks g)) by
        (change (gz_blks g) with (gz_self g :: gz_ownedA g); now right).
      destruct (present b in_g) as (k' & E & member). rewrite at_block in E; injection E as <-.
      apply in_or_app. left. apply in_map. exact member. }
    pose proof (listed bid outblock owned_out at_out) as out_mem.
    assert (heap_bounds : forall b k, In b (gz_ownedA g) -> L b = Some k ->
         0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= ATOP).
    { intros b k owned at_block. exact (GzCallInstSAU.gzc_aheap_below_lawA AI layout R allocator _ m _
        heap (listed b k owned at_block)). }
    pose proof (heap_bounds bid outblock owned_out at_out) as out_bounds.
    pose proof (apart bid outblock owned_out at_out) as handle_out.
    pose proof (GzCallInstSAU.gzc_aheap_posA AI AciLocaleSAU.LOCP_SAU ltac:(vm_compute; split; discriminate) layout R allocator _ m _ heap out_mem) as pos.
    change (0 < ab3_addr outblock) in pos.
    pose proof (GzCallInstSAU.gzc_aheap_fp_lawA AI layout R allocator _ m outblock heap out_mem)
      as (area & sh_area).
    rewrite base in area, sh_area, pos, out_bounds, handle_out.
    pose proof (@ATOP_hi rc) as ceiling. cbv zeta.
    assert (inside : a <= dst < a+Z.of_nat (length data)).
    { unfold dst. destruct (Z.eqb_spec (gz_have g) 0); [lia|].
      assert (hv : 0 < gz_have g) by lia. specialize (next hv).
      unfold gz_out_live in upper. rewrite mode, Z.eqb_refl, (proj2 (Z.ltb_lt _ _) hv) in upper. cbn [snd] in upper. lia. }
    split; [exact pos|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
    - intros id k owned at_block. assert (diff := outside_output g bid data id out distinct owned).
      assert (in_rest : In id (gz_ownedA g)).
      { unfold gz_ownedA, gz_blks in *. cbn [tl app gz_set_out gz_path_blk gz_in gz_out gz_msg gz_strm] in owned |- *.
        destruct owned as [same|other]; [now left|right]. apply in_app_iff in other as [i|r];
          apply in_app_iff; [now left|right]. apply in_app_iff; now right. }
      destruct (Z_le_gt_dec (dst+1) (ab3_addr k)); [now left|right].
      destruct (Z_le_gt_dec (ab3_addr k+ab3_size k) dst); [assumption|exfalso].
      assert (eqk : outblock = k).
      { eapply GzCallInstSAU.gzc_aheap_blk_eqA with (a:=dst); [exact heap|exact out_mem|exact (listed id k in_rest at_block)|
          rewrite base; lia|lia]. }
      apply diff. eapply unique with (k1:=k) (k2:=outblock);
        [change (gz_blks g) with (gz_self g :: gz_ownedA g); now right|
         change (gz_blks g) with (gz_self g :: gz_ownedA g); now right|exact at_block|exact at_out|now rewrite eqk].
    - split; [intros b k owned at_block; specialize (heap_bounds b k owned at_block); lia|]. split.
      + unfold amem_rng in *. destruct client as [lower|higher]; [left|right]; lia.
      + split; [eapply rng_sub; [exact area|lia|lia]|]. split.
        * eapply rng_sub; [exact sh_area| |].
          -- unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
          -- unfold nshz, shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
             Z.div_mod_to_equations. lia.
        * destruct (GzUngetcShadowA.gzua_shz_one psegsAUS m a (Z.of_nat (length data)) dst ltac:(lia)
            ltac:(lia) ltac:(lia) shadow inside) as (k & readable & ok).
          pose proof (GzUngetcCellsA.gzua_cells_flat _ _ _ _ storage) as flat.
          set (n:=cells_size _) in flat. assert (len : n = length data) by (unfold n; cbn [cells_size csize]; lia).
          rewrite len in flat. destruct (GzUngetcCellsA.gzua_cells_three _ _ a (length data) _ (Z.to_nat (dst-a))
            flat ltac:(lia)) as (_ & cell_at & _).
          replace (a + Z.of_nat (Z.to_nat (dst-a))) with dst in cell_at by lia.
          eexists; exists k. exact (conj cell_at (conj readable ok)).
  Qed.

Theorem output_slot layout R allocator blocks fk m L p g a bid data spz :
    GzCallInstSAU.gzc_AHEAPA AI layout R allocator (map GzCallAU.to_ablockS blocks ++ fk) m ->
    gz_in_heapA L g blocks -> gz_apartA L g p -> ATOP <= spz-64 ->
    GzipBufferedUngetc.initialized g -> gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (0 < gz_have g -> 0 < gz_next g) ->
    GzLeafStateAU.buf_okA m L (gz_out g) a (fst (gz_out_live g)) (snd (gz_out_live g)) ->
    let dst := a + (if gz_have g =? 0 then 2*gz_size g else gz_next g)-1 in
    0 < a /\ a+2*gz_size g <= 2^47 /\ (a+2*gz_size g <= p \/ p+248 <= a) /\ dst+1 <= spz-64
    /\ gz_wr_apartA L (gz_ownedA (gz_set_out None g)) dst 1
    /\ (forall b k, In b (gz_ownedA g) -> L b = Some k ->
        0 <= ab3_addr k < 2^47 /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= 2^47)
    /\ amem_rng dst 1 /\ rng R dst 1 /\ rng R (shadow_of dst) 1
    /\ exists old k, rw_cells psegsAUS m dst [C1 old] /\
         u8ro psegsAUS m (shadow_of dst) [Z_to_bv 8 k] /\ addr_ok dst k.
  Proof.
    intros heap owned apart low ready. eapply output_slot_with_space;[exact heap|exact owned|exact apart|exact low|now apply GzipUngetcTail.space_at_entry].
  Qed.
End Call.
