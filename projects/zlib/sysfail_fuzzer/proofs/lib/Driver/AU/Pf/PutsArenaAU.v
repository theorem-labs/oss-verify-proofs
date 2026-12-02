(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A47_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MessageStringAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require WriteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation prefix := GzPutArmsS.cstr_before_nul.
Local Notation byte_list := (map (Z_to_bv 8)).
Local Notation AI := AInstanceFSAU.AI_SA.
Section Arena.
  Context {rc:runConstT}.
  Lemma prefix_data m a cs :
    rw_cells psegsAUS m a [CB (length cs) (to_bytes cs)] -> In 0 cs ->
    bytes_at psegsAUS m a (byte_list (prefix cs ++ [0])).
  Proof.
    intros C Z. assert (D:bytes_at psegsAUS m a (to_bytes cs)) by (pose proof (proj2 (proj1 C)) as H; cbn in H; now rewrite app_nil_r in H).
    destruct (S_A47_lib.cstr_split47 cs Z) as [rest E]. unfold to_bytes in D.
    rewrite E in D. change (prefix cs ++ 0 :: rest) with (prefix cs ++ [0] ++ rest) in D.
    rewrite app_assoc,map_app in D. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) D)).
  Qed.

  Lemma buffer R m a str : MessageStringAU.string_data R m a str ->
    TrampSysStmt2SAU.buf_asanA m R a (zlength str).
  Proof.
    intros (POS & BY & slack & DATA & PAD & TOP & SH & WIN & READ & SW).
    destruct (Z.eq_dec (zlength str) 0) as [E|E];[left;exact E|right].
    pose proof (@ATOP_hi rc). assert (N:0<zlength str) by (unfold zlength in *;lia).
    split;[eapply (WriteKitA.wk_shz_sub _ a (zlength str+1));[lia|lia|lia|lia|unfold zlength in *;lia|exact SH]|].
    split;[eapply WriteKitA.wk_asan_win_sub;[exact WIN|lia|lia|lia]|].
    split;[eapply WriteKitA.wk_win_shad_rng_sub;[exact SW|lia|lia|lia|lia]|].
    eapply ExecF.rng_sub;[exact READ|lia|unfold zlength in *;lia].
  Qed.

  Lemma apart L R st m LB LA LBL FK first d p g :
    let ks := GzCallAU.gz_blocksA (LB ++ first :: LA) LBL FK in
    AMalloc_iface.AHEAP AI L R st ks m ->
    GzStateBlkA.blk_isA (LibBlkMapA.bmapA (d_blocks (d:ds44)) LBL) (GzStateS.gz_self g) p 248 ->
    forall x, LibBlkMapA.ab3_addr first <= x < LibBlkMapA.ab3_addr first + LibBlkMapA.ab3_size first ->
      ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) p g x.
  Proof.
    intros ks H (self & E & P & SZ) x X F.
    assert (B:exists k,In k LBL /\ LibBlkMapA.ab3_addr k<=x<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
    { destruct F as [Y|(b & k & _ & _ & EQ & Y)].
      - exists self;split;[eapply LibBlkMapA.bmapA_In;exact E|lia].
      - exists k;split;[eapply LibBlkMapA.bmapA_In;exact EQ|exact Y]. }
    destruct B as (k & IN & Y).
    set (f:=GzCallAU.to_ablockS first). set (h:=GzCallAU.to_ablockS k).
    assert (SHAPE: ks = map GzCallAU.to_ablockS LB ++ f :: (map GzCallAU.to_ablockS LA ++ map GzCallAU.to_ablockS LBL ++ FK)).
    { unfold ks,GzCallAU.gz_blocksA,f. rewrite !map_app. cbn [map]. now rewrite <- !app_assoc. }
    assert (HIN:In h (map GzCallAU.to_ablockS LA ++ map GzCallAU.to_ablockS LBL ++ FK)).
    { apply in_or_app;right;apply in_or_app;left;now apply in_map. }
    assert (NE:f<>h).
    { pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ H) as ND. rewrite SHAPE in ND.
      intro EQ. apply (List.NoDup_remove_2 _ _ _ ND). apply in_or_app;right;now rewrite EQ. }
    destruct (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ f h H
      ltac:(rewrite SHAPE;apply in_or_app;right;now left)
      ltac:(rewrite SHAPE;apply in_or_app;right;now right) NE) as [G|G];
      destruct first as [[i a] n], k as [[j b] l]; cbn in *; lia.
  Qed.
End Arena.
