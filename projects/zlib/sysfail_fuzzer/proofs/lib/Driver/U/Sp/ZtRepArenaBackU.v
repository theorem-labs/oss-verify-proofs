(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma obuf_back : forall (m m0 : mem) blk LA HA key o,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.obuf_cells m (blk :: LA) HA key o ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.obuf_cells m0 LA HA key o ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.obuf_cells m LA HA key o.
Proof.
  intros m m0 blk LA HA key [l|] H H0; [| exact I]. cbn in H, H0 |- *.
  destruct H as (p & Hp & _ & RW & B1 & B2 & B3 & F). destruct H0 as (p0 & Hp0 & IA0 & _).
  rewrite Hp in Hp0. injection Hp0 as <-.
  exists p. split; [exact Hp|]. split; [exact IA0|]. split; [exact RW|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3| exact F].
Qed.

 
Lemma head_back : forall (m m0 : mem) blk LA HA e,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_rep m (blk :: LA) HA e ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_rep m0 LA HA e ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_rep m LA HA e.
Proof.
  intros m m0 blk LA HA [id g] H H0. cbn in H, H0 |- *.
  destruct H as (P & (s & Hs & _ & GC) & O1 & O2 & O3). destruct H0 as (_ & (s0 & Hs0 & IA0 & _) & O1' & O2' & O3').
  rewrite Hs in Hs0. injection Hs0 as <-.
  split; [exact P|]. split; [exists s; split; [exact Hs| split; [exact IA0| exact GC]]|].
  split; [exact (obuf_back m m0 blk LA HA _ _ O1 O1')|]. split; [exact (obuf_back m m0 blk LA HA _ _ O2 O2')|].
  exact (obuf_back m m0 blk LA HA _ _ O3 O3').
Qed.

 
Lemma view_back : forall (m m0 : mem) blk LA HA t t0 e, DslZlibS.zt_heads t = DslZlibS.zt_heads t0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.view_rep m (blk :: LA) HA t e ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.view_rep m0 LA HA t0 e ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.view_rep m LA HA t e.
Proof.
  intros m m0 blk LA HA t t0 [id b] Eh H H0. cbn in H, H0 |- *. rewrite <- Eh in H0.
  destruct H as (O1 & O2 & O3). destruct H0 as (O1' & O2' & O3').
  split; [exact (obuf_back m m0 blk LA HA _ _ O1 O1')|]. split; [exact (obuf_back m m0 blk LA HA _ _ O2 O2')|].
  exact (obuf_back m m0 blk LA HA _ _ O3 O3').
Qed.

 
Lemma sc_win_cons : forall (blk : block) LA, (4 <= length LA)%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.sc_win_blk (blk :: LA) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.sc_win_blk LA.
Proof.
  intros blk LA H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.sc_win_blk. cbn [length].
  replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. reflexivity.
Qed.

Lemma win_back : forall (m m0 : mem) t t0 blk LA,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.win_rep m t (blk :: LA) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.win_rep m0 t0 LA ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.win_rep m t LA.
Proof.
  intros m m0 t t0 blk LA (_ & b & Hb & Sz & RW) (L4 & _). split; [exact L4|].
  exists b. rewrite <- (sc_win_cons blk LA L4). split; [exact Hb| split; [exact Sz| exact RW]].
Qed.

Lemma trep_ranges_cons : forall t (blk : block) LA HA, (4 <= length LA)%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep_ranges t (blk :: LA) HA = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep_ranges t LA HA.
Proof. intros t blk LA HA H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep_ranges. rewrite (sc_win_cons blk LA H). reflexivity. Qed.

 
Theorem trep_arena_back_ok : forall (m m0 : mem) t t0 LA HA (blk : block),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep m t (blk :: LA) HA ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep m0 t0 LA HA ->
  DslZlibS.zt_heads t = DslZlibS.zt_heads t0 -> DslZlibS.zt_ibufs t = DslZlibS.zt_ibufs t0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep m t LA HA.
Proof.
  intros m m0 t t0 LA HA blk (IH & W & HR & ND & HK & RA & VS & VR & NDI) (_ & W0 & HR0 & _ & _ & _ & _ & VR0 & _) Eh Ei.
  pose proof W0 as (L4 & _).
  rewrite <- Eh in HR0. rewrite <- Ei in VR0.
  split; [exact IH|]. split; [exact (win_back m m0 t t0 blk LA W W0)|].
  split.
  { apply Forall_forall. intros e He. apply (head_back m m0 blk LA HA e).
    - exact (proj1 (Forall_forall _ _) HR e He).
    - exact (proj1 (Forall_forall _ _) HR0 e He). }
  split; [exact ND|]. split; [exact HK|].
  split; [rewrite (trep_ranges_cons t blk LA HA L4) in RA; exact RA|].
  split; [exact VS|].
  split; [| exact NDI].
  apply Forall_forall. intros e He. apply (view_back m m0 blk LA HA t t0 e Eh).
  - exact (proj1 (Forall_forall _ _) VR e He).
  - exact (proj1 (Forall_forall _ _) VR0 e He).
Qed.
