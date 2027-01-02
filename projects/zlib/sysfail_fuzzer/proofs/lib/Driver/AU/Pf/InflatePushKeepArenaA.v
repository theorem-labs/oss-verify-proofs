(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCursorAccessA InflatePushReportEntryA
  InflatePushSeparateA QueryAccessA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_cstrWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Module Access := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorAccessA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.

Module Rep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Tables := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module Separate := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushSeparateA.
Module Query := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.QueryAccessA.
Module Report := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.
Module Words := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcKitA.
Module StringWalk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_cstrWA.
Local Lemma word4 m a bs : rw_cells psegsAUS m a [CB 4 bs] -> exists w,rw_cells psegsAUS m a [C4 w].
Proof.
  intros (([size _] & bytes) & wr). exists (le_bytes_to_word bs). split;[split|].
  - cbn;tauto.
  - cbn [cells_bytes cbytes] in bytes|-*;rewrite app_nil_r in bytes|-*.
    rewrite F_fmt_fp_lib.le4_of_bytes by exact size. exact bytes.
  - exact wr.
Qed.

Lemma ready {rc:runConstT} F R d s m c la lbl err b pv :
  MemInvAo LR HP AI F R d s m c la lbl err -> In b (lib_arenaA la) ->
  pv=ab3_addr b+16 -> 128<=ab3_size b -> pv mod 8=0 ->
  Access.ready R m pv /\ pv+112<=ATOP.
Proof.
  intros (_ & _ & _ & _ & _ & heap & _) owned base size aligned.
  assert (listed:In b (ac_lb F++la++lbl)) by (apply in_or_app;right;apply in_or_app;left;now apply In_lib_arenaA).
  destruct (blkA_range AI _ _ _ _ _ _ _ _ heap listed) as (region & _ & ceiling).
  pose proof (Block.ablk_lin _ _ region) as (image & low & _ & high).
  pose proof (Query.slice F R (psa_m s) m la lbl heap b (In_LBa_l _ _ _ _ listed)) as slice.
  assert (extent:Block.ablk pv (pv+112)) by (eapply Block.ablk_sub;[exact region|lia|lia]).
  split;[|lia]. split;[exact extent|]. split;[exact aligned|].
  split;[exact (proj1 (proj2 (proj2 (slice pv 112 ltac:(lia) ltac:(lia) ltac:(lia)))))|]. split.
  - destruct b as [[p a] n]. change (pv=a+16) in base. change (128<=n) in size.
    change (Block.AIMG_HI<=a) in image. change (0<=a) in low.
    destruct (Heap.AI_block AI _ _ _ _ _ p a n heap (In_LBa_l _ _ _ _ listed)) as (_ & _ & _ & _ & _ & wr & _).
    assert (cells:forall x k, pv<=x -> x+Z.of_nat k<=pv+112 -> exists bs,rw_cells psegsAUS m x [CB k bs]).
    { intros x k starts ends. apply (Words.cb_of_wrA m a n x k wr);[lia|lia|right;exact image]. }
    destruct (cells pv 8%nat ltac:(lia) ltac:(lia)) as [ii wii],
      (cells (pv+8) 4%nat ltac:(lia) ltac:(lia)) as [ic wic],
      (cells (pv+24) 8%nat ltac:(lia) ltac:(lia)) as [oi woi],
      (cells (pv+32) 4%nat ltac:(lia) ltac:(lia)) as [oc woc].
    destruct (word4 _ _ _ wic) as [ic' wi],(word4 _ _ _ woc) as [oc' wo].
    exists (le_bytes_to_word ii),ic',(le_bytes_to_word oi),oc'.
    split;[now apply StringWalk.rw_cells_CB8_C8A|]. split;[exact wi|]. split;[now apply StringWalk.rw_cells_CB8_C8A|exact wo].
  - intros k bound multiple. apply Report.shadow_read;[lia|lia|Z.div_mod_to_equations;lia|].
    intros q n l h pos;apply slice;lia.
Qed.

Definition vacant (d:DS) (ps:list Z) pv :=
  forall j,(j<16)%nat -> h_p (nth j (d_h d) h_empty)<>None -> nth j ps 0<>pv.
Definition fine (d:DS) ps la lbl ha a := statics_rngA a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA (d_t d) la ha a \/
  exists j,(j<16)%nat /\ slot_fpA (bmapA (d_blocks d) lbl) (nth j ps 0) (nth j (d_h d) h_empty) a.

Lemma fine_frame m m' d ps la lbl ha :
  Full.librepFullAH ha m d ps la lbl -> keepsA m m' (fine d ps la lbl ha) ->
  Full.librepFullAH ha m' d ps la lbl.
Proof.
  intros (statics & (tables & slots) & unchanged) preserved.
  split;[|split;[split|exact unchanged]].
  - assert (cell:forall x cs,rw_cells psegsAUS m x cs ->
      (forall a,x<=a<x+Z.of_nat (cells_size cs) -> statics_rngA a) -> rw_cells psegsAUS m' x cs).
    { intros x cs old inside. eapply Rep.rw_cells_keepA;[exact old|].
      intros a range hit. apply (preserved a range);left;now apply inside. }
    destruct statics as [((armed & bounded & alloc) & (w1 & c1) & (w2 & c2) & (w3 & c3) & (w4 & c4)) fa].
    split;[split;[exists armed;split;[exact bounded|]|split;[exists w1|split;[exists w2|split;[exists w3|exists w4]]]]|];
      (apply cell;[assumption|]);intros a bounds;cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in bounds;
      unfold statics_rngA;lia.
  - eapply Tables.trepA_frame;[exact tables|]. intros a range hit;apply preserved;[exact range|right;now left].
  - intros j small. pose proof Full.rep_lawsA_full as (df & inf & _ & _ & _ & _ & _ & _ & _ & _ &
      gzdf & gzinf & gzrun & gzdfmap & gzinfmap & gzrunmap & _).
    eapply Rep.slot_repA_frame;first [eassumption|exact (slots j small)|idtac].
    intros a range hit;apply preserved;[exact range|right;right;now exists j].
Qed.

Section Evicted.
Context {rc:runConstT} (F:actxA) (R:footprint) (s:PStateA) (m:mem) (d:DS) (ps:list Z)
  (la lbl:list (aptrA*Z*Z)) (ha:Z->option Z) (pv:Z) (b:aptrA*Z*Z).
Hypotheses (heap:Heap.AHEAP AI (ac_L F) R (psa_m s) (LBa F la lbl) m)
  (owned:In b (lib_arenaA la)) (base:pv=ab3_addr b+16) (size:128<=ab3_size b)
  (library:Full.librepFullAH ha m d ps la lbl) (vacated:vacant d ps pv)
  (table:forall a,pv<=a<pv+112 -> ~OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA (d_t d) la ha a).
Let block_at k a:=ab3_addr k<=a<ab3_addr k+ab3_size k.
Local Lemma allocated k : In k (la++lbl) -> In k (ac_lb F++la++lbl).
Proof. intro inside;apply in_or_app;now right. Qed.
Local Lemma same_address k l : to_ablock k=to_ablock l -> ab3_addr k=ab3_addr l.
Proof. destruct k as [[p a] n],l as [[q x] y];intros eq;now inversion eq. Qed.
Local Lemma other_payload ptr n x : ptr<>pv -> in_lib_arenaA la ptr n -> ptr<=x<ptr+n ->
  (exists k,In k (la++lbl) /\ block_at k x) /\ ~ (pv<=x<pv+112).
Proof.
  intros other (k & pay & ptr_base & ptr_size) within.
  pose proof (In_lib_arenaA _ _ (Rep.pay_arenaA_sub _ _ pay)) as arena.
  assert (member:In k (la++lbl)) by (apply in_or_app;now left).
  split;[exists k;split;[exact member|unfold block_at;lia]|].
  assert (different:to_ablock b<>to_ablock k) by (intros eq;apply other;pose proof (same_address _ _ eq);lia).
  pose proof (Heap.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap
    (In_LBa_l _ _ _ _ (allocated b (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ owned)))))
    (In_LBa_l _ _ _ _ (allocated k member)) different) as apart.
  change (ab3_addr b+ab3_size b<=ab3_addr k \/ ab3_addr k+ab3_size k<=ab3_addr b) in apart;lia.
Qed.
Local Lemma library_block ids x : fp_blksA (bmapA (d_blocks d) lbl) ids x ->
  (exists k,In k (la++lbl) /\ block_at k x) /\ ~ (pv<=x<pv+112).
Proof.
  intros (id & k & _ & stored & within). pose proof (Rep.bmapA_In _ _ _ _ stored) as member.
  split;[exists k;split;[apply in_or_app;now right|exact within]|].
  intros inside. eapply (Separate.distinct F la lbl (ac_L F) R (psa_m s) m heap b k x owned);
    [apply in_or_app;now right|change (ab3_addr b<=x<ab3_addr b+ab3_size b);lia|exact within].
Qed.
Local Lemma shadow_away (X:Z->Prop) x :
  (forall y,X y -> (exists k,In k (la++lbl) /\ block_at k y) /\ ~(pv<=y<pv+112)) ->
  with_shadowA X x -> ~(pv<=x<pv+112).
Proof.
  intros where_at [here|(y & here & ->)];[exact (proj2 (where_at _ here))|].
  destruct (proj1 (where_at _ here)) as (k & member & inside).
  pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap (allocated _ member)) as (region & _ & bound).
  pose proof (Block.ablk_lin _ _ region) as (_ & low & _).
  pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap (allocated b (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ owned))))) as (header & _).
  assert (block:Block.ablk pv (pv+112)) by (eapply Block.ablk_sub;[exact header|lia|lia]).
  pose proof (@ATOP_hi rc). unfold block_at in inside. pose proof (Access.shadow_separation pv y block ltac:(lia) ltac:(lia));lia.
Qed.
Theorem disjoint x : fine d ps la lbl ha x -> ~(pv<=x<pv+112).
Proof.
  intros [static|[tables|(j & small & slot)]].
  - pose proof (Rep.statics_rngA_dslc x static) as bounds.
    pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap (allocated b (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ owned))))) as [header _].
    pose proof (Block.ablk_lin _ _ header) as [image _].
    unfold A_DSLC_HI,Block.AIMG_HI in *;lia.
  - intros inside;exact (table x inside tables).
  - destruct library as (_ & [_ slots] & _). specialize (slots j small).
    destruct slots as (_ & _ & slots). unfold slot_fpA in slot.
    specialize (vacated j small). destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist|gz|fd]|] eqn:entry;
      try rewrite entry in slots;try contradiction.
    + destruct slots as (_ & _ & pay). exact (proj2 (other_payload _ _ _ (vacated ltac:(discriminate)) pay slot)).
    + destruct slots as (_ & _ & pay). exact (proj2 (other_payload _ _ _ (vacated ltac:(discriminate)) pay slot)).
    + destruct slots as [pay _]. eapply shadow_away;[|exact slot]. intros y [strm|lib].
      * exact (other_payload _ _ _ (vacated ltac:(discriminate)) pay strm).
      * exact (library_block _ _ lib).
    + destruct slots as [pay _]. eapply shadow_away;[|exact slot]. intros y [strm|lib].
      * exact (other_payload _ _ _ (vacated ltac:(discriminate)) pay strm).
      * exact (library_block _ _ lib).
    + eapply shadow_away;[|exact slot]. exact (library_block _).
Qed.
End Evicted.
