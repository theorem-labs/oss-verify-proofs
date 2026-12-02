(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipWriteFlag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzCallA GzCallInstSA GzRepsCA GzRepsCKeepA GzStateKeepA GzStateRebuildA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectMemoryA GzipCompressErrorStateA GzipCompEntryA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fields dr ir m map p g :
  GzStateA.gzrepA dr ir m map p g -> gz_mode g = GZ_WRITE ->
  rw_cells psegsAS m (p+104) [GzStateP.c4 (gz_reset g)] /\ rw_cells psegsAS m (p+108) [GzStateP.c4 (gz_finish g)].
Proof.
  intros (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _) mode.
  pose proof (GzipCompEntryA.gzcm_cells_nthA psegsAS m p _ 20 cells ltac:(cbn; lia)) as reset.
  pose proof (GzipCompEntryA.gzcm_cells_nthA psegsAS m p _ 21 cells ltac:(cbn; lia)) as finish.
  cbn [GzStateP.gz_cells firstn nth cells_size csize GzStateP.c4 GzStateP.c8] in reset,finish.
  assert (writer : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; now rewrite mode).
  rewrite writer in reset,finish. exact (conj reset finish).
Qed.

Section Store.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

Lemma footprint map p g : gz_apartA map g p -> blk_isA map (gz_self g) p 248 ->
  forall x, p <= x < p+248 \/ gz_blks_fpA map (gz_ownedA g) x -> gzfpA map p g x.
Proof.
  intros apart self.
  intros x [inside|(b & k & live & found & inside)]; [now left|right].
  exists b,k. exact (conj (or_intror live) (conj (GzStateA.owned_not_selfA _ g p b apart self live) (conj found inside))).
Qed.

Lemma frame L R st L' R' st' lb lbl fk m m' map g p :
  let blocks := GzCallA.gz_blocksA lb lbl fk in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' ->
  blk_isA map (gz_self g) p 248 -> gz_in_heapA map g lbl -> gz_apartA map g p ->
  (forall x, gzfpA map p g x -> ~ GzStateP.gz_state_w p x -> m' (wa x) = m (wa x)) ->
  GzStateRebuildA.gz_stw_keepA map p g m m'.
Proof.
  intros blocks heap heap' self owned apart unchanged.
  destruct (GzipDirectMemoryA.handle_shadow AI _ _ _ _ _ _ lb lbl fk m m' map g p heap heap' self owned) as [shadow shadow0].
  split; [|split].
  - intros x fp off. exact (unchanged x (footprint _ _ _ apart self x fp) off).
  - intros x fp. exact (shadow x (footprint _ _ _ apart self x fp)).
  - intros b k live found. exact (shadow0 b k (or_intror live) found).
Qed.

Lemma write L R st lb lbl fk m m' d g p finish v :
  let addr := p+GzipWriteFlag.offset finish in let g' := GzipWriteFlag.set_flag finish v g in
  let blocks := GzCallA.gz_blocksA lb lbl fk in let map := bmapA (DState.d_blocks d) lbl in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L R st blocks m' -> handle m d lbl p g ->
  (v = 0 \/ v = 1) -> Frame.munch [(addr,addr+4)] m m' -> Frame.wmono psegsAS m m' ->
  rw_cells psegsAS m' addr [GzStateP.c4 v] -> GzipCompressErrorStateA.state m d lbl g m' d lbl g' p.
Proof.
  intros addr g' blocks map heap heap' (mode & rep & have & (well & cursor) & owned) bit changed mono field.
  pose proof rep as (pa & ma & ia & oa & nx & stw & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    self & cells & l1 & l2 & l3 & l4 & ranges & rest & missing & modes & apart & block).
  assert (index_range : 104 <= GzipWriteFlag.offset finish <= 108) by (destruct finish; cbn [GzipWriteFlag.offset]; lia).
  assert (kept : forall x, gzfpA map p g x -> ~ (addr <= x < addr+4) -> m' (wa x) = m (wa x)).
  { intros x fp outside. destruct (GzipDirectMemoryA.footprint_block map lbl g p x self owned fp) as (k & listed & inside).
    assert (member : In (GzCallA.to_ablockS k) blocks) by (apply in_or_app; left; apply in_map; apply in_or_app; now right).
    pose proof (GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as limits.
    change (0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k+ab3_size k <= ATOP) in limits.
    apply changed. rewrite wa_unsigned by (pose proof (@ATOP_hi rc); clear -limits inside H; lia).
    exact (conj outside I). }
  assert (preserve : GzStateRebuildA.gz_stw_keepA map p g m m').
  { eapply frame; [exact heap|exact heap'|exact self|exact owned|exact apart|].
    intros x fp off. apply kept; [exact fp|]. unfold GzStateP.gz_state_w in off. unfold addr. lia. }
  assert (physical : GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m' map p g').
  { eapply (GzStateRebuildA.gzrepA_rebuild _ _ m m' map p g g' pa ma ia oa nx stw jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [apply GzStateKeepA.gz_defrep_frame_of_keepA; exact GzRepsCKeepA.gz_defrepCA_keepA|
       apply GzStateKeepA.gz_infrep_frame_of_keepA; exact GzRepsCKeepA.gz_infrepCA_keepA|
       exact rep|apply GzipWriteFlag.same_blocks|destruct finish; exact rest|exact (GzipWriteFlag.ranges _ _ _ bit ranges)|
       destruct finish; exact missing|destruct finish; exact modes|exact l1|exact l2|exact l3|exact l4|exact mono|exact preserve|].
    eapply GzipWriteFlag.cells; [exact mode|exact cells|exact changed|exact mono|exact field]. }
  assert (cursor' : gz_size g <> 0 -> exists b bs k, gz_in g = Some (b,bs) /\ map b = Some k /\
    rw_cells psegsAS m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in g))]).
  { intros size. destruct (cursor size) as (b & bs & k & at_b & found & ptr).
    exists b,bs,k. split; [exact at_b|]. split; [exact found|].
    eapply Frame.rw_cells_transport; [exact ptr|exact changed|exact mono|].
    cbn [Frame.disjoint_from fst snd cells_size GzStateP.c8 csize]. unfold addr. intuition lia. }
  pose proof (GzipWriteFlag.invariant finish g v bit) as [relaxed strict].
  assert (inputs : GzWriteSA.in_bytes_keptA map g m m').
  { intros b bs k x at_b found inside. pose proof (GzStateP.in_owned_in g b bs at_b) as member.
    apply kept; [apply (footprint _ _ _ apart self); right; exists b,k; auto|]. destruct (apart b k member found); unfold addr; lia. }
  destruct finish; split; [exact (conj mode (conj physical (conj have (conj (conj (relaxed well) cursor') owned))))|..].
  all: try exact (conj mode (conj physical (conj have (conj (conj (relaxed well) cursor') owned)))).
  all: split; [split; intros b bs e; exists bs; exact (conj e eq_refl)|]; split.
  all: try (intros (_ & _ & _ & (valid & _) & _); exact (conj mode (conj physical (conj have (conj (conj (strict valid) cursor') owned))))).
  all: split; [apply Z.le_refl|]; split; [intros q nq _; now exists q|exact inputs].
Qed.
End Store.
