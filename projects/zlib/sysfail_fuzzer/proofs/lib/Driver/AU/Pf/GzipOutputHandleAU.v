(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzLeafRebuildAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectHandleAU GzipDirectMemoryAU GzipDirectInputAU GzipCompEntryAU GzipFlagStoreAU GzipCompressErrorStateAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Section Output.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Lemma write L R st L' R' st' lb lbl fk m m' d g p op b os k q z ds :
  let g' := GzipOutputState.result op g in let map := bmapA (DState.d_blocks d) lbl in
  let base := ab3_addr k in let blocks := GzCallAU.gz_blocksA lb lbl fk in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' -> handle m d lbl p g ->
  gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds -> gz_next_out g = GpBuf q ->
  gz_out g = Some (b,os) -> map b = Some k -> GzipOutputState.valid op g q ->
  Frame.wmono psegsAUS m m' ->
  (forall a, gzfpA map p g a -> ~ GzipOutputState.touched p a -> m' (wa a) = m (wa a)) ->
  rw_cells psegsAUS m' (p+8) [GzStateP.c8 (base+gz_next g')] ->
  rw_cells psegsAUS m' (p+76) [GzStateP.c4 (gz_again g')] ->
  rw_cells psegsAUS m' (p+160) [GzStateP.c8 (GzStateP.gz_ptr_val base (gz_next_out g'))] ->
  rw_cells psegsAUS m' (p+168) [GzStateP.c4 (gz_avail_out g')] ->
  GzipCompressErrorStateAU.state m d lbl g m' d lbl g' p.
Proof.
  intros g' map base blocks heap heap' (mode & rep & have & (well & cursor) & owned)
    size direct stream next output mapped valid mono kept f8 f76 f160 f168.
  pose proof rep as (pa & ma & ia & oa & nx & stw & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    self & cells & l1 & l2 & l3 & l4 & ranges & rest & missing & modes & apart & block).
  destruct rest as (path & pathmem & pathshadow & msg & storage & stream_rep).
  assert (ready : GzStateP.gz_bufs g = true).
  { unfold GzStateP.gz_bufs. apply Bool.negb_true_iff, Z.eqb_neq. exact size. }
  destruct (storage ready) as [oldin oldout].
  rewrite (GzipOutputState.window _ _ _ _ mode stream next) in oldout. cbn [fst snd] in oldout.
  assert (oa_addr : base = oa).
  { pose proof oldout as bounds. rewrite output in bounds.
    destruct bounds as [(kb & found & addr & span) _].
    change (map b = Some kb) in found. rewrite mapped in found. now injection found as <-. }
  subst oa.
  assert (rest' : GzStateAU.gzrestA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m map p g' pa ma ia base).
  { pose proof (GzipOutputState.output_window op g q z ds mode stream next) as interval.
    destruct op as [n|]. all: split; [exact path|]; split; [exact pathmem|]; split; [exact pathshadow|];
      split; [exact msg|]; split; [|exact stream_rep]; intros _; split; [exact oldin|].
    all: unfold g'; rewrite interval; cbn [fst snd].
    - apply (GzipDirectHandleAU.gzcm_buf_subA _ _ _ _ _ _ _ _ oldout); cbn [GzipOutputState.valid] in valid; lia.
    - exact (GzipDirectHandleAU.gzcm_buf_emptyA _ _ _ _ _ _ oldout). }
  assert (preserve : GzLeafRebuildAU.gz_stw_keepA map p g m m').
  { eapply GzipFlagStoreAU.frame; [exact heap|exact heap'|exact self|exact owned|exact apart|].
    intros a fp off. apply kept; [exact fp|]. unfold GzStateP.gz_state_w in off. unfold GzipOutputState.touched. lia. }
  assert (physical : GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m' map p g').
  { eapply (GzLeafRebuildAU.gzrepA_rebuild _ _ m m' map p g g' pa ma ia base nx stw jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA|
       apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA|
       exact rep|apply GzipOutputState.same_blocks|exact rest'|apply GzipOutputState.ranges; exact ranges|
       destruct op; exact missing|destruct op; exact modes|exact l1|exact l2|exact l3|exact l4|exact mono|exact preserve|].
    eapply (GzipOutputState.cells _ _ _ _ op g q z ds); [exact mode|exact direct|exact size|exact stream|exact next|
      exact cells|exact mono|intros a inside; exact (kept a (or_introl inside))|exact f8|exact f76|exact f160|exact f168]. }
  assert (cursor' : gz_size g <> 0 -> exists bi bs ki, gz_in g = Some (bi,bs) /\ map bi = Some ki /\
    rw_cells psegsAUS m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr ki) (gz_next_in g))]).
  { intros nz. destruct (cursor nz) as (bi & bs & ki & inp & found & ptr).
    exists bi,bs,ki. split; [exact inp|]. split; [exact found|].
    apply (GzStateP.rw_cells_agree _ _ _ _ _ ptr mono). cbn [cells_size GzStateP.c8 csize].
    intros a inside. apply kept; [left; lia|unfold GzipOutputState.touched; lia]. }
  pose proof (GzipOutputState.invariant op g q next valid) as [relaxed strict].
  assert (inputs : GzWriteSAU.in_bytes_keptAU map g m m').
  { intros bi bs ki a at_b found inside. pose proof (GzStateP.in_owned_in g bi bs at_b) as member.
    apply kept; [apply (GzipFlagStoreAU.footprint _ _ _ apart self); right; exists bi,ki; auto|].
    destruct (apart bi ki member found); unfold GzipOutputState.touched; lia. }
  destruct op; split; [exact (conj mode (conj physical (conj have (conj (conj (relaxed well) cursor') owned))))|..].
  all: try exact (conj mode (conj physical (conj have (conj (conj (relaxed well) cursor') owned)))).
  all: split; [split; intros bi bs e; exists bs; exact (conj e eq_refl)|]; split.
  all: try (intros (_ & _ & _ & (ok & _) & _); exact (conj mode (conj physical (conj have (conj (conj (strict ok) cursor') owned))))).
  all: split; [apply Z.le_refl|]; split; [intros qi nq _; now exists qi|exact inputs].
Qed.
Lemma output_pointer m d lbl p g b os k :
  let map := bmapA (DState.d_blocks d) lbl in
  handle m d lbl p g -> gz_size g <> 0 -> gz_out g = Some (b,os) -> map b = Some k ->
  rw_cells psegsAUS m (p+56) [GzStateP.c8 (ab3_addr k)] /\ 0 < gz_size g < 2^31.
Proof.
  intros map (_ & rep & _ & (((_ & bound & limit & _ & _ & _ & _ & _ & _ & live) & _) & _) & _) size output mapped.
  destruct rep as (pa & ma & ia & oa & nx & stw & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _ & _ & _ & _ & _ & (_ & _ & _ & _ & storage & _) & _).
  assert (ready : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply Bool.negb_true_iff, Z.eqb_neq; exact size).
  pose proof (proj2 (storage ready)) as buf. rewrite output in buf.
  destruct buf as [(kb & found & addr & _) _]. change (map b = Some kb) in found.
  rewrite mapped in found; injection found as <-. rewrite addr.
  split.
  - exact (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m p _ 10 cells ltac:(cbn; lia)).
  - pose proof (proj1 (live size)) as capacity. clear -capacity bound limit; lia.
Qed.

Lemma address L R st lb lbl fk m d g p a :
  let map := bmapA (DState.d_blocks d) lbl in
  Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lbl fk) m -> handle m d lbl p g -> gzfpA map p g a ->
  bv_unsigned (wa a) = a /\ exists k, In k (lb ++ lbl) /\ ab3_addr k <= a < ab3_addr k+ab3_size k.
Proof.
  intros map heap (_ & rep & _ & _ & owned) fp.
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
  destruct (GzipDirectMemoryAU.footprint_block _ _ _ _ _ self owned fp) as (k & live & inside).
  assert (listed : In k (lb++lbl)) by (apply in_or_app; now right).
  assert (member : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lbl fk)).
  { apply in_or_app; left; now apply in_map. }
  pose proof (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as limits.
  change (0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k+ab3_size k <= ATOP) in limits.
  split; [apply wa_unsigned; pose proof (@ATOP_hi rc); clear -limits inside H; lia|].
  now exists k.
Qed.

Lemma ghost m d lbl g m' dk dk' g' p :
  DState.d_blocks dk' = DState.d_blocks dk ->
  GzipCompressErrorStateAU.state m d lbl g m' dk lbl g' p ->
  GzipCompressErrorStateAU.state m d lbl g m' dk' lbl g' p.
Proof.
  unfold GzipCompressErrorStateAU.state,GzWriteSAU.gz_whandle_cAU,GzWriteSAU.gz_whandleAU. intros ->. auto.
Qed.

Lemma wrote L R st L' R' st' lb lbl fk m m' d d' g p b os k q z ds n :
  let map := bmapA (DState.d_blocks d) lbl in let base := ab3_addr k in let blocks := GzCallAU.gz_blocksA lb lbl fk in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' -> handle m d lbl p g ->
  gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds -> gz_next_out g = GpBuf q ->
  gz_out g = Some (b,os) -> map b = Some k -> gz_next g <= n <= q -> DState.d_blocks d' = DState.d_blocks d ->
  Frame.wmono psegsAUS m m' ->
  (forall x : word, (exists k', In k' (lb++lbl) /\ ab3_addr k' <= bv_unsigned x < ab3_addr k'+ab3_size k') ->
    ~ (p+76 <= bv_unsigned x < p+80) -> ~ (p+8 <= bv_unsigned x < p+16) -> m' x = m x) ->
  rw_cells psegsAUS m' (p+8) [GzStateP.c8 (base+n)] -> rw_cells psegsAUS m' (p+76) [GzStateP.c4 0] ->
  rw_cells psegsAUS m' (p+160) [GzStateP.c8 (base+q)] -> rw_cells psegsAUS m' (p+168) [GzStateP.c4 (gz_avail_out g)] ->
  GzipCompressErrorStateAU.state m d lbl g m' d' lbl (gz_set_next n (gz_set_again 0 g)) p.
Proof.
  intros map base blocks heap heap' h size direct stream next output mapped digits same mono kept f8 f76 f160 f168.
  apply (ghost _ _ _ _ _ d _ _ _ same).
  apply (write L R st L' R' st' lb lbl fk m m' d g p (GzipOutputState.Wrote n) b os k q z ds);
    [exact heap|exact heap'|exact h|exact size|exact direct|exact stream|exact next|exact output|exact mapped|exact digits|
     exact mono| |exact f8|exact f76| |exact f168].
  - intros a fp outside. destruct (address _ _ _ _ _ _ _ _ _ _ _ heap h fp) as [word_a witness].
    apply kept; rewrite word_a; [exact witness|unfold GzipOutputState.touched in outside; lia|unfold GzipOutputState.touched in outside; lia].
  - change (rw_cells psegsAUS m' (p+160) [GzStateP.c8 (GzStateP.gz_ptr_val base (gz_next_out g))]).
    now rewrite next.
Qed.

Lemma reuse L R st L' R' st' lb lbl fk m m' d g p b os k q z ds :
  let map := bmapA (DState.d_blocks d) lbl in let base := ab3_addr k in let blocks := GzCallAU.gz_blocksA lb lbl fk in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' -> handle m d lbl p g ->
  gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds -> gz_next_out g = GpBuf q ->
  gz_out g = Some (b,os) -> map b = Some k ->
  Frame.munch [(p+8,p+16);(p+160,p+168);(p+168,p+172)] m m' -> Frame.wmono psegsAUS m m' ->
  rw_cells psegsAUS m' (p+8) [GzStateP.c8 base] -> rw_cells psegsAUS m' (p+160) [GzStateP.c8 base] ->
  rw_cells psegsAUS m' (p+168) [GzStateP.c4 (gz_size g)] ->
  GzipCompressErrorStateAU.state m d lbl g m' d lbl (GzipOutputState.result GzipOutputState.Reuse g) p.
Proof.
  intros map base blocks heap heap' h size direct stream next output mapped changed mono f8 f160 f168.
  apply (write L R st L' R' st' lb lbl fk m m' d g p GzipOutputState.Reuse b os k q z ds);
    [exact heap|exact heap'|exact h|exact size|exact direct|exact stream|exact next|exact output|exact mapped|exact I|
     exact mono| | | | |exact f168].
  - intros a fp outside. destruct (address _ _ _ _ _ _ _ _ _ _ _ heap h fp) as [word_a _]. apply changed.
    rewrite word_a. change (~ (p+8 <= a < p+16) /\ ~ (p+160 <= a < p+168) /\ ~ (p+168 <= a < p+172) /\ True). unfold GzipOutputState.touched in outside. intuition lia.
  - change (rw_cells psegsAUS m' (p+8) [GzStateP.c8 (base+0)]). now rewrite Z.add_0_r.
  - destruct (GzipDirectInputAU.write_fields _ _ _ _ _ _ (proj1 (proj2 h))) as [_ [previous _]].
    eapply Frame.rw_cells_transport; [exact previous|exact changed|exact mono|].
    cbn [Frame.disjoint_from fst snd cells_size csize GzStateP.c4]. intuition lia.
  - change (rw_cells psegsAUS m' (p+160) [GzStateP.c8 (base+0)]). now rewrite Z.add_0_r.
Qed.
End Output.
