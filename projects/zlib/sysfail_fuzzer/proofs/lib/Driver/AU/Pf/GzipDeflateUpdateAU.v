(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDeflateCells GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzCallAU GzCallInstSAU GzDeflCallSAU GzDeflCvSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateFrameAU GzipDirectHandleAU GzipDirectMemoryAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Lemma input_remaining m map g z' ds' o c ia :
  let g' := GzDeflBridgeP.gz_dupd g z' ds' o c in
  0 <= c <= gz_avail_in g ->
  GzStateAU.buf_okA m map (gz_in g) ia (fst (gz_in_live g)) (snd (gz_in_live g)) ->
  GzStateAU.buf_okA m map (gz_in g') ia (fst (gz_in_live g')) (snd (gz_in_live g')).
Proof.
  intros g' count buffer.
  change (gz_in g') with (gz_in g).
  change (gz_in_live g') with
    (match GzWrite_m.ptr_add (gz_next_in g) c with
     | GpBuf q => if gz_avail_in g-c =? 0 then (0,0) else (q,q+(gz_avail_in g-c))
     | GpAt _ => (0,0) end).
  unfold gz_in_live in buffer. destruct (gz_next_in g) as [q|a]; cbn [GzWrite_m.ptr_add].
  - destruct (Z.eqb_spec (gz_avail_in g-c) 0).
    + exact (GzipDirectHandleAU.gzcm_buf_emptyA _ _ _ _ _ _ buffer).
    + destruct (Z.eqb_spec (gz_avail_in g) 0); [lia|]. cbn [fst snd] in *.
      eapply GzipDirectHandleAU.gzcm_buf_subA; [exact buffer|lia|lia|lia].
  - exact buffer.
Qed.

Section Update.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma representation dr ir L R st st' lb lbl fk m m' sp map p g z ds z' ds' o c b os k q inp tail :
    let g' := GzDeflBridgeP.gz_dupd g z' ds' o c in
    let X := GzDeflCvSAU.gzd_cv_winA map (p+136) ds (ab3_addr k+q) (gz_avail_out g) in
    let blocks := GzCallAU.gz_blocksA lb lbl fk in
    Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L R st' blocks m' ->
    GzCallInstSAU.gzc_apresA AI blocks sp (fun x => X x \/ GzCallAU.gz_xsysA
      GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      (wa GzCallInstSAU.gzc_RATPA) x) m m' ->
    GzStateAU.gzrepA dr ir m map p g -> gz_in_heapA map g lbl ->
    gz_mode g = GZ_WRITE -> gz_size g <> 0 -> gz_strm g = GzDef z ds ->
    gz_out g = Some (b,os) -> map b = Some k -> gz_next_out g = GpBuf q ->
    gz_avail_out g = GzWrite_m.zlen os-q ->
    0 <= c <= gz_avail_in g -> GzWrite_m.zlen o <= gz_avail_out g -> Forall (fun x => 0 <= x < 256) o ->
    gz_def_blks ds' = gz_def_blks ds -> ZdRdiBlkDefU.dsk_blk ds' -> dr m' map (p+136) z' ds' ->
    rw_cells psegsAUS m (p+136) [C8 (wa inp)] ->
    (exists bi bytes ki, gz_in g = Some (bi,bytes) /\ map bi = Some ki /\
      rw_cells psegsAUS m (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr ki) (gz_next_in g))]) ->
    GzDeflCallSAU.gzd_cursorsA m' (p+136) (inp+c) (gz_avail_in g-c) (ab3_addr k+q+GzWrite_m.zlen o)
      (gz_avail_out g-GzWrite_m.zlen o) ->
    rw_cells psegsAUS m' (ab3_addr k+q) [CB (length o) (Stdio.to_bytes o); CB (Z.to_nat (gz_avail_out g-GzWrite_m.zlen o)) tail] ->
    GzWriteSAU.in_bytes_keptAU map g m m' /\ GzStateAU.gzrepA dr ir m' map p g' /\ gz_in_heapA map g' lbl /\
    exists bi bytes ki, gz_in g' = Some (bi,bytes) /\ map bi = Some ki /\
      rw_cells psegsAUS m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr ki) (gz_next_in g'))].
  Proof.
    intros g' X blocks heap heap' frame rep ownership mode size stream output mapped next room count fits values
      ids ds_ok defrep before (bi & bytes & ki & input & tab & model) (ci & ai & co & ao) written.
    rewrite Z.add_0_r in ci.
    replace (p+136+8) with (p+144) in ai by ring.
    replace (p+136+24) with (p+160) in co by ring. replace (p+136+32) with (p+168) in ao by ring.
    pose proof (GzipDeflateCells.advance_cursor _ _ _ _ inp _ _ c before model ci) as advanced.
    assert (same_ids : gz_blks g' = gz_blks g) by exact (GzDeflBridgeP.gz_blks_dupd_d g z ds z' ds' o c b os stream output ids).
    destruct rep as (pa & ma & ia & oa & nx & start & junk & how & eof & reset & finish & ni & no & av &
      pad1 & pad2 & zr1 & zr2 & self & cells & lp1 & lp2 & lz1 & lz2 & ranges &
      (path & pathname & pathsh & message & bufs & _) & _ & modes & apart & block).
    assert (ready : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; exact size).
    destruct (bufs ready) as (ibuf & obuf).
    assert (live_o : gz_out_live g = (gz_next g,q)) by (unfold gz_out_live; now rewrite mode,stream,next).
    rewrite live_o, output in obuf. cbn [fst snd GzStateAU.buf_okA] in obuf.
    destruct obuf as ((ko & mo & bo & so) & starts & ends & (pre & rest & contents) & osh).
    rewrite mapped in mo. injection mo as <-. subst oa.
    rewrite input in ibuf. destruct ibuf as ((ki' & mi & base_i & len_i) & ilo & ihi & (head_i & tail_i & cells_i) & ish).
    rewrite tab in mi. injection mi as <-. subst ia.
    pose proof (GzStateP.in_owned_in g bi bytes input) as own_i.
    pose proof (GzStateP.in_owned_out g b os output) as own_o.
    pose proof (GzStateP.in_owned_path g) as own_p.
    assert (distinct : List.NoDup (gz_blks g)) by (apply base.NoDup_ListNoDup; exact (proj1 ownership)).
    assert (listed : forall i t, In i (gz_blks g) -> map i = Some t -> In t lbl).
    { intros. eapply GzStateAU.gz_in_heapA_blk; eassumption. }
    pose proof (GzipDeflateFrameAU.kept_windows L R st lb lbl fk m map g p z ds b os k q (gz_avail_out g)
      ownership heap apart self stream output mapped ltac:(lia) ltac:(unfold GzWrite_m.zlen in room; lia))
      as (prefix_kept & other_kept & output_kept).
    fold X in prefix_kept,other_kept,output_kept.
    split.
    { intros i src t x at_i at_t inside.
      rewrite input in at_i. injection at_i as <- <-. rewrite tab in at_t. injection at_t as <-.
      assert (off : ~ X x).
      { eapply other_kept; [exact own_i|eapply GzDeflBridgeP.in_notin_strm_d; eassumption|
          eapply GzDeflBridgeP.blks_in_ne_out_d; eassumption|exact tab|exact inside]. }
      exact (proj1 (GzipDeflateFrameAU.listed_byte L R st lb lbl fk m m' sp X ki x heap frame
        (listed _ _ (or_intror own_i) tab) inside off)). }
    split; [|split].
    2: unfold gz_in_heapA; rewrite same_ids; exact ownership.
    2: exists bi,bytes,ki; exact (conj input (conj tab advanced)).
    assert (keep : forall t a cs, In t lbl -> ab3_addr t <= a ->
      a+Z.of_nat (cells_size cs) <= ab3_addr t+ab3_size t ->
      (forall x, a <= x < a+Z.of_nat (cells_size cs) -> ~ X x) ->
      rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs).
    { intros. eapply (GzipDeflateFrameAU.listed_cells L R st lb lbl fk m m' sp X); eassumption. }
    assert (sh : forall t n, In t lbl -> n <= ab3_size t -> GzStateAU.blk_shA m (ab3_addr t) n ->
      GzStateAU.blk_shA m' (ab3_addr t) n).
    { intros t n live len old. exact (GzipDeflateFrameAU.listed_shadow L R st L R st' lb lbl fk m m' t n heap heap' live len old). }
    assert (keep_other : forall i t cs, In i (GzStateP.gz_owned g) -> ~ In i (gz_strm_blks (gz_strm g)) ->
      i <> b -> map i = Some t -> Z.of_nat (cells_size cs) <= ab3_size t ->
      rw_cells psegsAUS m (ab3_addr t) cs -> rw_cells psegsAUS m' (ab3_addr t) cs).
    { intros i t cs member outside ne found len old. eapply (keep t); [eapply listed; [right;exact member|exact found]|lia|lia| |exact old].
      intros x range. eapply other_kept; [exact member|exact outside|exact ne|exact found|lia]. }
    pose proof self as (selfk & smap & saddr & slen).
    pose proof (listed _ _ (or_introl eq_refl) smap) as live_self.
    destruct (GzipDeflateFrameAU.stream_padding L R st' lb lbl fk m' selfk p heap' live_self saddr slen) as (z1 & z2 & h1 & h2).
    set (next_i := GzStateP.gz_ptr_val (ab3_addr ki) (GzWrite_m.ptr_add (gz_next_in g) c)) in *.
    exists pa,ma,(ab3_addr ki),(ab3_addr k),nx,start,junk,how,eof,reset,finish,next_i,0,0,pad1,pad2,z1,z2.
    split; [exact self|]. split.
    { eapply GzipDeflateCells.state_cells; [|exact advanced|exact ai|exact h1| |exact ao|exact h2].
      - rewrite GzDeflBridgeP.gz_cells_split_d in cells. apply Startup_kit.rw_cells_app in cells as [prefix _].
        eapply (keep selfk); [exact live_self|lia|change (p+136 <= ab3_addr selfk+ab3_size selfk); lia|exact prefix_kept|exact prefix].
      - rewrite next. exact co. }
    split; [exact lp1|]. split; [exact lp2|].
    split; [exact (proj1 (proj1 (proj1 h1)))|]. split; [exact (proj1 (proj1 (proj1 h2)))|].
    split; [exact (GzDeflBridgeP.gz_ranges_dupd_d _ _ _ _ _ ranges count fits values)|].
    split.
    { unfold GzStateAU.gzrestA. change (gz_path g') with (gz_path g). split; [exact path|]. pose proof path as (kp & pm & at_p & np). subst pa.
      split; [eapply keep_other; [exact own_p|apply GzDeflBridgeP.path_notin_strm_d; exact distinct|
        eapply GzDeflBridgeP.blks_path_ne_out_d; eassumption|exact pm|cbn [cells_size csize]; lia|exact pathname]|].
      split; [eapply sh; [eapply listed; [right;exact own_p|exact pm]|exact np|exact pathsh]|].
      split.
      - unfold GzStateAU.msg_okA in message |- *. unfold g'. rewrite GzDeflBridgeP.gz_dupd_msg.
        destruct (gz_msg g) as [|bm bs] eqn:msg; [exact message|].
        destruct message as (err & alloc & physical & shadow). pose proof alloc as (km & mm & <- & nm).
        pose proof (GzStateP.in_owned_msg g bm bs msg) as own_m.
        split; [exact err|]. split; [exact alloc|]. split.
        + eapply keep_other; [exact own_m|eapply GzDeflBridgeP.msg_notin_strm_d; eassumption|
            eapply GzDeflBridgeP.blks_msg_ne_out_d; eassumption|exact mm|cbn [cells_size csize]; lia|exact physical].
        + eapply sh; [eapply listed; [right;exact own_m|exact mm]|exact nm|exact shadow].
      - split; [|exact (conj defrep ds_ok)].
        intros _. split.
        + apply input_remaining; [exact count|]. rewrite input.
          split; [exists ki; auto|]. split; [exact ilo|]. split; [exact ihi|]. split.
          * exists head_i,tail_i. eapply keep_other; [exact own_i|eapply GzDeflBridgeP.in_notin_strm_d; eassumption|
              eapply GzDeflBridgeP.blks_in_ne_out_d; eassumption|exact tab|cbn [cells_size csize]; lia|exact cells_i].
          * eapply sh; [eapply listed; [right;exact own_i|exact tab]|exact len_i|exact ish].
        + unfold g'. rewrite (GzDeflBridgeP.gz_out_dupd_d _ _ _ _ _ _ _ _ output next),
            (GzDeflBridgeP.gz_out_live_dupd_d _ _ _ _ _ _ mode next).
          cbn [GzStateAU.buf_okA fst snd].
          assert (len : length (GzWrite_m.splice os q o) = length os)
            by (apply GzDeflBridgeP.splice_length_d; lia).
          rewrite len. split; [exists k; auto|].
          assert (olen : 0 <= GzWrite_m.zlen o) by (unfold GzWrite_m.zlen; lia).
          split; [lia|]. split; [unfold GzWrite_m.zlen in *; lia|]. split.
          * exists pre,tail. rewrite <- len.
            eapply GzipDeflateCells.output_cells; [exact starts|exact room|exact fits| |exact written].
            apply (proj1 (Startup_kit.rw_cells_app _ _ _
              [CB (Z.to_nat (gz_next g)) pre; CB (Z.to_nat (q-gz_next g)) (GzStateP.zbytes (gz_slice os (gz_next g) q))]
              [CB (length os-Z.to_nat q) rest])) in contents as [prefix _].
            eapply (keep k); [exact (listed _ _ (or_intror own_o) mapped)|lia|cbn [cells_size csize]; lia| |exact prefix].
            intros x range. apply output_kept. cbn [cells_size csize] in range. lia.
          * eapply sh; [exact (listed _ _ (or_intror own_o) mapped)|exact so|exact osh]. }
    split; [intros uninit; change (GzStateP.gz_bufs g = false) in uninit; congruence|]. split; [exact modes|].
    split; [unfold gz_apartA,gz_ownedA; rewrite same_ids; exact apart|].
    destruct block as (aligned & zero & client). split; [exact aligned|]. split; [|exact client].
    pose proof (GzipDirectMemoryAU.handle_shadow AI L R st L R st' lb lbl fk m m' map g p heap heap' self ownership) as (shadow & _).
    eapply GzStateAU.shz0_agreeA; [destruct cells as (_ & lo & _); exact lo|lia|exact zero|].
    intros x inside. apply shadow. now left.
  Qed.
End Update.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDeflateInvariant GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCompressErrorStateAU.

Local Opaque deflate_gm.
Section Return.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma returned L R st lb lbl fk m m' sp d p g ext flush z ds ds' zr b os k q inp tail :
    let map := bmapA (DState.d_blocks d) lbl in
    let blocks := GzCallAU.gz_blocksA lb lbl fk in
    let inb := GzWrite_m.in_src g ext in
    let X := GzDeflCvSAU.gzd_cv_winA map (p+136) ds (ab3_addr k+q) (gz_avail_out g) in
    let g' := GzDeflBridgeP.gz_dupd g (zr_strm zr) ds' (zr_output zr) (zr_consumed zr) in
    Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L R st blocks m' ->
    GzCallInstSAU.gzc_apresA AI blocks sp (fun x => X x \/ GzCallAU.gz_xsysA
      GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      (wa GzCallInstSAU.gzc_RATPA) x) m m' ->
    GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m d lbl p g ->
    gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
    gz_out g = Some (b,os) -> map b = Some k -> gz_next_out g = GpBuf q ->
    zlength inb = gz_avail_in g -> zlength inb < 2^31 -> GzWrite_m.byte_list inb -> 0 <= flush <= 5 ->
    deflate_gm gz_header_zero ds (mkZCall inb (gz_avail_out g) z) flush = (ds',zr) ->
    GzRepsCAU.gz_defrepCA m' map (p+136) (zr_strm zr) ds' ->
    rw_cells psegsAUS m (p+136) [C8 (wa inp)] ->
    GzDeflCallSAU.gzd_cursorsA m' (p+136) (inp+zr_consumed zr) (zlength inb-zr_consumed zr)
      (ab3_addr k+q+zlength (zr_output zr)) (gz_avail_out g-zlength (zr_output zr)) ->
    rw_cells psegsAUS m' (ab3_addr k+q) [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
      CB (Z.to_nat (gz_avail_out g-zlength (zr_output zr))) tail] ->
    0 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= gz_avail_out g ->
    GzWrite_m.byte_list (zr_output zr) -> GzipCompressErrorStateAU.state m d lbl g m' d lbl g' p.
  Proof.
    intros map blocks inb X g' heap heap' frame (mode & rep & have & (well & input_field) & own)
      size direct stream out lookup next len in_bound values flags call defrep field cursors written consumed fits valid.
    destruct (GzipDeflateInvariant.keep g ext flush z ds ds' zr well size direct stream len in_bound values flags call)
      as (relaxed & strict).
    pose proof well as (simple & extra).
    pose proof ((proj1 (proj2 extra)) z ds stream) as (checked & _).
    pose proof simple as (_ & _ & _ & _ & _ & _ & _ & _ & _ & init).
    destruct (init size) as (capacity & _ & _ & _ & compressed).
    destruct (compressed direct) as (b0 & os0 & z0 & ds0 & q0 & ob & length_out & _ & _ & _ & _ & _ & _ & nq & _ & _ & _ & available).
    rewrite out in ob. injection ob as <- <-. rewrite next in nq. injection nq as <-.
    assert (room : gz_avail_out g = GzWrite_m.zlen os-q) by (clear -available length_out capacity; lia).
    pose proof (GzipDeflateInvariant.blocks _ _ _ _ _ checked call) as ids.
    destruct (proj2 (proj1 (proj2 (proj2 relaxed)) (zr_strm zr) ds' (GzDeflBridgeP.gz_dupd_strm _ _ _ _ _)))
      as (_ & _ & _ & _ & _ & _ & allocated).
    rewrite len in consumed,cursors.
    destruct (representation _ _ L R st st lb lbl fk m m' sp map p g z ds (zr_strm zr) ds'
      (zr_output zr) (zr_consumed zr) b os k q inp tail heap heap' frame rep own mode size stream out lookup next room
      consumed fits valid ids allocated defrep field (input_field size) cursors written) as (kept & physical & owned & next_field).
    assert (mode' : gz_mode g' = GZ_WRITE) by (unfold g'; now rewrite GzDeflBridgeP.gz_dupd_mode).
    assert (have' : gz_have g' = 0) by (unfold g'; now rewrite GzDeflBridgeP.gz_dupd_have).
    split; [exact (conj mode' (conj physical (conj have' (conj (conj relaxed (fun _ => next_field)) owned))))|].
    split.
    - split; intros i s at_i.
      + exists s. unfold g'. rewrite GzDeflBridgeP.gz_dupd_in. exact (conj at_i eq_refl).
      + rewrite out in at_i. injection at_i as <- <-. eexists. split; [apply GzDeflBridgeP.gz_out_dupd_d; eassumption|reflexivity].
    - split.
      + intros (_ & _ & _ & (strict0 & _) & _).
        exact (conj mode' (conj physical (conj have' (conj (conj (strict strict0) (fun _ => next_field)) owned)))).
      + split; [unfold g'; rewrite GzCompModelL.comp_dupd_avail_in; clear -consumed; lia|]. split; [|exact kept].
        intros offset ptr _. exists (offset+zr_consumed zr).
        unfold g'. rewrite GzCompModelL.comp_dupd_next_in,ptr. reflexivity.
  Qed.
End Return.
