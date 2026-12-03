(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzWriteSA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfTailA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfBufferCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation segs := DASImg.psegsAS.

Local Ltac field source index :=
  let row := fresh "row" in pose proof source as row; unfold GzStateP.gz_cells in row;
  lazymatch type of row with rw_cells ?sg ?m ?p ?cs =>
    apply (proj1 (Startup_kit.rw_cells_app sg m p (firstn index cs) (skipn index cs))) in row;
    destruct row as [_ row]; cbn [firstn skipn cells_size csize GzStateP.c4 GzStateP.c8] in row;
    lazymatch type of row with rw_cells _ _ ?field_addr (?one :: ?more) =>
      destruct (proj1 (Startup_kit.rw_cells_app sg m field_addr [one] more) row) as [row_field _];
      exact row_field
    end
  end.

Local Lemma buffer_fields m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  rw_cells segs m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells segs m (p+40) [C4 (wz (gz_size g))] /\ rw_cells segs m (p+48) [C8 (wz ia)].
Proof. intros row. split; [field row 7%nat | field row 9%nat]. Qed.

Theorem inputs {rc : runConstT} gd gi m d lbl p g :
  GzWriteSA.gz_whandleA gd gi m d lbl p g -> gz_size g <> 0 ->
  exists b data k q prefix last,
    let base := LibBlkMapA.ab3_addr k in
    let off := q + gz_avail_in g in
    let dst := base + off in
    gz_in g = Some (b,data) /\ LibBlkMapA.bmapA (DState.d_blocks d) lbl b = Some k /\
    (if gz_avail_in g =? 0 then base else GzStateP.gz_ptr_val base (gz_next_in g)) = base+q /\
    (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g) = gz_set_next_in (GpBuf q) g /\
    gz_in_live g = (q,off) /\ 0 <= q /\ 0 <= gz_avail_in g < 2^32 /\
    off <= gz_size g /\ 8 <= gz_size g < 2^31 /\ Z.of_nat (length data) = 2*gz_size g /\
    2*gz_size g <= LibBlkMapA.ab3_size k /\
    (p+248 <= dst \/ dst+gz_size g <= p) /\
    rw_cells segs m (p+40) [C4 (wz (gz_size g))] /\
    rw_cells segs m (p+48) [C8 (wz base)] /\
    rw_cells segs m (p+136) [C8 (wz (GzStateP.gz_ptr_val base (gz_next_in g)))] /\
    rw_cells segs m (p+144) [C4 (wz (gz_avail_in g))] /\
    rw_cells segs m dst [CB (Z.to_nat (gz_size g-1)) prefix] /\
    length prefix = Z.to_nat (gz_size g-1) /\
    rw_cells segs m (dst+gz_size g-1) [C1 last] /\
    GzStateA.blk_shA m base (2*gz_size g) /\ GzHandleSA.gz_blkA m p.
Proof.
  intros (_ & rep & _ & (strict & h136) & _) allocated.
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & cells & _ & _ & _ & _ & ranges & rest & _ & _ & apart & shadow).
  destruct (h136 allocated) as (b & data & k & inbuf & mapped & next). clear h136.
  destruct strict as ((mode & want_lo & want_hi & _ & _ & _ & _ & _ & _ & live) & _).
  destruct (live allocated) as (size & (b' & data' & ein & datalen & byte_range) & layout & _). clear live.
  rewrite inbuf in ein. injection ein as <- <-. unfold GzWrite_m.zlen in datalen.
  destruct rest as (_ & _ & _ & _ & inout & _).
  assert (on : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact allocated).
  destruct (inout on) as [input _]. unfold GzStateA.buf_okA in input. rewrite inbuf in input.
  destruct input as ((k' & map' & ka & sizek) & valid & bound & (old_prefix & free & bytes) & sb).
  rewrite mapped in map'. injection map' as <-.
  change (ab3_addr k = ia) in ka. subst ia.
  pose proof (apart b k (GzStateP.in_owned_in g b data inbuf) mapped) as disjoint.
  destruct (buffer_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cells) as [at_size at_base].
  destruct (GzVprintfTailA.gzv_cells_getA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cells) as [_ at_avail].
  assert (avrange : 0 <= gz_avail_in g < 2^32) by (unfold gz_ranges in ranges; tauto).
  assert (position : exists q,
    (if gz_avail_in g =? 0 then ab3_addr k else GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in g)) = ab3_addr k+q /\
    (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g) = gz_set_next_in (GpBuf q) g /\
    gz_in_live g = (q,q+gz_avail_in g) /\ 0 <= q /\ q+gz_avail_in g <= gz_size g).
  { destruct (Z.eqb_spec (gz_avail_in g) 0) as [zero|nz].
    - exists 0. repeat split; try lia. unfold gz_in_live. rewrite zero. destruct (gz_next_in g); reflexivity.
    - destruct layout as [[e _]|(q & qq & q0 & _ & qr)]; [contradiction|].
      exists q. repeat split; try lia.
      + rewrite qq. reflexivity.
      + destruct g. cbn in qq |- *. subst. reflexivity.
      + unfold gz_in_live. rewrite qq, (proj2 (Z.eqb_neq _ _) nz). reflexivity. }
  destruct position as (q & addr & normalized & li & q0 & room).
  rewrite li in bytes. cbn [fst snd] in bytes.
  set (off := q+gz_avail_in g).
  set (cs := [CB (Z.to_nat q) old_prefix;
    CB (Z.to_nat (off-q)) (GzStateP.zbytes (gz_slice data q off)); CB (length data - Z.to_nat off) free]) in bytes.
  assert (cs_len : cells_size cs = length data) by (unfold cs, off; cbn [cells_size csize]; lia).
  pose proof (GzipPrintfBufferCallA.pr_rw_range m (ab3_addr k) cs (Z.to_nat off) (Z.to_nat (gz_size g-1))
    bytes ltac:(rewrite cs_len; unfold off; lia)) as prefix.
  pose proof (GzipPrintfBufferCallA.pr_rw_byte m (ab3_addr k) cs (Z.to_nat (off+gz_size g-1)) bytes
    ltac:(rewrite cs_len; unfold off; lia)) as ending.
  rewrite !Z2Nat.id in prefix, ending by (unfold off; lia).
  set (last := nth (Z.to_nat (off+gz_size g-1)) (cells_bytes cs) (Z_to_bv 8 0)) in ending.
  assert (last_cell : rw_cells segs m (ab3_addr k + off + gz_size g-1) [C1 last]).
  { replace (ab3_addr k + off + gz_size g-1) with (ab3_addr k + (off+gz_size g-1)) by lia.
    eapply GzipPrintfBufferCallA.pr_rebytes; [exact ending | split; exact I | reflexivity]. }
  exists b, data, k, q, (firstn (Z.to_nat (gz_size g-1)) (skipn (Z.to_nat off) (cells_bytes cs))), last.
  cbv zeta. fold off. split; [exact inbuf|]. split; [exact mapped|]. split; [exact addr|]. split; [exact normalized|].
  split; [exact li|]. split; [exact q0|]. split; [exact avrange|]. split; [exact room|]. split; [lia|].
  split; [lia|]. split; [lia|]. split; [unfold off; lia|]. split; [exact at_size|]. split; [exact at_base|].
  split; [exact next|]. split; [exact at_avail|]. split; [exact prefix|].
  split; [exact (proj1 (proj1 (proj1 prefix)))|]. split; [exact last_cell|]. split.
  - replace (2*gz_size g) with (Z.of_nat (length data)) by lia. exact sb.
  - exact shadow.
Qed.
