(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReportEntryA QueryAccessA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A20_rihcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
Import ListNotations. Local Open Scope Z_scope.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.

Section Fields.
Context {rc:runConstT}.
Definition buffer R m (o:option (list Z)) p cap :=
  match o with
  | None => p=0
  | Some bs => 0<p /\ p+cap<=ATOP /\ cap=zlength bs /\ cap<2^16 /\ Forall (fun b=>0<=b<256) bs /\
      bytes_at psegsAUS m p (Stdio.to_bytes bs) /\ Read.slice_okIA R m p cap
  end.

Local Lemma buffer_at F R s m la lbl ha key o p cap :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R s (Heap.LBa F la lbl) m ->
  Table.obuf_ptrA ha key o p -> Table.obuf_cellsA m la ha key o ->
  (forall bs, o=Some bs -> Z.of_nat (List.length bs)=cap) -> buffer R m o p cap.
Proof.
  intros heap pointer cells length. destruct o as [bs|];[|exact pointer].
  destruct cells as (p' & equal & (blk & owned & start & finish) & bytes & positive & high & small & typed).
  change (ha key=Some p) in pointer. rewrite pointer in equal. injection equal as <-.
  specialize (length bs eq_refl). unfold buffer. change (zlength bs=cap) in length.
  assert (member:In blk (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;apply Heap.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact owned).
  pose proof (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (_ & _ & limit).
  pose proof (QueryAccessA.slice F R s m la lbl heap blk (Heap.In_LBa_l _ _ _ _ member)) as slice.
  split;[exact positive|]. split;[unfold zlength in *;lia|]. split;[symmetry;exact length|].
  split;[unfold zlength in *;lia|]. split;[exact typed|]. split.
  - apply rw_cells_bytes_at in bytes. cbn [cells_bytes cbytes Table.zbytesA] in bytes. now rewrite app_nil_r in bytes.
  - intros q n lo hi nz. apply slice;unfold zlength in *;lia.
Qed.

Definition scalar_limits g :=
  -2^31<=gzh_done g<2^31 /\ -2^31<=gzh_text g<2^31 /\ 0<=gzh_time g<2^64 /\
  -2^31<=gzh_xflags g<2^31 /\ -2^31<=gzh_os g<2^31 /\ 0<=gzh_extra_len g<2^32 /\ -2^31<=gzh_hcrc g<2^31.

Definition scalar_fields R m p g :=
  0<p /\ p mod 8=0 /\ p+80<=ATOP /\ rng R p 80 /\ scalar_limits g /\
  rw_cells psegsAUS m (p+72) [C4 (wz (gzh_done g))] /\ rw_cells psegsAUS m p [C4 (wz (gzh_text g))] /\
  rw_cells psegsAUS m (p+8) [C8 (wz (gzh_time g))] /\ rw_cells psegsAUS m (p+16) [C4 (wz (gzh_xflags g))] /\
  rw_cells psegsAUS m (p+20) [C4 (wz (gzh_os g))] /\ rw_cells psegsAUS m (p+32) [C4 (wz (gzh_extra_len g))] /\
  rw_cells psegsAUS m (p+68) [C4 (wz (gzh_hcrc g))] /\
  forall k, 0<=k<80 -> rng R (shadow_of (p+k)) 1 /\ rw_cells psegsAUS m (shadow_of (p+k)) [C1 (Z_to_bv 8 0)].

Definition present R m t :=
  let id:=zt_ihdr t in let g:=DslZlib.hd_lookup (zt_heads t) id in let b:=DslZlib.ib_lookup (zt_ibufs t) id in
  exists h e n c pad, rw_cells psegsAUS m AddrAUS.d_ihdr
    [C8 (wz h);C8 (wz e);C8 (wz n);C8 (wz c);C4 (wz (gzh_extra_max g));C4 (wz (gzh_name_max g));C4 (wz (gzh_comm_max g));CB 4 pad] /\
    scalar_fields R m h g /\ buffer R m (DslZlib.ib_extra b) e (gzh_extra_max g) /\
    buffer R m (DslZlib.ib_name b) n (gzh_name_max g) /\ buffer R m (DslZlib.ib_comm b) c (gzh_comm_max g).

Theorem restored F R d s m c : MemInvAc LR HP AI F R d s m c -> zt_ihdr (d_t d)<>0 -> present R m (d_t d).
Proof.
  intros (la & lbl & err & _ & _ & _ & _ & _ & heap &
    (ha & _ & [table _] & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & view & _) & _) & _) nonzero.
  destruct table as ((h & e & n & cm & emax & nmax & cmax & pad & globals & _ & selected) & _ & heads & _ & _ & _ & sync & views & _).
  apply Z.eqb_neq in nonzero as branch. rewrite branch in selected. cbv zeta in selected.
  unfold present. set (id:=zt_ihdr (d_t d)) in *.
  set (g:=DslZlib.hd_lookup (zt_heads (d_t d)) id) in *. set (b:=DslZlib.ib_lookup (zt_ibufs (d_t d)) id) in *.
  destruct selected as (hin & addr & ep & np & cp & -> & -> & -> & el & nl & cl).
  pose proof (A20_rihcA.hd_lookup_InA _ _ hin) as hg. fold g in hg.
  pose proof (A20_rihcA.ib_lookup_InA _ _ (view nonzero)) as ib. fold id b in ib.
  pose proof (proj1 (Forall_forall _ _) heads _ hg) as (_ & (h' & ptr & (blk & owned & start & finish) & cells) & he & hn & hc).
  rewrite addr in ptr. injection ptr as <-.
  destruct (proj1 (Forall_forall _ _) views _ ib) as (ve & vn & vc). fold g in ve,vn,vc.
  destruct (sync id b ib) as (se & sn & sc). fold g in se,sn,sc.
  assert (same: Table.hviewA (d_t d) id=b).
  { unfold Table.hviewA. fold g b. unfold DslZlib.ib_sync. destruct b as [be bn bc]. cbn [DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm] in *.
    f_equal;[destruct (gzh_extra g);[symmetry;apply se|]|destruct (gzh_name g);[symmetry;apply sn|]|destruct (gzh_comment g);[symmetry;apply sc|]];reflexivity. }
  rewrite same in ep,np,cp,el,nl,cl.
  assert (member:In blk (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;apply Heap.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact owned).
  pose proof (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (_ & _ & limit).
  pose proof (QueryAccessA.slice F R (psa_m s) m la lbl heap blk (Heap.In_LBa_l _ _ _ _ member)) as slice.
  change (16+80<=ab3_size blk) in finish.
  destruct (slice h 80 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & area & _).
  destruct cells as (positive & aligned & _ & ex & nm & co & _ & _ & _ & text & time & flags & os & _ & xlen & _ & _ & _ & _ & _ & hcrc & done
    & limit_time & limit_len & _ & _ & _ & limit_text & limit_flags & limit_os & limit_crc & limit_done).
  exists h,e,n,cm,pad. split;[exact globals|]. split.
  - split;[exact positive|]. split;[exact aligned|]. split;[lia|]. split;[exact area|].
    split;[unfold scalar_limits;tauto|]. split;[exact done|]. split;[rewrite <- (Z.add_0_r h) at 1;exact text|].
    split;[exact time|]. split;[exact flags|]. split;[exact os|]. split;[exact xlen|]. split;[exact hcrc|].
    intros k range. set (q:=h+8*(k/8)).
    assert (eq:shadow_of (h+k)=shadow_of q) by
      (unfold shadow_of,q;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
    rewrite eq. pose proof (@ATOP_hi rc). unfold ATOP_MAX in *.
    apply InflatePushReportEntryA.shadow_read;unfold q;[Z.div_mod_to_equations;lia|Z.div_mod_to_equations;lia|Z.div_mod_to_equations;lia|].
    intros a w lo hi len. apply slice;Z.div_mod_to_equations;lia.
  - split;[|split].
    + eapply buffer_at;[exact heap|exact ep| |exact el]. destruct (gzh_extra g) as [xs|];[rewrite (se xs eq_refl) in *;exact he|exact ve].
    + eapply buffer_at;[exact heap|exact np| |exact nl]. destruct (gzh_name g) as [xs|];[rewrite (sn xs eq_refl) in *;exact hn|exact vn].
    + eapply buffer_at;[exact heap|exact cp| |exact cl]. destruct (gzh_comment g) as [xs|];[rewrite (sc xs eq_refl) in *;exact hc|exact vc].
Qed.
End Fields.
