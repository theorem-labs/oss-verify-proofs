(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*              (ASan deflate, the whole-call bridge kit,           ): the ASan twin of the parts of                  a
   whole-call proof uses: pc-inflate's ZdRepA srep_defA (its exact part at the witnesses, srep_defA_at_hz) and the
   z_stream's cells give the E1 view of the state an E1 callee runs on (E1/FillWinMem.zst over D6A's s6a_segs): the
   z_stream's fields as ZSLayout's zsl_scalars for the stream the model builds from the call (cstrm_of_call), with the
   call's cursors, the stream's reserved word and its message word; the input as zsl_input. What differs from U: the
   hooks and the message word are the representation's (ZRepA.zsrepA's za / zf and zmsg_defA's address), not image
   constants, so they are parameters of the pointers [zp_ofA]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (* struct offsets: AddrAU has none *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymAux FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the z_stream pointers an E1 callee reads: the call's buffers, the hooks and the message word the representation
    holds, a NULL opaque, the reserved word *)
Definition zp_ofA (inp outp resv za zf ma : Z) : zs_ptrs := ZSP inp outp za zf 0 resv (fun _ => ma).

(** the stream's four cursors (U's ZdStmt2DU.zs_cursors at the ASan offsets) *)
Definition zs_cursorsA (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegs m (pv + AddrAUo.o_z_stream__next_in) [C8 (Z_to_bv 64 ni)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__next_out) [C8 (Z_to_bv 64 no)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_out) [C4 (Z_to_bv 64 ao)].

(** an 8- / 4-byte rw cell as MemRel's cell of the value it was stored from *)
Lemma rw8_cellA : forall (m : mem) a v, rw_cells psegs m a [C8 (Z_to_bv 64 v)] -> MemRel.cell Segs6a.s6a_segs m a 8 v.
Proof.
  intros m a v H. apply CellBridge.rw_cells_C8_cell in H. unfold Segs6a.s6a_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma rw4_cellA : forall (m : mem) a v, rw_cells psegs m a [C4 (Z_to_bv 64 v)] -> MemRel.cell Segs6a.s6a_segs m a 4 v.
Proof.
  intros m a v H. apply CellBridge.rw_cells_C4_cell in H. unfold Segs6a.s6a_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod_divide; [reflexivity| exists (2 ^ 32); reflexivity].
Qed.

Lemma rw8_cell_wA : forall (m : mem) a (x : word), rw_cells psegs m a [C8 x] ->
  MemRel.cell Segs6a.s6a_segs m a 8 (bv_unsigned x).
Proof. intros m a x H. apply CellBridge.rw_cells_C8_cell in H. exact H. Qed.

(** the z_stream's fourteen fields, for the model's stream of the call [mkZCall inb cap z] *)
Lemma zsl_of_zsrepA : forall mok za zf (m : mem) pv S z (inb : list Z) inp outp cap,
  ZRepA.zsrepA mok za zf m pv S z -> zs_cursorsA m pv inp (zlength inb) outp cap ->
  exists resv ma, mok (zs_msg z) ma
    /\ MemRel.fields Segs6a.s6a_segs m pv zsl_layout
         (zsl_vals (zp_ofA inp outp resv za zf ma) S (cstrm_of_call (mkZCall inb cap z))).
Proof.
  intros mok za zf m pv S z inb inp outp cap ZS (CNI & CAI & CNO & CAO).
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma & EMA & CMS) & (ni & ai & no & ao & rs & _ & _ & _ & _ & CRS)
                  & TIR & TOR & ADR & DTR & PV0 & PV8 & PVH).
  exists (bv_unsigned rs), ma. split; [exact EMA|].
  unfold zsl_vals, zsl_layout, zp_ofA. cbn [MemRel.fields cstrm_of_call zc_input zc_avail_out zc_strm
    cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler
    zp_in zp_out zp_msg zp_zalloc zp_zfree zp_opaque zp_reserved length Z.of_nat].
  rewrite !Z.add_0_r. rewrite ?Z.add_0_r in CNI.
  repeat split.
  - exact (rw8_cellA m _ _ CNI).
  - exact (rw4_cellA m _ _ CAI).
  - exact (rw8_cellA m _ _ CTI).
  - exact (rw8_cellA m _ _ CNO).
  - exact (rw4_cellA m _ _ CAO).
  - exact (rw8_cellA m _ _ CTO).
  - exact (rw8_cellA m _ _ CMS).
  - exact (rw8_cellA m _ _ CST).
  - exact (rw8_cellA m _ _ CZA).
  - exact (rw8_cellA m _ _ CZF).
  - exact (rw8_cellA m _ _ COP).
  - exact (rw4_cellA m _ _ CDT).
  - exact (rw8_cellA m _ _ CAD).
  - exact (rw8_cell_wA m _ _ CRS).
Qed.

(** *** the input buffer: the call's bytes as one-byte cells (ZSLayout's zsl_input) *)
Lemma bytes_at_cellsA : forall (m : mem) a (l : list Z),
  bytes_at psegs m a (Stdio.to_bytes l) ->
  MemRel.cells Segs6a.s6a_segs m a 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0).
Proof.
  intros m a l H i Hi. apply CellBridge.cell_ov. unfold Segs6a.s6a_segs. unfold zlength in Hi.
  assert (Hk : (Z.to_nat i + 1 <= length (Stdio.to_bytes l))%nat) by (unfold Stdio.to_bytes; rewrite length_map; lia).
  pose proof (bytes_at_ov_read psegs m a (Stdio.to_bytes l) (Z.to_nat i) 1 H Hk) as R.
  replace (Z_to_bv 64 (a + 1 * i)) with (wa (a + Z.of_nat (Z.to_nat i))) by (unfold wa; f_equal; lia).
  rewrite R. f_equal. unfold Stdio.to_bytes. rewrite skipn_map, firstn_map.
  rewrite (CatExec.skipn_nth l (Z.to_nat i) 0) by lia. reflexivity.
Qed.

Lemma arr_get_of_listA : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 0 + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? zlength l) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma zsl_input_callA : forall (m : mem) (inb : list Z) cap z inp outp resv za zf ma,
  bytes_at psegs m inp (Stdio.to_bytes inb) ->
  zsl_input Segs6a.s6a_segs m (zp_ofA inp outp resv za zf ma) (cstrm_of_call (mkZCall inb cap z)).
Proof.
  intros m inb cap z inp outp resv za zf ma H. unfold zsl_input, zp_ofA. cbn [zp_in cstrm_of_call cs_input zc_input].
  rewrite arr_len_of_list. intros i Hi. rewrite arr_get_of_listA by exact Hi.
  exact (bytes_at_cellsA m inp inb H i Hi).
Qed.

(** *** the E1 view of the state an E1 callee runs on: the twin with the gzhead pointer its struct holds, and the call's
    stream. DS6a's cells ignore the stream, so they carry over from the representation as they are. *)
Lemma zst_of_srepA : forall za zf hdr (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh ->
  zs_cursorsA m pv inp (zlength inb) outp cap ->
  bytes_at psegs m inp (Stdio.to_bytes inb) ->
  exists resv ma, ZdRepA.zmsg_defA (zs_msg z) ma
    /\ FillWinMem.zst Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m S p
         (zp_ofA inp outp resv za zf ma) (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))).
Proof.
  intros za zf hdr m L HA pv z ds S p gh inb inp outp cap SA CUR BI.
  destruct SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & _).
  destruct (zsl_of_zsrepA _ za zf m pv S z inb inp outp cap ZS CUR) as (resv & ma & EMA & ZF).
  exists resv, ma. split; [exact EMA|]. unfold FillWinMem.zst.
  split; [exact SC|]. split; [exact WA|]. split; [exact PA|]. split; [exact HD|].
  split; [| apply zsl_input_callA; exact BI].
  unfold zsl_scalars. rewrite DeflateSetters.strm_set_strm, PS. exact ZF.
Qed.

(** *** the environment: memory facts *)
Lemma mapped_of_wr_atA : forall (m : mem) a n, Mem.wr_at psegs m a n -> (a + n <= AddrAU.img_lo \/ AddrAU.img_hi <= a) ->
  MemRel.mapped m a n.
Proof.
  intros m a n (Ha & Hn & H) Hout x Hx.
  pose proof (H (bv_unsigned x - a) ltac:(lia)) as W.
  replace (a + (bv_unsigned x - a)) with (bv_unsigned x) in W by lia.
  unfold Mem.wa in W. rewrite Z_to_bv_bv_unsigned in W. rewrite ref_wview_overlay in W by lia. exact W.
Qed.

Lemma mapped_of_stkA : forall (m : mem) lo hi a n, stk psegs m lo hi -> lo <= a -> a + n <= hi -> AddrAU.img_hi <= lo ->
  MemRel.mapped m a n.
Proof.
  intros m lo hi a n (H0 & H1 & H) Ha Hn Hlo x Hx.
  destruct (H (bv_unsigned x) ltac:(lia)) as [W _].
  unfold Mem.wa in W. rewrite Z_to_bv_bv_unsigned in W. rewrite ref_wview_overlay in W by lia. exact W.
Qed.

(** *** the regions: a grant's cells lie in its block, one of the stream's intervals *)
Definition blk_ivlsA (L : N -> option (Spec.AsanCtrl.aptr * Z * Z)) (ids : list N) : list (Z * Z) :=
  flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd (fst blk) + snd blk)] | None => [] end) ids.

Lemma grant_in_blkA : forall hdr L ids b ptr n, 0 <= hdr -> In b ids -> ZRepA.grant_atA hdr L b ptr n ->
  exists lo' hi', In (lo', hi') (blk_ivlsA L ids) /\ lo' <= ptr /\ ptr + n <= hi'
    /\ (forall a, ptr <= a < ptr + n -> exists b' blk, In b' ids /\ L b' = Some blk
                                            /\ snd (fst blk) <= a < snd (fst blk) + snd blk).
Proof.
  intros hdr L ids b ptr n Hh Hb (blk & Eb & Ep & En).
  exists (snd (fst blk)), (snd (fst blk) + snd blk). split; [| split; [lia| split; [exact En|]]].
  - unfold blk_ivlsA. apply in_flat_map. exists b. split; [exact Hb|]. rewrite Eb. left. reflexivity.
  - intros a Ha. exists b, blk. split; [exact Hb|]. split; [exact Eb|]. lia.
Qed.

(** *** after a run: an E1 cell back as the walk's rw cell (writability carried by wmono) *)
Lemma rw8_of_cellA : forall (m m' : mem) a v (x : word), rw_cells psegs m a [C8 x] -> wmono psegs m m' ->
  MemRel.cell Segs6a.s6a_segs m' a 8 v -> rw_cells psegs m' a [C8 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegs m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

Lemma rw4_of_cellA : forall (m m' : mem) a v (x : word), rw_cells psegs m a [C4 x] -> wmono psegs m m' ->
  MemRel.cell Segs6a.s6a_segs m' a 4 v -> rw_cells psegs m' a [C4 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegs m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | lia].
Qed.

(** the z_stream after a run: zsrepA of the run's stream from its fourteen fields at the run's pointers *)
Lemma zsrep_afterA : forall mok za zf (m m' : mem) pv S z inp outp resv ma st,
  ZRepA.zsrepA mok za zf m pv S z -> wmono psegs m m' ->
  zsl_scalars Segs6a.s6a_segs m' pv (zp_ofA inp outp resv za zf ma) S st ->
  mok (cs_msg st) ma ->
  0 <= cs_total_in st < 2^64 -> 0 <= cs_total_out st < 2^64 -> 0 <= cs_adler st < 2^64 ->
  -2^31 <= cs_data_type st < 2^31 ->
  ZRepA.zsrepA mok za zf m' pv S (zstrm_of_cs st).
Proof.
  intros mok za zf m m' pv S z inp outp resv ma st ZS WM ZL EMA TIR TOR ADR DTR.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & _ & CMS) & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m' pv zsl_layout _ 6 48 8%nat _ ZL eq_refl eq_refl) as FMS.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m' pv zsl_layout _ 10 80 8%nat _ ZL eq_refl eq_refl) as FOP.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m' pv zsl_layout _ 13 104 8%nat _ ZL eq_refl eq_refl) as FRS.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m' pv zsl_layout _ 8 64 8%nat _ ZL eq_refl eq_refl) as FZA.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m' pv zsl_layout _ 9 72 8%nat _ ZL eq_refl eq_refl) as FZF.
  cbv beta in FMS, FOP, FRS, FZA, FZF. unfold zp_ofA in FMS, FOP, FRS, FZA, FZF.
  cbn [zp_msg zp_opaque zp_reserved zp_zalloc zp_zfree] in FMS, FOP, FRS, FZA, FZF.
  pose proof (zsl_next_in _ m' pv _ S st ZL) as F1. pose proof (zsl_avail_in _ m' pv _ S st ZL) as F2.
  pose proof (zsl_next_out _ m' pv _ S st ZL) as F3. pose proof (zsl_avail_out _ m' pv _ S st ZL) as F4.
  unfold zp_ofA in F1, F3. cbn [zp_in zp_out] in F1, F3.
  split; [exact (rw8_of_cellA m m' _ _ _ CST WM (zsl_state _ m' pv _ S st ZL))|].
  split; [exact (rw8_of_cellA m m' _ _ _ CZA WM FZA)|].
  split; [exact (rw8_of_cellA m m' _ _ _ CZF WM FZF)|].
  split; [exact (rw8_of_cellA m m' _ _ _ COP WM FOP)|].
  split; [exact (rw8_of_cellA m m' _ _ _ CTI WM (zsl_total_in _ m' pv _ S st ZL))|].
  split; [exact (rw8_of_cellA m m' _ _ _ CTO WM (zsl_total_out _ m' pv _ S st ZL))|].
  split; [exact (rw4_of_cellA m m' _ _ _ CDT WM (zsl_data_type _ m' pv _ S st ZL))|].
  split; [exact (rw8_of_cellA m m' _ _ _ CAD WM (zsl_adler _ m' pv _ S st ZL))|].
  split; [exists ma; split; [exact EMA| exact (rw8_of_cellA m m' _ _ _ CMS WM FMS)]|].
  split.
  { exists (Z_to_bv 64 (inp + cs_next_in st)), (Z_to_bv 64 (cs_avail_in st)),
           (Z_to_bv 64 (outp + Z.of_nat (length (cs_out_rev st)))), (Z_to_bv 64 (cs_avail_out st)), (Z_to_bv 64 resv).
    split; [exact (rw8_of_cellA m m' _ _ _ CNI WM F1)|].
    split; [exact (rw4_of_cellA m m' _ _ _ CAI WM F2)|].
    split; [exact (rw8_of_cellA m m' _ _ _ CNO WM F3)|].
    split; [exact (rw4_of_cellA m m' _ _ _ CAO WM F4)| exact (rw8_of_cellA m m' _ _ _ CRS WM FRS)]. }
  cbn [zstrm_of_cs ZIface.zs_total_in ZIface.zs_total_out ZIface.zs_adler ZIface.zs_data_type].
  repeat split; lia.
Qed.

Lemma set_gzhead_twiceA : forall X g0 gh, ds_gzhead X = gh -> set_gzhead (set_gzhead X g0) gh = X.
Proof. intros [] g0 gh E. cbn in E. subst gh. reflexivity. Qed.

(** srep_defA_at of a state [X] the memory now represents in the same struct, arrays and blocks (a run's result: same
    block ids and array lengths, the gzhead pointer kept), given the result's model facts and shadow (ZdDeflPostU's
    srep_at_after, ASan: the shadow fact dsk_shA is the run's to give) *)
Lemma srep_defA_at_afterA : forall za zf hdr (m m' : mem) L HA pv z ds S p gh z' X,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> wmono psegs m m' ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> ds_gzhead X = gh ->
  DS6a.ds6a_scalars m' S p X -> DS6a.ds6a_arrays m' S X -> TreeModel.tree_lens X ->
  DS6a.ds6a_windowA m' p X -> DS6a.ds6a_prevA m' p X -> DS6a.ds6a_headA m' p X -> DS6a.ds6a_pendA m' p X ->
  ds_self_blk X = ds_self_blk ds -> ds_window_blk X = ds_window_blk ds -> ds_prev_blk X = ds_prev_blk ds ->
  ds_head_blk X = ds_head_blk ds -> ds_pending_buf_blk X = ds_pending_buf_blk ds ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepA.dsk_rangesA X -> ZdRepA.dsizesA X -> ZdRepA.dsk_bytesA X -> ZdRepA.dsk_invA X S p ->
  ZdRepA.dsk_shA m' X S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' (set_gzhead X (ds_gzhead ds)) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh z' X SA WM ZS' GX SC AR TL WA PA HDA PBA
         ESB EWB EPB EHB EBB LW LP LH LB RG SZ BY IV SH'.
  destruct SA as (_ & PS & S0 & S8 & S13 & GZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BL & WR & AP & _ & _).
  unfold ZdRepA.srep_defA_at_hz.
  rewrite (set_gzhead_twiceA X (ds_gzhead ds) gh GX).
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [exact GZ|]. split; [exact SC|]. split; [exact AR|]. split; [exact TL|]. split; [exact RG|].
  split; [exact SZ|]. split; [exact BY|]. split; [exact WA|]. split; [exact PA|]. split; [exact HDA|].
  split; [exact PBA|].
  split.
  { destruct BL as (B1 & B2 & B3 & B4 & B5 & B6). unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA.
    cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_window ds_prev ds_head ds_pending_buf
         set_gzhead].
    rewrite ESB, EWB, EPB, EHB, EBB, LW, LP, LH, LB.
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|].
    intros b blk Hin HL. apply (B6 b blk); [| exact HL].
    unfold LibRepA.def_blksA in Hin |- *.
    cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead] in Hin.
    rewrite ESB, EWB, EPB, EHB, EBB in Hin. exact Hin. }
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6). unfold ZdRepA.dsk_wrA.
    cbn [ds_window ds_prev ds_head ds_pending_buf set_gzhead].
    rewrite LW, LP, LH, LB.
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split.
  { unfold ZdRepA.dsk_apartA in AP |- *. cbn [ds_window ds_prev ds_head ds_pending_buf set_gzhead].
    rewrite LW, LP, LH, LB. exact AP. }
  split; [exact IV | exact SH'].
Qed.

(** the model half of [dsk_invA] (its eleven model conjuncts, ZdDeflPostU's dinv_m) *)
Definition dinv_mA (ds : deflate_state) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9
  /\ 0 <= ds_bi_valid ds <= 16 /\ 0 <= ds_bi_buf ds < 2^16
  /\ 0 <= ds_pending_out ds /\ ds_pending_out ds + ds_pending ds <= ds_pending_buf_size ds
  /\ 0 <= ds_strstart ds /\ 0 <= ds_lookahead ds < 2^31
  /\ ds_strstart ds <= ds_window_size ds
  /\ 0 <= ds_high_water ds <= ds_window_size ds
  /\ 0 <= ds_insert ds <= ds_strstart ds.

Lemma dsk_invA_after : forall ds X S p, ZdRepA.dsk_invA ds S p -> dinv_mA X ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepA.dsk_invA X S p.
Proof.
  intros ds X S p IV0 (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11) LW LP LH LB.
  unfold ZdRepA.dsk_invA in *. rewrite LW, LP, LH, LB.
  destruct IV0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12
                   & P13 & P14 & P15 & P16 & P17 & P18 & P19 & P20 & P21 & P22 & _ & _).
  exact (conj M1 (conj M2 (conj M3 (conj M4 (conj M5 (conj M6 (conj M7 (conj M8 (conj M9
          (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 (conj P9 (conj P10 (conj P11
          (conj P12 (conj P13 (conj P14 (conj P15 (conj P16 (conj P17 (conj P18 (conj P19 (conj P20 (conj P21
          (conj P22 (conj M10 M11)))))))))))))))))))))))))))))))).
Qed.

(** the twin's sizes after a call that keeps the size fields and sets the four array lengths from them *)
Lemma dsizesA_after : forall ds X, ZdRepA.dsizesA ds ->
  ds_w_bits X = ds_w_bits ds -> ds_w_mask X = ds_w_mask ds -> ds_hash_bits X = ds_hash_bits ds ->
  ds_hash_mask X = ds_hash_mask ds -> ds_hash_shift X = ds_hash_shift ds -> ds_window_size X = ds_window_size ds ->
  ds_pending_buf_size X = ds_pending_buf_size ds ->
  ds_w_size X = ds_w_size ds -> ds_hash_size X = ds_hash_size ds -> ds_lit_bufsize X = ds_lit_bufsize ds ->
  arr_len (ds_window X) = 2 * ds_w_size ds -> arr_len (ds_prev X) = ds_w_size ds ->
  arr_len (ds_head X) = ds_hash_size ds -> arr_len (ds_pending_buf X) = ds_lit_bufsize ds * 4 ->
  ZdRepA.dsizesA X.
Proof.
  intros ds X SZ E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 L1 L2 L3 L4. unfold ZdRepA.dsizesA in *.
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, L1, L2, L3, L4.
  destruct SZ as (B1 & B2 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & _ & _ & _ & _ & S8).
  repeat split; lia.
Qed.

(** two ranges apart, from a pointwise fact; the second may be empty (then its base is kept out of the first) *)
Lemma apart_belowA : forall a n b k, 0 < n -> 0 <= k ->
  (forall x, a <= x < a + n -> b - 1 <= x < b + k -> False) -> FillWinMem.apart (a, n) (b, k).
Proof.
  intros a n b k Hn Hk H. unfold FillWinMem.apart. cbn [fst snd].
  destruct (Z_le_gt_dec (a + n) b) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (b + k) a) as [E'|E']; [right; exact E'|].
  exfalso. apply (H (Z.max a (b - 1))); lia.
Qed.
