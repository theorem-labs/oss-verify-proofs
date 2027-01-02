(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                    , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D E7.4,           ): the call-level half of deflate_stmtU's POST. From the run's stream (ZR6u's
   zsl_scalars / zsl_outA6u at the call's pointers) and the model's call-level facts (RefDeflatePost.zpost_ok, what
   DeflInvCore.deflate_safeG gives once the state carries DI), the statement's cursors, output buffer, consumed /
   output bounds and output bytes, in zret_of_cs's terms; and the return code's range for zd_ret. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u DeflBlkApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdDeflRepZcU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate RefDeflatePost DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD ZtSizeKeepD.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the cursors, the output buffer and the bounds of deflate_stmtU's POST, for the call [mkZCall inb cap z] whose run
    left the stream [st] with code [rc] *)
Lemma post_io : forall (m m' : mem) pv inp (inb : list Z) outp cap (junk : list byte) S resv z st rc,
  ZdStmt2DU.zs_cursors m pv inp (zlength inb) outp cap -> wmono psegs m m' ->
  rw_cells psegs m outp [CB (Z.to_nat cap) junk] -> 0 <= cap ->
  (outp + cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
  zsl_scalars Segs6u.s6u_segs m' pv (ZdDeflRepZcU.zp_of inp outp resv) S st ->
  DeflBlkApi6u.zsl_outA6u m' (ZdDeflRepZcU.zp_of inp outp resv) st ->
  RefDeflatePost.zpost_ok (mkZCall inb cap z) st rc ->
  ZdStmt2DU.zs_cursors m' pv (inp + zr_consumed (zret_of_cs st rc)) (zlength inb - zr_consumed (zret_of_cs st rc))
                       (outp + zlength (zr_output (zret_of_cs st rc))) (cap - zlength (zr_output (zret_of_cs st rc)))
  /\ (exists junk', rw_cells psegs m' outp
                      [CB (length (zr_output (zret_of_cs st rc))) (Stdio.to_bytes (zr_output (zret_of_cs st rc)));
                       CB (Z.to_nat (cap - zlength (zr_output (zret_of_cs st rc)))) junk'])
  /\ 0 <= zr_consumed (zret_of_cs st rc) <= zlength inb /\ zlength (zr_output (zret_of_cs st rc)) <= cap
  /\ Forall (fun b => 0 <= b < 256) (zr_output (zret_of_cs st rc))
  /\ -2^31 <= zr_rc (zret_of_cs st rc) < 2^31.
Proof.
  intros m m' pv inp inb outp cap junk S resv z st rc CUR WM OUT C0 OI ZS OA ZP.
  destruct ZP as ((NI0 & AI0 & EIN) & (AO0 & EOUT) & _ & _ & BY & RC).
  cbn [zc_input zc_avail_out] in EIN, EOUT.
  pose proof (RefDeflatePost.zlength_cs_output st) as LO.
  assert (NO : Z.of_nat (length (cs_out_rev st)) <= cap) by (unfold zlength in EOUT; lia).
  cbn [zret_of_cs zr_consumed zr_output zr_rc].
  pose proof (ZdDeflRepZcU.cursors_after m m' pv inp (zlength inb) outp cap S resv st CUR WM ZS) as C'.
  replace (cs_avail_in st) with (zlength inb - cs_next_in st) in C' by lia.
  replace (cs_avail_out st) with (cap - zlength (cs_output st)) in C' by (unfold zlength in *; lia).
  replace (Z.of_nat (length (cs_out_rev st))) with (zlength (cs_output st)) in C' by (unfold zlength in *; lia).
  split; [exact C'|].
  split; [exact (ZdDeflRepZcU.out_after m m' outp cap junk inp resv st OUT WM C0 OI OA NO)|].
  split; [lia|].
  split; [unfold zlength in *; lia|].
  split; [rewrite RefDeflatePost.cs_output_rev; apply Forall_rev; exact BY| exact RC].
Qed.

(** *** the twin's representation after the run (E7.4, the machine half): the z_stream's cells from ZR6u's stream
    fields, and srep_at of the run's result with the twin's gzhead id put back. What the state's model invariants say
    (dsk_ranges / dsizesU / dsk_bytes / dsk_inv of the result) are premises: they come from DI (the held RDI) *)

(** the z_stream after the run: (zsrep_hz AddrU.f_zcalloc AddrU.f_zcfree) of the run's stream from its fourteen fields; msg must be one of z_errmsg's *)
Lemma zsrep_after : forall (m m' : mem) pv S z inp outp resv st ma,
  (zsrep_hz AddrU.f_zcalloc AddrU.f_zcfree) m pv S z -> wmono psegs m m' ->
  zsl_scalars Segs6u.s6u_segs m' pv (ZdDeflRepZcU.zp_of inp outp resv) S st ->
  zmsgU (cs_msg st) = Some ma ->
  0 <= cs_total_in st < 2^64 -> 0 <= cs_total_out st < 2^64 -> 0 <= cs_adler st < 2^64 ->
  -2^31 <= cs_data_type st < 2^31 ->
  (zsrep_hz AddrU.f_zcalloc AddrU.f_zcfree) m' pv S (zstrm_of_cs st).
Proof.
  intros m m' pv S z inp outp resv st ma ZS WM ZL EMA TIR TOR ADR DTR.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & _ & CMS) & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof (MemRel.fields_nth Segs6u.s6u_segs m' pv zsl_layout _ 6 48 8%nat _ ZL eq_refl eq_refl) as FMS.
  pose proof (MemRel.fields_nth Segs6u.s6u_segs m' pv zsl_layout _ 10 80 8%nat _ ZL eq_refl eq_refl) as FOP.
  pose proof (MemRel.fields_nth Segs6u.s6u_segs m' pv zsl_layout _ 13 104 8%nat _ ZL eq_refl eq_refl) as FRS.
  cbv beta in FMS, FOP, FRS. unfold ZdDeflRepZcU.zp_of in FMS, FOP, FRS. cbn [zp_msg zp_opaque zp_reserved] in FMS, FOP, FRS.
  unfold ZdDeflRepZcU.zmsg_addr in FMS. rewrite EMA in FMS.
  pose proof (zsl_next_in _ m' pv _ S st ZL) as F1. pose proof (zsl_avail_in _ m' pv _ S st ZL) as F2.
  pose proof (zsl_next_out _ m' pv _ S st ZL) as F3. pose proof (zsl_avail_out _ m' pv _ S st ZL) as F4.
  unfold ZdDeflRepZcU.zp_of in F1, F3. cbn [zp_in zp_out] in F1, F3.
  split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CST WM (zsl_state _ m' pv _ S st ZL))|].
  split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CZA WM (zsl_zalloc _ m' pv _ S st ZL))|].
  split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CZF WM (zsl_zfree _ m' pv _ S st ZL))|].
  split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ COP WM FOP)|].
  split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CTI WM (zsl_total_in _ m' pv _ S st ZL))|].
  split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CTO WM (zsl_total_out _ m' pv _ S st ZL))|].
  split; [exact (ZdDeflRepZcU.rw4_of_cell m m' _ _ _ CDT WM (zsl_data_type _ m' pv _ S st ZL))|].
  split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CAD WM (zsl_adler _ m' pv _ S st ZL))|].
  split; [exists ma; split; [exact EMA| exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CMS WM FMS)]|].
  split.
  { exists (Z_to_bv 64 (inp + cs_next_in st)), (Z_to_bv 64 (cs_avail_in st)),
           (Z_to_bv 64 (outp + Z.of_nat (length (cs_out_rev st)))), (Z_to_bv 64 (cs_avail_out st)), (Z_to_bv 64 resv).
    split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CNI WM F1)|].
    split; [exact (ZdDeflRepZcU.rw4_of_cell m m' _ _ _ CAI WM F2)|].
    split; [exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CNO WM F3)|].
    split; [exact (ZdDeflRepZcU.rw4_of_cell m m' _ _ _ CAO WM F4)| exact (ZdDeflRepZcU.rw8_of_cell m m' _ _ _ CRS WM FRS)]. }
  cbn [zstrm_of_cs ZIface.zs_total_in ZIface.zs_total_out ZIface.zs_adler ZIface.zs_data_type].
  repeat split; lia.
Qed.

Lemma set_gzhead_twice : forall X g0 gh, ds_gzhead X = gh -> set_gzhead (set_gzhead X g0) gh = X.
Proof. intros [] g0 gh E. cbn in E. subst gh. reflexivity. Qed.

(** srep_at of a state [X] the memory now represents in the same struct, arrays and blocks (the run's result: same
    block ids and array lengths, the gzhead pointer kept), given the result's model facts *)
Lemma srep_at_after : forall (m m' : mem) L HA pv z ds S p gh z' X,
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegs m m' -> (zsrep_hz AddrU.f_zcalloc AddrU.f_zcfree) m' pv S z' -> ds_gzhead X = gh ->
  DS6u.ds6u_scalars m' S p X -> DS6u.ds6u_arrays m' S X -> tree_lens X ->
  DS6u.ds6u_windowA m' p X -> DS6u.ds6u_prevA m' p X -> DS6u.ds6u_headA m' p X -> DS6u.ds6u_pendA m' p X ->
  ds_self_blk X = ds_self_blk ds -> ds_window_blk X = ds_window_blk ds -> ds_prev_blk X = ds_prev_blk ds ->
  ds_head_blk X = ds_head_blk ds -> ds_pending_buf_blk X = ds_pending_buf_blk ds ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepU.dsk_ranges X -> ZdRepU.dsizesU X -> ZdRepU.dsk_bytes X -> ZdRepU.dsk_inv X S p ->
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m' L HA pv z' (set_gzhead X (ds_gzhead ds)) S p gh.
Proof.
  intros m m' L HA pv z ds S p gh z' X SA WM ZS' GX SC AR TL WA PA HDA PBA
         ESB EWB EPB EHB EBB LW LP LH LB RG SZ BY IV.
  destruct SA as (_ & PS & S0 & S8 & SH & GZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BL & WR & AP & _).
  unfold ZdRepU.srep_at_hz.
  rewrite (set_gzhead_twice X (ds_gzhead ds) gh GX).
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [exact GZ|]. split; [exact SC|]. split; [exact AR|]. split; [exact TL|]. split; [exact RG|].
  split; [exact SZ|]. split; [exact BY|]. split; [exact WA|]. split; [exact PA|]. split; [exact HDA|].
  split; [exact PBA|].
  split.
  { destruct BL as (B1 & B2 & B3 & B4 & B5 & B6). unfold ZdRepU.dsk_blocks_hz, ZdRepU.dsk_bout. cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk
      ds_pending_buf_blk ds_window ds_prev ds_head ds_pending_buf set_gzhead].
    rewrite ESB, EWB, EPB, EHB, EBB, LW, LP, LH, LB.
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|].
    intros b blk Hin HL. apply (B6 b blk); [| exact HL].
    unfold LibInvD.def_blks in Hin |- *. cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead] in Hin.
    rewrite ESB, EWB, EPB, EHB, EBB in Hin. exact Hin. }
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6). unfold ZdRepU.dsk_wr. cbn [ds_window ds_prev ds_head ds_pending_buf set_gzhead].
    rewrite LW, LP, LH, LB.
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split.
  { unfold ZdRepU.dsk_apart in AP |- *. cbn [ds_window ds_prev ds_head ds_pending_buf set_gzhead].
    rewrite LW, LP, LH, LB. exact AP. }
  exact IV.
Qed.

(** the model half of [dsk_inv] (its eleven model conjuncts, in its order): what the result's model invariant (DI)
    must give; the pointer half is the twin's, with the array lengths kept *)
Definition dinv_m (ds : deflate_state) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9
  /\ 0 <= ds_bi_valid ds <= 16 /\ 0 <= ds_bi_buf ds < 2^16
  /\ 0 <= ds_pending_out ds /\ ds_pending_out ds + ds_pending ds <= ds_pending_buf_size ds
  /\ 0 <= ds_strstart ds /\ 0 <= ds_lookahead ds < 2^31
  /\ ds_strstart ds <= ds_window_size ds
  /\ 0 <= ds_high_water ds <= ds_window_size ds
  /\ 0 <= ds_insert ds <= ds_strstart ds.

Lemma dsk_inv_after : forall ds X S p, ZdRepU.dsk_inv ds S p -> dinv_m X ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepU.dsk_inv X S p.
Proof.
  intros ds X S p IV0 (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11) LW LP LH LB.
  unfold ZdRepU.dsk_inv in *. rewrite LW, LP, LH, LB.
  destruct IV0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P2 & H2 & SR & S47 & WR & W47 & PR & P47 & HR & H47 & BR & B47 & _ & _).
  exact (conj M1 (conj M2 (conj M3 (conj M4 (conj M5 (conj M6 (conj M7 (conj M8 (conj M9 (conj P2 (conj H2 (conj SR
          (conj S47 (conj WR (conj W47 (conj PR (conj P47 (conj HR (conj H47 (conj BR (conj B47 (conj M10 M11)))))))))))))))))))))).
Qed.

(** the twin's sizes after a call that keeps the seven size fields, w_size / hash_size / lit_bufsize, and sets the
    four array lengths from them (deflate: ZtSizeKeepD, and the run's lzk) *)
Lemma dsizes_after : forall ds X, ZdRepU.dsizesU ds ->
  ds_w_bits X = ds_w_bits ds -> ds_w_mask X = ds_w_mask ds -> ds_hash_bits X = ds_hash_bits ds ->
  ds_hash_mask X = ds_hash_mask ds -> ds_hash_shift X = ds_hash_shift ds -> ds_window_size X = ds_window_size ds ->
  ds_pending_buf_size X = ds_pending_buf_size ds ->
  ds_w_size X = ds_w_size ds -> ds_hash_size X = ds_hash_size ds -> ds_lit_bufsize X = ds_lit_bufsize ds ->
  arr_len (ds_window X) = 2 * ds_w_size ds -> arr_len (ds_prev X) = ds_w_size ds ->
  arr_len (ds_head X) = ds_hash_size ds -> arr_len (ds_pending_buf X) = ds_lit_bufsize ds * 4 ->
  ZdRepU.dsizesU X.
Proof.
  intros ds X SZ E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 L1 L2 L3 L4. unfold ZdRepU.dsizesU in *.
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, L1, L2, L3, L4.
  destruct SZ as (B1 & B2 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & _ & _ & _ & _ & S8).
  repeat split; lia.
Qed.

(** the same for D6U's run of deflate on the twin (ZdDeflRepZcU.deflate_evt's ZR6u and lzk): the block ids and the gzhead
    pointer are kept by the model (DeflInvBk.dkeep_deflate_core, ZtKeepD.gzk_deflate_core), the array lengths by lzk
    and the twin's dsizesU; r3: the result's dsizesU from ZtSizeKeepD; r4: of dsk_inv, only its model half dinv_m.
    Left as premises: the result's msg is one of z_errmsg's, its stream scalars' ranges
    (RefDeflatePost.zpost_ok has them), and its four model facts *)
Lemma srep_at_run : forall (m m' : mem) L HA pv z ds S p gh (inb : list Z) cap flush inp outp resv ma,
  let X := fst (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) in
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegs m m' ->
  DeflBlkApi6u.ZR6u m' S p (ZdDeflRepZcU.zp_of inp outp resv) X ->
  DeflBlkApi6_free.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) X ->
  zmsgU (cs_msg (ds_strm X)) = Some ma ->
  0 <= cs_total_in (ds_strm X) < 2^64 -> 0 <= cs_total_out (ds_strm X) < 2^64 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  -2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ZdRepU.dsk_ranges X -> ZdRepU.dsk_bytes X -> dinv_m X ->
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m' L HA pv (zstrm_of_cs (ds_strm X)) (set_gzhead X (ds_gzhead ds)) S p gh.
Proof.
  intros m m' L HA pv z ds S p gh inb cap flush inp outp resv ma X SA WM ZR LZ EMA TIR TOR ADR DTR RG BY IM.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
  destruct ZR as (SC & AR & TL & WA & PA & HDA & PBA & ZL & _ & _). rewrite PS in ZL.
  pose proof (DeflInvBk.dkeep_deflate_core (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)) flush) as DK.
  fold X in DK. destruct DK as (ESB & EWB & EPB & EHB & EBB & _).
  cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead] in ESB, EWB, EPB, EHB, EBB.
  assert (GX : ds_gzhead X = gh).
  { pose proof (ZtKeepD.gzk_deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. reflexivity. }
  destruct LZ as (LW0 & LH0 & LL0 & LW & LP & LH & LB & _).
  cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in LW0, LH0, LL0, LW, LP, LH, LB.
  pose proof SZ0 as SZ1.
  destruct SZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH & AB & _).
  destruct (ZtSizeKeepD.szk_deflate_core_fields (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  assert (SZ : ZdRepU.dsizesU X) by exact (dsizes_after ds X SZ1 E1 E2 E3 E4 E5 E6 E7 LW0 LH0 LL0 LW LP LH LB).
  (* r4: dsk_inv of the result = the twin's pointer half + the result's model half *)
  assert (IV : ZdRepU.dsk_inv X S p).
  { pose proof SA as SA2. destruct SA2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV0).
    apply (dsk_inv_after ds X S p IV0 IM); clear - LW LP LH LB AW AP AH AB; lia. }
  apply (srep_at_after m m' L HA pv z ds S p gh _ X SA WM
           (zsrep_after m m' pv S z inp outp resv (ds_strm X) ma ZS WM ZL EMA TIR TOR ADR DTR) GX
           SC AR TL WA PA HDA PBA ESB EWB EPB EHB EBB); try lia.
  all: assumption.
Qed.
