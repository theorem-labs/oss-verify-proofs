(* s2b            (zlib 1.4; the RDI text through the model's copy DeflPend.dcpy14;             's    of       ).
               's DU/Zd/ZdCopyClosedU.RDI_DC14_row, PROVED HERE word for word as [rdi_dcpy14]: the copy keeps
   ZdRdiDefU.dsk_rdi, from DeflPend.PH of the source (a PREMISE, as in the row) and the row's seven ranges.
   The 1.3.1 template is DU/Zd/ZdRdiCopyKU.rdi_dcpy over ZdRdiCopyU (the copy was the source with five new block
   ids). At 1.4 the copy's window, prev and pending_buf are PARTIAL copies over the new blocks' own bytes:
   - [dcfg_dcpy14], [dwf_dcpy14]: the lengths are the fresh blocks', the cells the source's or a fresh block's;
   - [dinvR_dcpy14]: of dinvR's fields three read an array: di_cty (the cell types: [cty_dcpy14]), di_hash (the hash
     chains over the partial prev: DeflPend.dhashb_dcpy14, THE ONE USE OF PH) and di_syms (the symbol run of
     pending_buf, which the copy takes whole: DeflPend.blit2_get_run2);
   - [DI_dcpy14], [hn_dcpy14], [DIG_dcpy14], then the row.
   HWI, r_dadler2 and r_lz0s read scalars the copy does not write.
   Nothing here reads a state reached through a keep-reset. Model level, image free, U and P alike.
   A LEAF; nothing that exists is edited. *)
From Stdlib Require Import ZArith Bool Lia List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Deflate DeflateSetters DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateInvKeep DeflateDeqLz DeflPend.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdDeqCopy14U.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** the configuration and the well-formedness record *)

Lemma dcfg_dcpy14 : forall s b0 bw bp bh bb gw gp gb, dcfg s -> dcfg (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb H. destruct H; constructor; try assumption; DeflPend.dcpy14_cbn;
    first [ discriminate
          | rewrite !arr_len_blit; unfold blk_bytes, blk_ush; rewrite arr_len_init; reflexivity ].
Qed.

Lemma dwf_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  RefDeflateRel.dwf s -> RefDeflateRel.dwf (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb H. destruct H; constructor; try assumption; DeflPend.dcpy14_cbn;
    first [ discriminate
          | rewrite !arr_len_blit; unfold blk_bytes, blk_ush; rewrite arr_len_init; reflexivity
          | intros i Hi; apply ZdDeqCopy14U.blit0_cell;
            [first [apply ZdDeqCopy14U.blk_bytes_cell | apply ZdDeqCopy14U.blk_ush_cell] | auto] ].
Qed.

(* ===================================================================== *)
(** ** the invariant *)

Lemma zin_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  zin (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb) = DeflPend.dcpy14 (zin s) b0 bw bp bh bb gw gp gb.
Proof. intros [] b0 bw bp bh bb gw gp gb. reflexivity. Qed.

(** the cell types: a partial copy over a fresh block of the same length *)
Lemma u8a_blit_same : forall (J src : arr) o n,
  DeflateInvKeep.u8a J -> DeflateInvKeep.u8a src -> arr_len J <= arr_len src ->
  DeflateInvKeep.u8a (arr_blit J o src o n).
Proof.
  intros J src o n HJ HS HL i Hi. rewrite arr_len_blit in Hi. rewrite arr_get_blit.
  destruct ((o <=? i) && (i <? o + Z.max 0 n) && arr_inb J i); [| exact (HJ i Hi)].
  replace (o + (i - o)) with i by lia. apply HS. lia.
Qed.

Lemma u16a_blit_same : forall (J src : arr) o n,
  DeflateInvKeep.u16a J -> DeflateInvKeep.u16a src -> arr_len J <= arr_len src ->
  DeflateInvKeep.u16a (arr_blit J o src o n).
Proof.
  intros J src o n HJ HS HL i Hi. rewrite arr_len_blit in Hi. rewrite arr_get_blit.
  destruct ((o <=? i) && (i <? o + Z.max 0 n) && arr_inb J i); [| exact (HJ i Hi)].
  replace (o + (i - o)) with i by lia. apply HS. lia.
Qed.

Lemma u8a_blk_bytes : forall g n, DeflateInvKeep.u8a (blk_bytes g n).
Proof. intros g n i _. apply ZdDeqCopy14U.blk_bytes_cell. Qed.

Lemma u16a_blk_ush : forall g n, DeflateInvKeep.u16a (blk_ush g n).
Proof. intros g n i _. apply ZdDeqCopy14U.blk_ush_cell. Qed.

Local Ltac len14 := rewrite ?arr_len_blit; unfold blk_bytes, blk_ush; rewrite arr_len_init; lia.

Lemma cty_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  DeflateInvKeep.cty s ->
  arr_len (ds_window s) = 2 * ds_w_size s -> arr_len (ds_prev s) = ds_w_size s ->
  arr_len (ds_pending_buf s) = ds_lit_bufsize s * 4 ->
  DeflateInvKeep.cty (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb H LW LP LB. destruct H; constructor; try assumption; DeflPend.dcpy14_cbn.
  - (* pending_buf: the pending run, then the symbol run *)
    apply u8a_blit_same; [apply u8a_blit_same; [apply u8a_blk_bytes | assumption | len14] | assumption | len14].
  - (* window *) apply u8a_blit_same; [apply u8a_blk_bytes | assumption | len14].
  - (* prev *) apply u16a_blit_same; [apply u16a_blk_ush | assumption | len14].
Qed.

(** the three cells of symbol i lie in the symbol run, which the copy takes whole (its own lemma: lia sees a small
    context here, not dinvR's forty facts) *)
Lemma sym_cells14 : forall gb (pb : arr) po pend lb sn n i,
  0 <= lb -> lb + sn <= 4 * lb -> sn = 3 * Z.of_nat n -> (i < n)%nat ->
  let c := arr_blit (arr_blit (blk_bytes gb (lb * 4)) po pb po pend) lb pb lb sn in
  arr_get c (lb + 3 * Z.of_nat i) = arr_get pb (lb + 3 * Z.of_nat i)
  /\ arr_get c (lb + 3 * Z.of_nat i + 1) = arr_get pb (lb + 3 * Z.of_nat i + 1)
  /\ arr_get c (lb + 3 * Z.of_nat i + 2) = arr_get pb (lb + 3 * Z.of_nat i + 2).
Proof.
  intros gb pb po pend lb sn n i LB SY SN Hi c. unfold c.
  split; [| split]; apply DeflPend.blit2_get_run2; first [lia | unfold blk_bytes; rewrite arr_len_init; lia].
Qed.

(** hb = 0 (the boundary form: dinv is dinvR 3 0 true) *)
Lemma dinvR_dcpy14 : forall rm fz s b0 bw bp bh bb gw gp gb,
  dinvR rm 0 fz s -> DeflPend.PH s ->
  arr_len (ds_window s) = 2 * ds_w_size s -> arr_len (ds_prev s) = ds_w_size s ->
  arr_len (ds_pending_buf s) = ds_lit_bufsize s * 4 ->
  0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  0 <= ds_lit_bufsize s -> ds_lit_bufsize s + ds_sym_next s <= 4 * ds_lit_bufsize s ->
  dinvR rm 0 fz (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros rm fz s b0 bw bp bh bb gw gp gb H P LW LP LBF W R LB SY.
  destruct H; constructor; try assumption.
  - (* the cell types *) apply cty_dcpy14; assumption.
  - (* the hash chains over the partial prev *)
    exact (DeflPend.dhashb_dcpy14 s b0 bw bp bh bb gw gp gb P W R).
  - (* the symbols: the copy takes the symbol run whole *)
    match goal with Hs : exists syms, dsyms syms _ /\ _ |- _ => destruct Hs as (syms & DS & COV) end.
    exists syms. split; [| exact COV].
    destruct DS as [SN SV SD SB SFL SFD SFB SOL SSL]. constructor; try assumption.
    intros i d lc Hn. destruct (SB i d lc Hn) as (B0 & B1 & B2).
    assert (Hi : (i < length syms)%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
    destruct (sym_cells14 gb (ds_pending_buf s) (ds_pending_out s) (ds_pending s) (ds_lit_bufsize s) (ds_sym_next s)
                (length syms) i LB SY SN Hi) as (E0 & E1 & E2).
    DeflPend.dcpy14_cbn. rewrite E0, E1, E2. exact (conj B0 (conj B1 B2)).
Qed.

Lemma DI_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  DI s -> DeflPend.PH s ->
  0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  0 <= ds_lit_bufsize s -> ds_lit_bufsize s + ds_sym_next s <= 4 * ds_lit_bufsize s ->
  DI (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb (C & I) P W R LB SY. split.
  - exact (dcfg_dcpy14 s b0 bw bp bh bb gw gp gb C).
  - rewrite zin_dcpy14.
    exact (dinvR_dcpy14 3 true (zin s) b0 bw bp bh bb gw gp gb I P (cf_wl _ C) (cf_pl _ C) (cf_bl _ C) W R LB SY).
Qed.

(* ===================================================================== *)
(** ** the header-state normalization commutes with the copy *)

Lemma hz_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  ZdRdiDefU.r_hz (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb) = ZdRdiDefU.r_hz s.
Proof. intros s b0 bw bp bh bb gw gp gb. reflexivity. Qed.

Lemma hn_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  ZdRdiDefU.r_hn (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb)
  = DeflPend.dcpy14 (ZdRdiDefU.r_hn s) b0 bw bp bh bb gw gp gb.
Proof.
  intros s b0 bw bp bh bb gw gp gb. unfold ZdRdiDefU.r_hn. rewrite hz_dcpy14.
  destruct (ZdRdiDefU.r_hz s); destruct s; reflexivity.
Qed.

(** DI of the normalized copy: r_hn writes status, gzhead and the bit buffer only *)
Lemma DIhn_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  DI (ZdRdiDefU.r_hn s) -> DeflPend.PH s ->
  0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  0 <= ds_lit_bufsize s -> ds_lit_bufsize s + ds_sym_next s <= 4 * ds_lit_bufsize s ->
  DI (DeflPend.dcpy14 (ZdRdiDefU.r_hn s) b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb D P W R LB SY.
  apply DI_dcpy14; [exact D | ..]; unfold ZdRdiDefU.r_hn; destruct (ZdRdiDefU.r_hz s); assumption.
Qed.

Lemma DIG_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  ZdRdiDefU.r_DIG s -> DeflPend.PH s ->
  0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  0 <= ds_lit_bufsize s -> ds_lit_bufsize s + ds_sym_next s <= 4 * ds_lit_bufsize s ->
  ZdRdiDefU.r_DIG (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb (D & RR) P W R LB SY. split.
  - rewrite hn_dcpy14. exact (DIhn_dcpy14 s b0 bw bp bh bb gw gp gb D P W R LB SY).
  - exact RR.
Qed.

(* ===================================================================== *)
(** ** the row: DU/Zd/ZdCopyClosedU.RDI_DC14_row, word for word *)

Lemma gzhead_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  ds_gzhead (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb) = ds_gzhead s.
Proof. reflexivity. Qed.

Theorem rdi_dcpy14 : forall ds z b0 bw bp bh bb gw gp gb, ZdRdiDefU.dsk_rdi ds z -> DeflPend.PH ds ->
    0 < ds_w_size ds -> 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32 -> 0 <= ds_high_water ds <= 2 * ds_w_size ds ->
    0 <= ds_pending_out ds -> ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds ->
    0 <= ds_lit_bufsize ds -> ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds ->
    ZdRdiDefU.dsk_rdi (DeflPend.dcpy14 ds b0 bw bp bh bb gw gp gb) z.
Proof.
  intros ds z b0 bw bp bh bb gw gp gb (DW & D0 & DG & HW & AD & LF) P W R _ _ _ LB SY.
  unfold ZdRdiDefU.dsk_rdi. split; [| split; [| split; [| split; [| split]]]].
  (* each part: the copy's scalar projections are reduced in the goal first, so that no conversion through the
     copy's let-chain is left to the kernel *)
  - intros G. rewrite gzhead_dcpy14 in G. exact (dwf_dcpy14 ds b0 bw bp bh bb gw gp gb (DW G)).
  - intros G. rewrite gzhead_dcpy14 in G. exact (DI_dcpy14 ds b0 bw bp bh bb gw gp gb (D0 G) P W R LB SY).
  - intros G. rewrite gzhead_dcpy14 in G. destruct (DG G) as (DGs & Wr & W2).
    split; [exact (DIG_dcpy14 ds b0 bw bp bh bb gw gp gb DGs P W R LB SY) |].
    DeflPend.dcpy14_cbn. exact (conj Wr W2).
  - unfold DeflateDeqLz.HWI in *. DeflPend.dcpy14_cbn. exact HW.
  - unfold ZdRdiDefU.r_dadler2 in *. DeflPend.dcpy14_cbn. exact AD.
  - unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in *. DeflPend.dcpy14_cbn. exact LF.
Qed.
