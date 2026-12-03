(*         (Part D, ZI_SD,           ): pc-inflate's srep_inf_at (ZiRepU r4) across inflateSetDictionary's writes:
   - [srep_inf_at_agree]: the exact part survives a memory that agrees on the z_stream, the struct and the window;
   - [srep_inf_at_mode]: the mode cell rewritten (MEM: the refused window);
   - [srep_inf_at_new]: the struct's scalars and the window rewritten (updatewindow's copy, present or granted window),
     the rest of the struct, the z_stream and the header agreeing; the window's facts given. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_updwinU H_isdU H_uwrunU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the arrays (lens / work / codes, S + 168 .. S + 7160) under agreement *)
Lemma is6_arrays_agree : forall (m m' : mem) S s,
  IS6.is6_arrays m S s -> (forall x, S + 168 <= x < S + 7160 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 7176 <= 2^64 ->
  IS6.is6_arrays m' S s.
Proof.
  intros m m' S s ARR AG S0 SH.
  unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA, Segs6u.s6u_segs in *.
  destruct ARR as (LN & WK & CD).
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; lia).
  split; [|split].
  - eapply ZdLawsU.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - eapply ZdLawsU.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - eapply ZdLawsU.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
Qed.

(** the window's cells under agreement *)
Lemma win_agree : forall (m m' : mem) W n f,
  MemRel.cells Segs6u.s6u_segs m W 1 1 n f -> (forall x, W <= x < W + n -> m' (wa x) = m (wa x)) -> 0 <= W -> W + n <= 2^64 ->
  MemRel.cells Segs6u.s6u_segs m' W 1 1 n f.
Proof.
  intros m m' W n f C AG W0 WH. unfold Segs6u.s6u_segs in *.
  eapply ZdLawsU.cells_agree_in with (lo := W) (len := n); [exact C | exact AG | lia | lia | lia | lia |].
  destruct (Z_le_gt_dec n 0); [left; lia| right; cbn; lia].
Qed.

Lemma srep_inf_at_agree : forall (m m' : mem) L HA pv z s S W h,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  (forall x, S <= x < S + IS_SIZE -> m' (wa x) = m (wa x)) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)) ->
  srep_inf_at m' L HA pv z s S W h.
Proof.
  intros m m' L HA pv z s S W h SAt AP AS AW.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS_SIZE, ISLayout.isl_SIZE in *.
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (ZdLawsU.zsrep_agree m m' pv S z ZS AP).
  - exact GZ.
  - unfold IS6.is6_scalars, Segs6u.s6u_segs in *.
    eapply ZdLawsU.fields_agree_in; [exact SC| exact IS6.is6_layout_within| | |];
      [intros x Hx; apply AS; unfold IS6.is6_SIZE in Hx; cbn in Hx; lia| lia| unfold IS6.is6_SIZE; cbn; lia].
  - eapply is6_arrays_agree; [exact ARR| intros x Hx; apply AS; lia| lia| lia].
  - intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply win_agree; [exact (WN WNZ)| exact (AW WNZ)| lia| lia].
  - exact RG.
  - exact BLK.
  - unfold isk_wr. split; [| split].
    + eapply ZdLawsU.wr_at_agree; [exact WS| intros x Hx; apply AS; unfold IS_SIZE, ISLayout.isl_SIZE in *; lia].
    + intros WNZ. eapply ZdLawsU.wr_at_agree; [exact (WW WNZ)| exact (AW WNZ)].
    + eapply ZdLawsU.wr_at_agree; [exact WZ| exact AP].   (* isk_wr r7: the z_stream *)
  - exact APt.
  - exact IV.
Qed.

(** the state record rebuilt from its own fields *)
Lemma iset_self : forall s md,
  iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext s (is_wnext s)) (is_whave s)) (is_wsize s)) (is_havedict s)) md
  = iset_mode s md.
Proof. intros s md. destruct s; reflexivity. Qed.

(** the mode cell rewritten, everything else of the struct, the z_stream and the window agreeing *)
Lemma srep_inf_at_mode : forall (m m' : mem) L HA pv z s S W h md,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  (forall x, S <= x < S + IS_SIZE -> ~ (S + 8 <= x < S + 12) -> m' (wa x) = m (wa x)) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)) ->
  wr_at psegs m' S IS_SIZE ->
  MemRel.cell psegs m' (S + 8) 4 md -> HEAD <= md <= SYNC ->
  srep_inf_at m' L HA pv z (iset_mode s md) S W h.
Proof.
  intros m m' L HA pv z s S W h md SAt AP AS AW WR' CMD MDR.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS_SIZE, ISLayout.isl_SIZE in *.
  pose proof SC as SC'. ZiSetdictKit.is6_open SC'.
  destruct SC' as (_ & _ & _ & _ & C20 & _ & _ & _ & _ & _ & C56 & C60 & C64 & C68 & C72 & _).
  cbn [is_havedict is_wbits is_wsize is_whave is_wnext iset_head] in C20, C56, C60, C64, C68.
  assert (AGc : forall a w v, MemRel.cell psegs m a w v -> S + 12 <= a -> a + Z.of_nat w <= S + 7176 -> MemRel.cell psegs m' a w v).
  { intros a w v C A1 A2. eapply ZiSetdictKit.cell_agree; [exact C| intros x Hx; apply AS; lia| lia| lia]. }
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (ZdLawsU.zsrep_agree m m' pv S z ZS AP).
  - exact GZ.
  - pose proof (ZiSetdictKit.is6_set m m' S pv W W (iset_head s h) md (is_havedict s) (is_wsize s) (is_whave s) (is_wnext s) SC)
      as X.
    replace (iset_head (iset_mode s md) h)
      with (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext (iset_head s h) (is_wnext s)) (is_whave s)) (is_wsize s))
                                     (is_havedict s)) md)
      by (destruct s; reflexivity).
    apply X; [intros x Hx N1 N2 N3; apply AS; [lia| exact N1] | exact CMD
             | apply AGc; [exact C20| lia| cbn; lia] | apply AGc; [exact C56| lia| cbn; lia] | apply AGc; [exact C60| lia| cbn; lia]
             | apply AGc; [exact C64| lia| cbn; lia] | apply AGc; [exact C68| lia| cbn; lia] | apply AGc; [exact C72| lia| cbn; lia]
             | lia| lia].
  - eapply is6_arrays_agree; [exact ARR| intros x Hx; apply AS; lia| lia| lia].
  - intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    cbn [is_window iset_mode]. eapply win_agree; [exact (WN WNZ)| exact (AW WNZ)| lia| lia].
  - unfold isk_ranges in *. cbn [is_mode iset_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize
      is_whave is_wnext is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
      is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    destruct RG as (_ & RG). split; [exact MDR| exact RG].
  - unfold isk_blocks, isk_blocks_hz in *. destruct s; exact BLK.
  - unfold isk_wr in *. split; [exact WR'| split].
    + intros WNZ. eapply ZdLawsU.wr_at_agree; [exact (proj1 (proj2 WRb) WNZ)| exact (AW WNZ)].
    + eapply ZdLawsU.wr_at_agree; [exact (proj2 (proj2 WRb))| exact AP].   (* isk_wr r7: the z_stream *)
  - unfold isk_apart in *. destruct s; exact APt.
  - unfold isk_inv in *. destruct s; exact IV.
Qed.

(** the struct's scalars and the window rewritten: the assembly (the scalars and the window's facts given) *)
Lemma srep_inf_at_new : forall (m m' : mem) L L' HA pv z s s2 S W W2 h,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  (forall x, S + 168 <= x < S + 7160 -> m' (wa x) = m (wa x)) ->
  wr_at psegs m' S IS_SIZE ->
  IS6.is6_scalars m' S (ISLayout.ISP pv W2) (iset_head s2 h) ->
  is_head s2 = is_head s -> is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s ->
  (W2 <> 0 -> MemRel.cells Segs6u.s6u_segs m' W2 1 1 (arr_len (is_window s2)) (arr_get (is_window s2))) ->
  (W2 <> 0 -> wr_at psegs m' W2 (arr_len (is_window s2))) ->
  isk_ranges s2 -> isk_blocks L' s2 S W2 -> isk_apart pv S W2 s2 -> isk_inv s2 S W2 ->
  srep_inf_at m' L' HA pv z s2 S W2 h.
Proof.
  intros m m' L L' HA pv z s s2 S W W2 h SAt AP AA WR' SC2 EH EL EW EC WN2 WW2 RG2 BL2 AP2 IV2.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & _).
  unfold IS_SIZE, ISLayout.isl_SIZE in *.
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (ZdLawsU.zsrep_agree m m' pv S z ZS AP).
  - rewrite EH. exact GZ.
  - exact SC2.
  - unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA. rewrite EL, EW, EC.
    eapply is6_arrays_agree; [exact ARR| exact AA| lia| lia].
  - exact WN2.
  - exact RG2.
  - exact BL2.
  - split; [exact WR'| split; [exact WW2|]].
    eapply ZdLawsU.wr_at_agree; [exact (proj2 (proj2 WRb))| exact AP].   (* isk_wr r7: the z_stream *)
  - exact AP2.
  - exact IV2.
Qed.

(** ** single E1 cells out of the walks' cell lists *)
Lemma rw_C4_at : forall (m : mem) a a' v, rw_cells psegs m a [C4 (Z_to_bv 64 v)] -> a = a' -> 0 <= v < 2^64 ->
  MemRel.cell psegs m a' 4 v.
Proof.
  intros m a a' v H E R. subst a'. pose proof (CellBridge.rw_cells_C4_cell psegs m a _ H) as C.
  rewrite unsigned_lit in C by lia. exact C.
Qed.

Lemma rw_C8_at : forall (m : mem) a a' v, rw_cells psegs m a [C8 (Z_to_bv 64 v)] -> a = a' -> 0 <= v < 2^64 ->
  MemRel.cell psegs m a' 8 v.
Proof.
  intros m a a' v H E R. subst a'. pose proof (CellBridge.rw_cells_C8_cell psegs m a _ H) as C.
  rewrite unsigned_lit in C by lia. exact C.
Qed.

(** the mode (S + 8) and havedict (S + 24) cells of H_isdU's head *)
Lemma isd_cells_get : forall (m : mem) S pv mode last wrap rqw hd flags dmax ipad check,
  rw_cells psegs m S (isd_cells pv mode last wrap rqw hd flags dmax ipad check) -> 0 <= mode < 2^64 -> 0 <= hd < 2^64 ->
  MemRel.cell psegs m (S + 8) 4 mode /\ MemRel.cell psegs m (S + 24) 4 hd.
Proof.
  intros m S pv mode last wrap rqw hd flags dmax ipad check H R1 R2. unfold isd_cells in H.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H) as [_ H1].
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H1) as [Hm H2].
  (* zlib 1.4: last, wrap, reqwrap before havedict *)
  pose proof (proj1 (rw_cells_app psegs _ _ [_; _; _] _) H2) as [_ H3].
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H3) as [Hh _].
  split; [eapply rw_C4_at; [exact Hm| cbn; lia| exact R1]| eapply rw_C4_at; [exact Hh| cbn; lia| exact R2]].
Qed.

(** the five cells of updatewindow's block (S + 68 .. S + 96) *)
Lemma uw_cells_get : forall (m : mem) S wbits wsize whave wnext pad W,
  rw_cells psegs m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
  0 <= wbits < 2^64 -> 0 <= wsize < 2^64 -> 0 <= whave < 2^64 -> 0 <= wnext < 2^64 -> 0 <= W < 2^64 ->
  MemRel.cell psegs m (S + 68) 4 wbits /\ MemRel.cell psegs m (S + 72) 4 wsize /\ MemRel.cell psegs m (S + 76) 4 whave
  /\ MemRel.cell psegs m (S + 80) 4 wnext /\ MemRel.cell psegs m (S + 88) 8 W.
Proof.
  intros m S wbits wsize whave wnext pad W H R1 R2 R3 R4 R5. unfold uw_cells in H.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H) as [H0 H1].
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H1) as [H4 H2].
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H2) as [H8 H3].
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H3) as [H12 H16].
  (* zlib 1.4: the 4 padding bytes before window *)
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H16) as [_ H20].
  split; [eapply rw_C4_at; [exact H0| lia| exact R1]|].
  split; [eapply rw_C4_at; [exact H4| cbn; lia| exact R2]|].
  split; [eapply rw_C4_at; [exact H8| cbn; lia| exact R3]|].
  split; [eapply rw_C4_at; [exact H12| cbn; lia| exact R4]|].
  eapply rw_C8_at; [exact H20| cbn; lia| exact R5].
Qed.

(** updatewindow's result keeps the window's invariants (wnext = whave while the window is not full) *)
Lemma uw_out'_inv : forall n wh wn copy bs dcb wh' wn' bs',
  ZiSetdictKit.uw_out' n wh wn copy bs dcb = (wh', wn', bs') -> 1 <= n -> 0 <= wh <= n -> 0 <= wn <= n ->
  (wh < n -> wn = wh) -> 0 <= copy ->
  0 <= wh' <= n /\ 0 <= wn' <= n /\ (wh' < n -> wn' = wh').
Proof.
  intros n wh wn copy bs dcb wh' wn' bs' E N1 H1 H2 H3 C0. unfold ZiSetdictKit.uw_out' in E.
  destruct (Z.leb_spec n copy) as [B1|B1].
  - injection E as <- <- _. lia.
  - destruct (Z.leb_spec copy (n - wn)) as [B2|B2].
    + injection E as <- <- _.
      destruct (Z.ltb_spec wh n) as [L|L]; destruct (Z.eqb_spec (wn + copy) n) as [K|K]; [pose proof (H3 L)| pose proof (H3 L)| |]; lia.
    + injection E as <- <- _. lia.
Qed.

(** a 4-byte cell holds a value and its low 32 bits alike *)
Lemma cell4_mod : forall (m : mem) a v, MemRel.cell psegs m a 4 (v mod 2^32) -> MemRel.cell psegs m a 4 v.
Proof.
  intros m a v H. unfold MemRel.cell in *. rewrite H. f_equal. apply (Z_to_le_bytes_mod 4 v 32). cbn. lia.
Qed.

(** a fresh window whose initial content is the granted block's bytes reads back as those bytes *)
Definition garb_of (bs : list byte) : Z -> Z -> Z := fun _ j => bv_unsigned (nth (Z.to_nat j) bs (Z_to_bv 8 0)).

Lemma win_bytes_garb : forall (bs : list byte) n i, 0 <= n -> length bs = Z.to_nat n ->
  ZiSetdictKit.win_bytes n (arr_get (iarr_u8_of (garb_of bs i) 0 n)) = bs.
Proof.
  intros bs n i N0 L. unfold ZiSetdictKit.win_bytes.
  apply (nth_ext _ _ (Z_to_bv 8 0) (Z_to_bv 8 0)); [rewrite length_map, length_seq; lia|].
  intros k Hk. rewrite length_map, length_seq in Hk.
  assert (NM : forall {A} (f : nat -> A) (N k : nat) d, (k < N)%nat -> nth k (map f (seq 0 N)) d = f k).
  { intros A f N k' d Hk'. rewrite (nth_indep _ d (f 0%nat)) by (rewrite length_map, length_seq; exact Hk').
    rewrite map_nth, seq_nth by exact Hk'. reflexivity. }
  rewrite NM by exact Hk.
  unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8, garb_of. rewrite Z.add_0_l, Nat2Z.id.
  pose proof (bv_unsigned_in_range 8 (nth k bs (Z_to_bv 8 0))) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R.
  unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma garb_bytes : forall (bs : list byte) n i, (forall j, 0 <= j < n -> 0 <= arr_get (iarr_u8_of (garb_of bs i) 0 n) j < 256).
Proof.
  intros bs n i j Hj. unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8, wrap8.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.
