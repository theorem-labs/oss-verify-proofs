(*         (Part D, ZI_SD_P,           ): the plain-build twin of                   's image-bound lemmas over the
   mmap-port's srep_inf (ZiRepP): srep_inf_at_mode / srep_inf_at_new (the struct after inflateSetDictionary's stores),
   rw_C4_at / rw_C8_at, isd_cells_get / uw_cells_get, cell4_mod. Same names (cite them as ZiSetdictRepP.x). The
   agreement lemmas are ZiReset2KitP's (is6_arrays_agreeP, win_agreeP, srep_inf_at_agreeP); the image-free ones
   (iset_self, uw_out'_inv, garb_of, win_bytes_garb, garb_bytes) are cited from DU/Zi/ZiSetdictRep. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit ZiSetdictRep.       (* image-free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_updwinU H_isdU H_uwrunU.  (* image-free: uw_cells, isd_cells *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP ZiReset2KitP ZiSetdictKitP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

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
  pose proof SC as SC'. ZiSetdictKitP.is6_open SC'.
  destruct SC' as (_ & _ & _ & _ & C20 & _ & _ & _ & _ & _ & C56 & C60 & C64 & C68 & C72 & _).
  cbn [is_havedict is_wbits is_wsize is_whave is_wnext iset_head] in C20, C56, C60, C64, C68.
  assert (AGc : forall a w v, MemRel.cell psegs m a w v -> S + 12 <= a -> a + Z.of_nat w <= S + 7176 -> MemRel.cell psegs m' a w v).
  { intros a w v C A1 A2. eapply ZiSetdictKitP.cell_agree; [exact C| intros x Hx; apply AS; lia| lia| lia]. }
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (ZRepLawsP.zsrep_agree m m' pv S z ZS AP).
  - exact GZ.
  - pose proof (ZiSetdictKitP.is6_set m m' S pv W W (iset_head s h) md (is_havedict s) (is_wsize s) (is_whave s) (is_wnext s) SC)
      as X.
    replace (iset_head (iset_mode s md) h)
      with (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext (iset_head s h) (is_wnext s)) (is_whave s)) (is_wsize s))
                                     (is_havedict s)) md)
      by (destruct s; reflexivity).
    apply X; [intros x Hx N1 N2 N3; apply AS; [lia| exact N1] | exact CMD
             | apply AGc; [exact C20| lia| cbn; lia] | apply AGc; [exact C56| lia| cbn; lia] | apply AGc; [exact C60| lia| cbn; lia]
             | apply AGc; [exact C64| lia| cbn; lia] | apply AGc; [exact C68| lia| cbn; lia] | apply AGc; [exact C72| lia| cbn; lia]
             | lia| lia].
  - eapply is6_arrays_agreeP; [exact ARR| intros x Hx; apply AS; lia| lia| lia].
  - intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    cbn [is_window iset_mode]. eapply win_agreeP; [exact (WN WNZ)| exact (AW WNZ)| lia| lia].
  - unfold isk_ranges in *. cbn [is_mode iset_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize
      is_whave is_wnext is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
      is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    destruct RG as (_ & RG). split; [exact MDR| exact RG].
  - unfold isk_blocks, isk_blocks_hz in *. destruct s; exact BLK.
  - unfold isk_wr in *. split; [exact WR'| split].
    + intros WNZ. eapply ZRepLawsP.wr_at_agree; [exact (proj1 (proj2 WRb) WNZ)| exact (AW WNZ)].
    + eapply ZRepLawsP.wr_at_agree; [exact (proj2 (proj2 WRb))| exact AP].   (* isk_wr r7: the z_stream *)
  - unfold isk_apart in *. destruct s; exact APt.
  - unfold isk_inv in *. destruct s; exact IV.
Qed.

(** the struct's scalars and the window rewritten: the assembly (the scalars and the window's facts given) *)
Lemma srep_inf_at_new : forall (m m' : mem) L L' HA pv z s s2 S W W2 h,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  (forall x, S + 168 <= x < S + 7160 -> m' (wa x) = m (wa x)) ->
  wr_at psegs m' S IS_SIZE ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W2) (iset_head s2 h) ->
  is_head s2 = is_head s -> is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s ->
  (W2 <> 0 -> MemRel.cells psegs m' W2 1 1 (arr_len (is_window s2)) (arr_get (is_window s2))) ->
  (W2 <> 0 -> wr_at psegs m' W2 (arr_len (is_window s2))) ->
  isk_ranges s2 -> isk_blocks L' s2 S W2 -> isk_apart pv S W2 s2 -> isk_inv s2 S W2 ->
  srep_inf_at m' L' HA pv z s2 S W2 h.
Proof.
  intros m m' L L' HA pv z s s2 S W W2 h SAt AP AA WR' SC2 EH EL EW EC WN2 WW2 RG2 BL2 AP2 IV2.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & _).
  unfold IS_SIZE, ISLayout.isl_SIZE in *.
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (ZRepLawsP.zsrep_agree m m' pv S z ZS AP).
  - rewrite EH. exact GZ.
  - exact SC2.
  - unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA. rewrite EL, EW, EC.
    eapply is6_arrays_agreeP; [exact ARR| exact AA| lia| lia].
  - exact WN2.
  - exact RG2.
  - exact BL2.
  - split; [exact WR'| split; [exact WW2|]].
    eapply ZRepLawsP.wr_at_agree; [exact (proj2 (proj2 WRb))| exact AP].   (* isk_wr r7: the z_stream *)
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



(** a 4-byte cell holds a value and its low 32 bits alike *)
Lemma cell4_mod : forall (m : mem) a v, MemRel.cell psegs m a 4 (v mod 2^32) -> MemRel.cell psegs m a 4 v.
Proof.
  intros m a v H. unfold MemRel.cell in *. rewrite H. f_equal. apply (Z_to_le_bytes_mod 4 v 32). cbn. lia.
Qed.


