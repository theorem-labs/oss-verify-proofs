(*         (Part D, ZI_SD_P,           ): the plain-build twin of                   's image-bound part (its lines
   22-188: the cells plumbing between the mmap-port's srep_inf (ZiRepP: IS6P, E1 MemRel cells over DPImg.psegs) and the
   rw_cells the plain walks read, both ways). Same lemma names (cite them as ZiSetdictKitP.x); the image-free rest of
   ZiSetdictKit (win_bytes, uwk_*, uw_out', uw_corr_body, ...) is cited from DU. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeq InflateIeqKit InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit.                    (* image-free: win_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_updwinU H_isdU.          (* image-free: uw_cells, isd_cells *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RHeapTailP.   (* zlib 1.4: wr_bytes_rd, for the struct's padding bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
Import ListNotations.
Open Scope Z_scope.


(* ===================================================================== *)
(** ** cells: read-only and writable *)
(* ===================================================================== *)
Lemma ro_rw : forall m A cs, ro_cells psegs m A cs -> wr_at psegs m A (Z.of_nat (cells_size cs)) -> rw_cells psegs m A cs.
Proof. intros m A cs H W. split; assumption. Qed.

Lemma ro_cells_cons : forall m A c cs, ro_cells psegs m A [c] -> ro_cells psegs m (A + Z.of_nat (csize c)) cs ->
  ro_cells psegs m A (c :: cs).
Proof.
  intros m A c cs [W1 B1] [W2 B2]. split.
  - cbn in W1 |- *. tauto.
  - cbn [cells_bytes] in B1 |- *. rewrite app_nil_r in B1. apply bytes_at_app. split; [exact B1|].
    rewrite cbytes_length by (cbn in W1; tauto). exact B2.
Qed.

Lemma wr_at_sub : forall m A n B k, wr_at psegs m A n -> A <= B -> 0 <= k -> B + k <= A + n -> wr_at psegs m B k.
Proof.
  intros m A n B k (H0 & H1 & H) AB K0 BK. split; [lia|]. split; [lia|].
  intros i Hi. replace (B + i) with (A + (B - A + i)) by lia. apply H. lia.
Qed.

Lemma ro_C8 : forall m a v, MemRel.cell psegs m a 8 v -> 0 <= a -> a + 8 <= 2^64 -> ro_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof. intros. apply CellBridge.cell_ro_cells_C8; assumption. Qed.
Lemma ro_C4 : forall m a v, MemRel.cell psegs m a 4 v -> 0 <= a -> a + 4 <= 2^64 -> ro_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof. intros. apply CellBridge.cell_ro_cells_C4; assumption. Qed.

(** IS6's 32 scalars, field by field *)
Ltac is6_open H :=
  unfold IS6P.is6_scalars, IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals in H;
  cbn [MemRel.fields ISLayout.q_strm ISLayout.q_window] in H.

Ltac fix_addr k := lazymatch goal with |- ro_cells _ _ ?a _ => replace a with k by (cbn [csize]; lia) end.

(** zlib 1.4 (                 ): [n] padding bytes of a writable block outside the image, as one byte cell (the
    representation IS6P names the 34 scalars only; the struct's padding reads as whatever bytes the block holds) *)
Lemma ro_pad : forall m a n, 0 <= n -> wr_at psegs m a n ->
  (a + n <= AddrP.img_lo \/ AddrP.img_hi <= a) ->
  exists bs, ro_cells psegs m a [CB (Z.to_nat n) bs].
Proof.
  intros m a n N0 W OUT.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RHeapTailP.wr_bytes_rd m a n N0 W ltac:(intros i Hi; lia)) as (bs & B & L).
  exists bs. split.
  - cbn. split; [lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
Qed.

(** the state's head as inflateSetDictionary reads it (zlib 1.4: reqwrap at S + 20, IS6P's 33rd scalar; 4 padding
    bytes at S + 36; the state outside the image, for the padding's bytes) *)
Lemma isd_cells_of : forall m S pv W s,
  IS6P.is6_scalars m S (ISLayout.ISP pv W) s -> 0 <= S -> S + 7176 <= 2^64 -> wr_at psegs m S 7176 ->
  (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  exists ipad,
    rw_cells psegs m S (isd_cells pv (is_mode s) (is_last s) (is_wrap s) (is_reqwrap s) (is_havedict s) (is_flags s)
                          (is_dmax s) ipad (is_check s)).
Proof.
  intros m S pv W s H S0 SH WR OUT. is6_open H.
  pose proof H as HQ. do 32 (destruct HQ as [_ HQ]). destruct HQ as [CRW _].
  destruct H as (C0 & C8 & C12 & C16 & C20 & C24 & C28 & C32 & _).
  destruct (ro_pad m (S + 36) 4 ltac:(lia) ltac:(eapply wr_at_sub; [exact WR| lia| lia| lia]) ltac:(lia)) as (ipad & PD).
  exists ipad.
  apply ro_rw; [| eapply wr_at_sub; [exact WR| lia| cbn; lia| cbn; lia]].
  unfold isd_cells.
  apply ro_cells_cons; [apply ro_C8; [rewrite Z.add_0_r in C0; exact C0| lia| lia]|]. fix_addr (S + 8).
  apply ro_cells_cons; [apply ro_C4; [exact C8| lia| lia]|]. fix_addr (S + 12).
  apply ro_cells_cons; [apply ro_C4; [exact C12| lia| lia]|]. fix_addr (S + 16).
  apply ro_cells_cons; [apply ro_C4; [exact C16| lia| lia]|]. fix_addr (S + 20).
  apply ro_cells_cons; [apply ro_C4; [exact CRW| lia| lia]|]. fix_addr (S + 24).
  apply ro_cells_cons; [apply ro_C4; [exact C20| lia| lia]|]. fix_addr (S + 28).
  apply ro_cells_cons; [apply ro_C4; [exact C24| lia| lia]|]. fix_addr (S + 32).
  apply ro_cells_cons; [apply ro_C4; [exact C28| lia| lia]|]. fix_addr (S + 36).
  apply ro_cells_cons; [exact PD|]. fix_addr (S + 40).
  apply ro_C8; [exact C32| lia| lia].
Qed.

(* ===================================================================== *)
(** ** one byte: bytes_at and E1's cell *)
(* ===================================================================== *)
Lemma cell1_of_bytes : forall m a b, bytes_at psegs m a [b] -> MemRel.cell psegs m a 1 (bv_unsigned b).
Proof.
  intros m a b H. pose proof (bytes_at_bound _ _ _ _ H) as [A0 A1]. cbn [length] in A1.
  apply CellBridge.cell_ov. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn.
  pose proof (bytes_at_rdn psegs m a [b] 0 1 H ltac:(cbn; lia)) as R. rewrite Z.add_0_r in R.
  change (Z_to_bv 64 a) with (wa a). rewrite R. cbn [firstn skipn Z_to_le_bytes]. f_equal. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma bytes1_of_cell : forall m a v, MemRel.cell psegs m a 1 v -> 0 <= a < 2^64 -> bytes_at psegs m a [Z_to_bv 8 v].
Proof.
  intros m a v H Ha. apply CellBridge.cell_ov in H. apply CellBridge.ov_bytes_at; [lia| cbn; lia|].
  cbn [length]. change (wa a) with (Z_to_bv 64 a). rewrite H. reflexivity.
Qed.

(** the window's bytes, as a list, from E1's cells *)

Lemma win_rw_of : forall m W n f, MemRel.cells psegs m W 1 1 n f -> wr_at psegs m W n -> 0 <= W -> W + n <= 2^64 -> 0 <= n ->
  rw_cells psegs m W [CB (Z.to_nat n) (ZiSetdictKit.win_bytes n f)].
Proof.
  intros m W n f C WR W0 WH N0. split.
  - split; [cbn; split; [apply ZiSetdictKit.win_bytes_length| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact W0|]. split; [rewrite ZiSetdictKit.win_bytes_length; lia|].
    intros i Hi. rewrite ZiSetdictKit.win_bytes_length in Hi.
    assert (Ci : MemRel.cell psegs m (W + 1 * Z.of_nat i) 1 (f (Z.of_nat i))) by (apply C; lia).
    rewrite Z.mul_1_l in Ci. apply bytes1_of_cell in Ci; [| lia].
    destruct Ci as (_ & _ & Ci). specialize (Ci 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in Ci.
    rewrite Ci. cbn [nth_error]. unfold ZiSetdictKit.win_bytes. rewrite nth_error_map, nth_error_seq.
    replace (i <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact WR.
Qed.

Lemma win_cells_of_rw : forall m W n bs, rw_cells psegs m W [CB n bs] ->
  MemRel.cells psegs m W 1 1 (Z.of_nat n) (fun i => bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0))).
Proof.
  intros m W n bs [[[LEN _] B] _] i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. cbn [cell_wf] in LEN.
  assert (Bi : bytes_at psegs m (W + Z.of_nat (Z.to_nat i)) [nth (Z.to_nat i) bs (Z_to_bv 8 0)]).
  { rewrite <- (firstn_skipn (Z.to_nat i) bs) in B. apply bytes_at_app in B. destruct B as [_ B].
    rewrite length_firstn in B. replace (Nat.min (Z.to_nat i) (length bs)) with (Z.to_nat i) in B by lia.
    destruct (skipn (Z.to_nat i) bs) as [|b0 rest] eqn:E.
    - exfalso. apply (f_equal (@length byte)) in E. rewrite length_skipn in E. cbn in E. lia.
    - replace (nth (Z.to_nat i) bs (Z_to_bv 8 0)) with b0.
      + change (b0 :: rest) with ([b0] ++ rest) in B. apply bytes_at_app in B. destruct B as [B _]. exact B.
      + rewrite <- (firstn_skipn (Z.to_nat i) bs). rewrite app_nth2 by (rewrite length_firstn; lia).
        rewrite length_firstn. replace (Z.to_nat i - Nat.min (Z.to_nat i) (length bs))%nat with 0%nat by lia. rewrite E. reflexivity. }
  rewrite Z2Nat.id in Bi by lia. rewrite Z.mul_1_l. apply cell1_of_bytes. exact Bi.
Qed.

(* ===================================================================== *)
(** ** E1 cells survive agreement *)
(* ===================================================================== *)
Lemma cell_agree : forall m m' a w v, MemRel.cell psegs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a < 2^64 -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell psegs m' a w v.
Proof.
  intros m m' a w v H AG A0 AH. unfold MemRel.cell in *. rewrite <- H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn_ext.
  - unfold SymEx2Expr.zw. rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; lia). lia.
  - intros x Hx. unfold SymEx2Expr.zw in Hx. rewrite Z_to_bv_unsigned, bv_wrap_small in Hx by (unfold bv_modulus; lia).
    rewrite <- (Z_to_bv_bv_unsigned x). apply AG. lia.
Qed.

(** the window block (S + 68 .. S + 96) as updatewindow reads it *)
Lemma uw_cells_of : forall m S pv W s,
  IS6P.is6_scalars m S (ISLayout.ISP pv W) s -> 0 <= S -> S + 7176 <= 2^64 -> wr_at psegs m S 7176 ->
  (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) ->
  exists pad, rw_cells psegs m (S + 68) (uw_cells (is_wbits s) (is_wsize s) (is_whave s) (is_wnext s) pad W).
Proof.
  intros m S pv W s H S0 SH WR OUT. is6_open H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C56 & C60 & C64 & C68 & C72 & _).
  destruct (ro_pad m (S + 84) 4 ltac:(lia) ltac:(eapply wr_at_sub; [exact WR| lia| lia| lia]) ltac:(lia)) as (pad & PD).
  exists pad.
  apply ro_rw; [| eapply wr_at_sub; [exact WR| lia| cbn; lia| cbn; lia]].
  unfold uw_cells.
  apply ro_cells_cons; [apply ro_C4; [exact C56| lia| lia]|]. fix_addr (S + 72).
  apply ro_cells_cons; [apply ro_C4; [exact C60| lia| lia]|]. fix_addr (S + 76).
  apply ro_cells_cons; [apply ro_C4; [exact C64| lia| lia]|]. fix_addr (S + 80).
  apply ro_cells_cons; [apply ro_C4; [exact C68| lia| lia]|]. fix_addr (S + 84).
  apply ro_cells_cons; [exact PD|]. fix_addr (S + 88).
  apply ro_C8; [exact C72| lia| lia].
Qed.

(* ===================================================================== *)
(** ** writing back: the 32 scalars after inflateSetDictionary's stores *)
(* ===================================================================== *)
Lemma is6_set : forall m m' S pv W W' s (md hd ws wh wn : Z),
  IS6P.is6_scalars m S (ISLayout.ISP pv W) s ->
  (forall x, S <= x < S + 7176 -> ~ (S + 8 <= x < S + 12) -> ~ (S + 24 <= x < S + 28) -> ~ (S + 68 <= x < S + 96) ->
     m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 8) 4 md -> MemRel.cell psegs m' (S + 24) 4 hd -> MemRel.cell psegs m' (S + 68) 4 (is_wbits s) ->
  MemRel.cell psegs m' (S + 72) 4 ws ->
  MemRel.cell psegs m' (S + 76) 4 wh -> MemRel.cell psegs m' (S + 80) 4 wn -> MemRel.cell psegs m' (S + 88) 8 W' ->
  0 <= S -> S + 7176 <= 2^64 ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W') (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext s wn) wh) ws) hd) md).
Proof.
  intros m m' S pv W W' s md hd ws wh wn H AG Cmd Chd Cwb Cws Cwh Cwn CW S0 SH.
  is6_open H. repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  unfold IS6P.is6_scalars, IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals.
  cbn [MemRel.fields ISLayout.q_strm ISLayout.q_window
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_sane is_back is_was
       iset_mode iset_havedict iset_wsize iset_whave iset_wnext].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    first [ assumption
          | (eapply cell_agree; [eassumption | intros x Hx; apply AG; cbn in Hx; lia | lia | cbn; lia]) ].
Qed.

(* ===================================================================== *)
(** ** the model's updatewindow after the grant (UWK) on the bytes: H_uwrunU.uw_out *)
(* ===================================================================== *)

