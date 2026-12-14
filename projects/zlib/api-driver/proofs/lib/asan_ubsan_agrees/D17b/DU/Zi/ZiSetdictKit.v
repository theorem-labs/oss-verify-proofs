(*         (Part D, ZI_SD,           ): the representation plumbing ZI_SD needs between pc-inflate's srep_inf (ZiRepU:
   the J6U state layer IS6, E1 MemRel cells) and the kit DU framework's rw_cells the walks read, both ways:
   - reading: the state's head and window block, the window's bytes, as rw_cells (through Lib/CellBridge);
   - writing back: the state's 32 scalars at a memory that changed only in the fields inflateSetDictionary writes
     (mode, havedict, wsize, whave, wnext, window), and the window's bytes as MemRel cells. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeq InflateIeqKit InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RHeapTailU.   (* zlib 1.4: wr_bytes_rd, for the struct's padding bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_updwinU H_isdU H_uwrunU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiSetdictKit () := KReplay.lz_vm "##>kC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI47Corelib7Numbers7BinNums1Z00I!t@k<InflateState=i!s3%_state00C56Stdlib6ZArith6BinInt1Z3lebC!tQx8is_wsize!uv,4Init9Datatypes4bool!tj?eqbK!v[?1!u0l=!u0&IeqApi6UWnorm!u/25Logic2eq!w{n4Prog1M00!vC=prod!sF>6option00!zys2SM!sys4sretK!u@C1!zNy:iset_whave!t/~_wnext!t/y;!t/%indow!was8arr_bli!u1z9is!u/'!~L<subC!{l<negb!ujs6wrap32!#5r=t!#5r~!y?}!t,$!{O$!uQ<addK!#4sr1K!#4s@!sF3!#6O+!#7oz3UWKC;!t%Z4D17b2DU2Zi<ZiSetdictKit7uwk_res".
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
  unfold IS6.is6_scalars, IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals, Segs6u.s6u_segs in H;
  cbn [MemRel.fields ISLayout.q_strm ISLayout.q_window] in H.

Ltac fix_addr k := lazymatch goal with |- ro_cells _ _ ?a _ => replace a with k by (cbn [csize]; lia) end.

(** zlib 1.4 (                 ): [n] padding bytes of a writable block outside the image, as one byte cell (the
    representation IS6 names the 34 scalars only; the struct's padding reads as whatever bytes the block holds) *)
Lemma ro_pad : forall m a n, 0 <= n -> wr_at psegs m a n ->
  (a + n <= AddrU.img_lo \/ AddrU.img_hi <= a) ->
  exists bs, ro_cells psegs m a [CB (Z.to_nat n) bs].
Proof.
  intros m a n N0 W OUT.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.RHeapTailU.wr_bytes_rd m a n N0 W ltac:(intros i Hi; lia)) as (bs & B & L).
  exists bs. split.
  - cbn. split; [lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
Qed.

(** the state's head as inflateSetDictionary reads it (zlib 1.4: reqwrap at S + 20, IS6's 33rd scalar; 4 padding
    bytes at S + 36; the state outside the image, for the padding's bytes) *)
Lemma isd_cells_of : forall m S pv W s,
  IS6.is6_scalars m S (ISLayout.ISP pv W) s -> 0 <= S -> S + 7176 <= 2^64 -> wr_at psegs m S 7176 ->
  (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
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
Definition win_bytes (n : Z) (f : Z -> Z) : list byte := map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 (Z.to_nat n)).

Lemma win_bytes_length : forall n f, length (win_bytes n f) = Z.to_nat n.
Proof. intros. unfold win_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Lemma win_rw_of : forall m W n f, MemRel.cells psegs m W 1 1 n f -> wr_at psegs m W n -> 0 <= W -> W + n <= 2^64 -> 0 <= n ->
  rw_cells psegs m W [CB (Z.to_nat n) (win_bytes n f)].
Proof.
  intros m W n f C WR W0 WH N0. split.
  - split; [cbn; split; [apply win_bytes_length| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact W0|]. split; [rewrite win_bytes_length; lia|].
    intros i Hi. rewrite win_bytes_length in Hi.
    assert (Ci : MemRel.cell psegs m (W + 1 * Z.of_nat i) 1 (f (Z.of_nat i))) by (apply C; lia).
    rewrite Z.mul_1_l in Ci. apply bytes1_of_cell in Ci; [| lia].
    destruct Ci as (_ & _ & Ci). specialize (Ci 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in Ci.
    rewrite Ci. cbn [nth_error]. unfold win_bytes. rewrite nth_error_map, nth_error_seq.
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
(* zlib 1.4: 4 padding bytes at S + 84, between wnext and window; the state outside the image, for their bytes *)
Lemma uw_cells_of : forall m S pv W s,
  IS6.is6_scalars m S (ISLayout.ISP pv W) s -> 0 <= S -> S + 7176 <= 2^64 -> wr_at psegs m S 7176 ->
  (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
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
  IS6.is6_scalars m S (ISLayout.ISP pv W) s ->
  (forall x, S <= x < S + 7176 -> ~ (S + 8 <= x < S + 12) -> ~ (S + 24 <= x < S + 28) -> ~ (S + 68 <= x < S + 96) ->
     m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 8) 4 md -> MemRel.cell psegs m' (S + 24) 4 hd -> MemRel.cell psegs m' (S + 68) 4 (is_wbits s) ->
  MemRel.cell psegs m' (S + 72) 4 ws ->
  MemRel.cell psegs m' (S + 76) 4 wh -> MemRel.cell psegs m' (S + 80) 4 wn -> MemRel.cell psegs m' (S + 88) 8 W' ->
  0 <= S -> S + 7176 <= 2^64 ->
  IS6.is6_scalars m' S (ISLayout.ISP pv W') (iset_mode (iset_havedict (iset_wsize (iset_whave (iset_wnext s wn) wh) ws) hd) md).
Proof.
  intros m m' S pv W W' s md hd ws wh wn H AG Cmd Chd Cwb Cws Cwh Cwn CW S0 SH.
  is6_open H. repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  unfold IS6.is6_scalars, IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals, Segs6u.s6u_segs.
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
Lemma arr_get_of_list' : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 0 + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? zlength l) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite Z.sub_0_r. reflexivity.
Qed.

(** UWK (InflateIeqApi) as a pure function: [uwk_body] after the wsize = 0 initialisation *)
Definition uwk_body (src : arr) (e copy : Z) (s : inflate_state) : inflate_state :=
  if is_wsize s <=? copy then
    iset_whave (iset_wnext (iset_window s (arr_blit (is_window s) 0 src (e - is_wsize s) (is_wsize s))) 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (e - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      iset_whave (iset_wnext (iset_window s (arr_blit (is_window s) 0 src (e - copy) copy)) copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s.
Definition uwk_res (src : arr) (e copy : Z) (s : inflate_state) : inflate_state :=
  uwk_body src e copy (if is_wsize s =? 0 then UWnorm s else s).

Lemma UWK_res : forall {St : Type} src e copy s (st : St), UWK src e copy (Some s) st = Prog.MRet (Some (uwk_res src e copy s), st).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiSetdictKit ()) [] "##QIp%1p%2p'2p200g00!s'$1DS10Q1!s1$bS11f4g003Hg003eS12g005DS13Q11g005dS14Q12f1O1g006AS15O2g006_S16f1O1f1n010!s#$20000O1f2O2Q13Q13g008=S17g008WS18g009iS19g00:IS1:Q11O1f7O2S1;O1S1<!sZ%:kS1=f8Q!sG&O2S1>f0g00<>S1?f7!s?'g00=SS1@!ty%>5S1Ag00?VS1Bg00A7S1C!tV$1Q!u:%3O1Q15O2Q16f3O1f3!u01S1Dg00BYS1E!v=%D2S1FQ1DO1S1GQ15f6g00ERS1Hf5Q12!s@&IO2Q1IO6O2S1J!t-$S1K!sE$JO1O2O2O3!tT$>g00EoS1LQ14g00FMS1MQ1Hf4!sD$0g00GdS1Nf4Q!s>$Q1Ig00HAS1O!t7&PO2O1S1QO2f4Q1Q!u33R!sE%S!tQ$O1S1TQ!vK/Q!vF$Q1AQ1BQ1C!s%$DQ!ua$Q1GQ1Pf6Q1Hf5f4O2Q1R!uF%U!sG'FQ1U!v\$!sL&Q1SO2Q1S!sM%V!s5$S1W!um$V!um,!tN6!wV%Ng00I`S1X!wg-O!th$UQ1Mg00K?S1Y!s:$!tF$!uS$O2S1ZO1!t3$Z!s5%[!sZ$Z!xE&Z!v2-101S1\O1S1]!sW$\O1O2!uu$\!w#$YQ1]!s~+Q1\!sa3^O2O3!s;1!s41f2!z@$K\S1_Q1;g00LnS1`!uf'f7!uh/f0!tI$KQ!yE%!uj%T!s:$!vS%U!uF%aQ1^!tC?O2f2O4O2O3!{w$MNS1bQ18Q19!tF+!wX$cO1S1dQ1_Q1cQ!tc-6!xu4!|--2!|--2O1f2!yy3e!x}-eO1S1fQ15f5!{+&2!s;&gO2Q1gO6O2!st&gO2O2f1!u-$2Q!{g$!{J%f!|$%0Q1Nf3!{]'g!xd$!sp$h!{/%iO2f3Q1i!t]3j!sE%k!{X+l!#3}$Q17!v228O2S1mO!wS%=f!s?+O2f0Q1?!#3r+!|47!v@-4!v@-4O1f4!ta3n!v@-nO1!uA$nO1S1of7Q1Hf6f5!xn&!uk$5!uk'2!sU&o!u?%pO2f5Q1p!t,3q!|~%r!t4-r!}M%!t+%!vu&5Q1q!so%sO2Q1s!s\%tQ1sO2S1u!t=$t!}\/8!}\:Q!}W6r!|M'O!tK&q!}R'v!}R&vO1S1wO2!sU$v!#5i%xQ1v!|r3yO1S1z!sZ$y!}U+y!t-'z!t%+Q1y!sa3{!}U5!#8-$_Q1m!{X/8!}=6!ux%r!t%%{!|p43!|p'Q1bQ1<!sz$;Q!~97a!}F+2Q1[!z<;9O2S1|O1S1}Q1?!z<,!w3;f0!vX$!}V45!z<-5O1f5!y53~!y--~!z<&~O1S20f8Q1Hf7f6!z</6!z<-~O1Q20!yK$21O2f6Q2!#=o1S22!y^$23!xo,23O1Q22!xo&24!xZ%25Q24!ww226O1S27Q12Q26!xZ'2!tP%YQ27!sl+Q26!wW3S28f4O4!wN$|!wN/9Q!s@%!wt'!va%x!zE&x!t5%!wZ9:O2S29O1S2:Q1?f:!wZ7!yD&!wQ76!wQ-6O1f6!vJ3;!wQ,2;!wQ%2;O1S2<f9Q1Hf8f7!wQ/7!wQ,!sU$2<!wQ%=O2f7Q2=!t,3>!wQ%?!wQ-?O1Q2>!wQ'@!wQ&A!sH'XQ2A!sH-Q2A!w,5Bf5!w,%29!w,/:Q!s@%!{{-}!wS7!#6:'25!tD-5!y9-O2!wu&2!slC25!sR,i201bn0112001!t|%pB212!x`+vO1Q!#3w$!x['!xDD2@!tq-@!v70@!v75C!v7<C!v7Q4!tD-4!v7Y4!sR,!v27!s:K!{y$d!v1$=!#C++O2Q1lQ1?f6!vY3!#;X-!#>F'fQ1h!#>>%f3O2Q1j!zV%D!{d-D!#:?$!#>d&kO2Q1k!sM%E!s5$S2F!{^$E!#:0-6!#5{B!#:0+2D!{l-!t<$j!{l'G!~i%2G!uP%BQ2G!}m%2G!#4N2HO1S2I!sT$H!#4N'H!#4N&I!s{+Q2H!sa3J!#:&51!#:&%!#B\8!u7%l!t2$!us%D!t&%J!#:'3!#Am$3e!x2<!#5,/!~R$KO1g00Mhf5f4f3f2!tD%f1O2f0O6!{,$K!te/5!sG%g00OC!sX%!tD%f0!tJ&i212stpB0121i221s!s1$2i234copy!s4$3i241e!s1$4i253src!s3$5i262S!sc%6o").
Qed.

(** uw_out after the initialisation *)
Definition uw_out' (ws wh wn copy : Z) (bs dcb : list byte) : Z * Z * list byte :=
  if ws <=? copy then (ws, 0, skipn (Z.to_nat (copy - ws)) dcb)
  else if copy <=? ws - wn then ((if wh <? ws then wh + copy else wh), (if wn + copy =? ws then 0 else wn + copy),
                                lblit bs (Z.to_nat wn) dcb)
  else (ws, copy - (ws - wn), lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (ws - wn)) dcb)) 0 (skipn (Z.to_nat (ws - wn)) dcb)).

Lemma uw_out_eq : forall wbits wsize whave wnext copy bs dcb,
  uw_out wbits wsize whave wnext copy bs dcb
  = uw_out' (2 ^ wbits) (if wsize =? 0 then 0 else whave) (if wsize =? 0 then 0 else wnext) copy bs dcb.
Proof. reflexivity. Qed.

Lemma nth_lblit : forall (bs src : list byte) o j d, (o + length src <= length bs)%nat ->
  nth j (lblit bs o src) d =
  if (j <? o)%nat then nth j bs d else if (j <? o + length src)%nat then nth (j - o) src d else nth j bs d.
Proof.
  intros bs src o j d L. unfold lblit.
  destruct (Nat.ltb_spec j o) as [J1|J1].
  - rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn. destruct (Nat.ltb_spec j o); [reflexivity| lia].
  - rewrite app_nth2 by (rewrite length_firstn; lia). rewrite length_firstn. replace (Nat.min o (length bs)) with o by lia.
    destruct (Nat.ltb_spec j (o + length src)) as [J2|J2].
    + rewrite app_nth1 by lia. reflexivity.
    + rewrite app_nth2 by lia. rewrite nth_skipn. f_equal. lia.
Qed.

Lemma nth_win_bytes : forall n f j d, (j < Z.to_nat n)%nat -> nth j (win_bytes n f) d = Z_to_bv 8 (f (Z.of_nat j)).
Proof.
  intros n f j d H. apply nth_error_nth. unfold win_bytes. rewrite nth_error_map, nth_error_seq.
  replace (j <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

Lemma nth_to_bytes : forall (l : list Z) j, (j < length l)%nat -> nth j (to_bytes l) (Z_to_bv 8 0) = Z_to_bv 8 (nth j l 0).
Proof.
  intros l. induction l as [|x l IH]; intros j H; [cbn in H; lia|].
  destruct j as [|j]; [reflexivity|]. cbn [to_bytes map nth]. apply IH. cbn in H. lia.
Qed.

Lemma bv8_small : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof. intros v H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

Ltac isred := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
  is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
  iset_mode iset_havedict iset_wsize iset_whave iset_wnext iset_window iset_window_blk].

(** the window after uwk_body is uw_out''s bytes; the counters are uw_out''s *)
Lemma uw_corr_body : forall (s : inflate_state) (dc : list Z) (n wh' wn' : Z) (bs' : list byte),
  is_wsize s = n -> 1 <= n <= 8388608 -> arr_len (is_window s) = n ->
  0 <= is_whave s <= n -> 0 <= is_wnext s <= n ->
  zlength dc < 2^31 -> Forall (fun b => 0 <= b < 256) dc ->
  (forall i, 0 <= i < n -> 0 <= arr_get (is_window s) i < 256) ->
  uw_out' n (is_whave s) (is_wnext s) (zlength dc) (win_bytes n (arr_get (is_window s))) (to_bytes dc) = (wh', wn', bs') ->
  exists A', uwk_body (arr_of_list dc) (zlength dc) (zlength dc) s = iset_window (iset_whave (iset_wnext s wn') wh') A'
             /\ arr_len A' = n /\ length bs' = Z.to_nat n
             /\ (forall i, 0 <= i < n -> arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0))).
Proof.
  intros s dc n wh' wn' bs' WS N AL WH WN DL DB WR OUT.
  dstate1 s. cbn [is_wsize is_whave is_wnext is_window] in *. subst f_wsize.
  set (c := zlength dc) in *.
  assert (C0 : 0 <= c) by (unfold c, zlength; lia).
  set (bs := win_bytes n (arr_get f_window)) in *.
  assert (LBS : length bs = Z.to_nat n) by apply win_bytes_length.
  assert (LDC : length (to_bytes dc) = Z.to_nat c) by (unfold to_bytes, c, zlength; rewrite length_map; lia).
  assert (NB : forall j, (j < Z.to_nat n)%nat -> bv_unsigned (nth j bs (Z_to_bv 8 0)) = arr_get f_window (Z.of_nat j)).
  { intros j Hj. subst bs. rewrite nth_win_bytes by exact Hj. apply bv8_small. apply WR. lia. }
  assert (ND : forall j, (j < Z.to_nat c)%nat -> bv_unsigned (nth j (to_bytes dc) (Z_to_bv 8 0)) = nth j dc 0).
  { intros j Hj. rewrite nth_to_bytes by (unfold c, zlength in Hj; lia). apply bv8_small.
    apply (proj1 (Forall_forall _ _) DB). apply nth_In. unfold c, zlength in Hj. lia. }
  assert (ARR : forall j, 0 <= j < c -> arr_get (arr_of_list dc) j = nth (Z.to_nat j) dc 0) by (intros; apply arr_get_of_list'; lia).
  assert (INB : forall j, 0 <= j < n -> arr_inb f_window j = true)
    by (intros j Hj; unfold arr_inb; rewrite AL; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  unfold uw_out' in OUT. unfold uwk_body. cbn [is_wsize is_whave is_wnext is_window iset_window iset_wnext iset_whave].
  destruct (Z.leb_spec n c) as [FC|PC].
  - (* the full copy *)
    injection OUT as <- <- <-.
    exists (arr_blit f_window 0 (arr_of_list dc) (c - n) n).
    split; [reflexivity|]. split; [rewrite arr_len_blit; exact AL|].
    split; [rewrite length_skipn; lia|].
    intros i Hi. rewrite arr_get_blit, INB by lia.
    replace ((0 <=? i) && (i <? 0 + Z.max 0 n) && true) with true
      by (symmetry; rewrite andb_true_r; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    rewrite ARR by lia. rewrite nth_skipn, ND by lia. f_equal. lia.
  - assert (WD : wrap32 (n - f_wnext) = n - f_wnext) by (apply wrap32_id; lia). rewrite WD.
    set (d := if c <? n - f_wnext then c else n - f_wnext).
    assert (Ed : d = Z.min c (n - f_wnext)) by (subst d; destruct (Z.ltb_spec c (n - f_wnext)); lia).
    assert (WC2 : wrap32 (c - d) = c - d) by (apply wrap32_id; lia). rewrite WC2.
    destruct (Z.leb_spec c (n - f_wnext)) as [DN|MR].
    + (* one copy at wnext *)
      injection OUT as <- <- <-.
      assert (Ed' : d = c) by lia. rewrite Ed'. rewrite Z.sub_diag. cbn [Z.eqb negb].
      assert (WN2 : wrap32 (f_wnext + c) = f_wnext + c) by (apply wrap32_id; lia). rewrite WN2.
      cbn [is_wnext is_wsize is_whave iset_wnext iset_window].
      assert (WH2 : wrap32 (f_whave + c) = f_whave + c) by (apply wrap32_id; lia).
      exists (arr_blit f_window f_wnext (arr_of_list dc) 0 c).
      split.
      * destruct (f_wnext + c =? n); isred; destruct (f_whave <? n); rewrite ?WH2; reflexivity.
      * split; [rewrite arr_len_blit; exact AL|].
        split; [rewrite lblit_length; [exact LBS| lia]|].
        intros i Hi. rewrite arr_get_blit, INB by lia. rewrite nth_lblit by lia.
        destruct (Z.leb_spec f_wnext i) as [I1|I1]; destruct (Z.ltb_spec i (f_wnext + Z.max 0 c)) as [I2|I2]; cbn [andb].
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (to_bytes dc))%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ARR by lia. rewrite ND by lia. f_equal. lia.
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (to_bytes dc))%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           rewrite NB by lia. f_equal. lia.
        -- replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite NB by lia. f_equal. lia.
        -- lia.
    + (* the rest at 0 *)
      injection OUT as <- <- <-.
      assert (Ed' : d = n - f_wnext) by lia. rewrite Ed'.
      replace (c - (n - f_wnext) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      cbn [is_wnext is_wsize is_whave is_window iset_wnext iset_window iset_whave].
      set (B1 := arr_blit f_window f_wnext (arr_of_list dc) (c - c) (n - f_wnext)).
      exists (arr_blit B1 0 (arr_of_list dc) (c - (c - (n - f_wnext))) (c - (n - f_wnext))).
      split; [reflexivity|]. split; [unfold B1; rewrite !arr_len_blit; exact AL|].
      assert (L1 : length (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc)) = Z.to_nat (n - f_wnext)) by (rewrite length_firstn; lia).
      assert (L2 : length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)) = Z.to_nat (c - (n - f_wnext))) by (rewrite length_skipn; lia).
      assert (LB1 : length (lblit bs (Z.to_nat f_wnext) (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc))) = Z.to_nat n)
        by (rewrite lblit_length; lia).
      split; [rewrite lblit_length; lia|].
      assert (INB1 : forall j, 0 <= j < n -> arr_inb B1 j = true)
        by (intros j Hj; unfold arr_inb; subst B1; rewrite arr_len_blit, AL; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      intros i Hi. rewrite arr_get_blit, INB1 by lia. rewrite nth_lblit by lia.
      destruct (Z.ltb_spec i (c - (n - f_wnext))) as [J1|J1].
      * replace ((0 <=? i) && (i <? 0 + Z.max 0 (c - (n - f_wnext))) && true) with true
          by (symmetry; rewrite andb_true_r; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
        replace (Z.to_nat i <? 0)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
        replace (Z.to_nat i <? 0 + length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with true
          by (symmetry; apply Nat.ltb_lt; lia).
        rewrite ARR by lia. rewrite Nat.sub_0_r, nth_skipn, ND by lia. f_equal. lia.
      * replace ((0 <=? i) && (i <? 0 + Z.max 0 (c - (n - f_wnext))) && true) with false
          by (symmetry; rewrite andb_true_r; apply andb_false_intro2; apply Z.ltb_ge; lia).
        replace (Z.to_nat i <? 0)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
        replace (Z.to_nat i <? 0 + length (skipn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with false
          by (symmetry; apply Nat.ltb_ge; lia).
        subst B1. rewrite arr_get_blit, INB by lia. rewrite nth_lblit by lia.
        destruct (Z.leb_spec f_wnext i) as [I1|I1].
        -- replace (i <? f_wnext + Z.max 0 (n - f_wnext)) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
           replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
           replace (Z.to_nat i <? Z.to_nat f_wnext + length (firstn (Z.to_nat (n - f_wnext)) (to_bytes dc)))%nat with true
             by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ARR by lia. rewrite nth_firstn.
           replace (Z.to_nat i - Z.to_nat f_wnext <? Z.to_nat (n - f_wnext))%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite ND by lia. f_equal. lia.
        -- cbn [andb].
           replace (Z.to_nat i <? Z.to_nat f_wnext)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
           rewrite NB by lia. f_equal. lia.
Qed.
