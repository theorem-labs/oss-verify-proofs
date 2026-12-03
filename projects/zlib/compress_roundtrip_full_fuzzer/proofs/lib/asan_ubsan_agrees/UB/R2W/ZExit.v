(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of            (md5                                 ), pc-inflate           , I4a; module paths only *)
(* g-residue            (I4a, pc-inflate's        split): exit_T stated as UB.R2W.ZTW.T_exitw; the D / wbits edits above it
   are pc-inflate's (hand-over md5         ). *)
(** * R2.ZExit — Z1 piece (3b): the call exit, its RelH branch (       ,           ;           Z1 split, pc-inflate's
             exit_rel with amendment 3 (JR = the window clause) and its        typo fix)

    [exit_relH]: pc-inflate's T_exit's RelH conjunct and its JR conjunct (the pre-accounting call, out - left = b).
    [exit_relHC]: its RelHC conjunct (out = left), at pc-inflate's        /        RelHC (no window clauses).
    [exit_T]: T_exit, word for word ZS2n          l.47-64 with NF unfolded. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrav.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZExitWin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZExitC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTW.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac uwc := unfold uw_core; cbv zeta; repeat (match goal with |- context [if ?b then _ else _] => destruct b end);
  reflexivity.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma uw_core_hold : forall s src e c, is_hold (uw_core s src e c) = is_hold s. Proof. intros. uwc. Qed.
Lemma uw_core_bits : forall s src e c, is_bits (uw_core s src e c) = is_bits s. Proof. intros. uwc. Qed.
Lemma uw_core_check : forall s src e c, is_check (uw_core s src e c) = is_check s. Proof. intros. uwc. Qed.
Lemma uw_core_total : forall s src e c, is_total (uw_core s src e c) = is_total s. Proof. intros. uwc. Qed.
Lemma uw_core_blk : forall s src e c, is_window_blk (uw_core s src e c) = is_window_blk s. Proof. intros. uwc. Qed.

(** the window facts exit_core takes, for the three ways the exit treats the window *)
Definition WINF (D : Z) (s' su : inflate_state) (src : arr) (b : Z) : Prop :=
  is_whave su = Z.min (is_wsize su) (is_whave s' + b)
  /\ (forall d, 1 <= d <= is_whave su -> winbyte su d = if d <=? b then arr_get src (b - d) else winbyte s' (d - b))
  /\ (D <= is_wsize su \/ (b = 0 /\ is_whave s' <= is_wsize su)).

(** 2^wbits as the allocation size (R2W, I4a: any wbits up to 15). *)
Lemma shl32_1_w : forall w, 0 <= w <= 15 -> shl32 1 w = 2 ^ w.
Proof.
  intros w Hw. unfold shl32, wrap32. rewrite Z.shiftl_1_l.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

Lemma pow_w_range : forall w, 0 <= w <= 15 -> 0 < 2 ^ w <= 32768.
Proof.
  intros w Hw. split; [apply Z.pow_pos_nonneg; lia|]. change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia.
Qed.

(** an existing window of WS bytes (WS = 2^wbits, at most 2^15) *)
Lemma winf_live : forall D WS s' t src b, D <= WS -> 0 < WS <= 32768 ->
  is_wsize t = WS -> arr_len (is_window t) = WS -> 0 <= is_wnext t <= WS -> 0 <= is_whave t <= WS ->
  (is_whave t < WS -> is_wnext t = is_whave t) -> 0 <= b < 2 ^ 64 ->
  is_whave t = is_whave s' -> (forall d, winbyte t d = winbyte s' d) ->
  WINF D s' (uw_core t src b b) src b.
Proof.
  intros D WS s' t src b HD HWS H1 H2 H3 H4 H5 Hb Ewh Ewb.
  destruct (uw_core_win t src b) as (A & B & C); try lia.
  unfold WINF. rewrite A, B, H1, Ewh. split; [reflexivity|]. split; [|left; lia].
  intros d Hd. rewrite (C d) by (rewrite B, H1, Ewh; lia). rewrite Ewb. reflexivity.
Qed.

(** a window not used yet ([wsize = 0], so whave = 0): uw_core first sets wsize = 2^wbits *)
Lemma winf_init : forall D s' t src b,
  is_wsize t = 0 -> 0 <= is_wbits t <= 15 -> D <= 2 ^ is_wbits t -> arr_len (is_window t) = 2 ^ is_wbits t ->
  0 <= b < 2 ^ 64 -> is_whave s' = 0 ->
  WINF D s' (uw_core t src b b) src b.
Proof.
  intros D s' t src b H0 H15 HD Hl Hb Hw.
  pose proof (pow_w_range _ H15) as PW.
  rewrite uw_core_init by first [ exact H0 | rewrite shl32_1_w by exact H15; lia ].
  rewrite shl32_1_w by exact H15.
  set (t0 := iset_whave (iset_wnext (iset_wsize t (2 ^ is_wbits t)) 0) 0).
  destruct (uw_core_win t0 src b) as (A & B & C); subst t0; cbn [is_wsize is_wnext is_whave is_window iset_whave
    iset_wnext iset_wsize] in *; try lia.
  unfold WINF. rewrite A, B, Hw. split; [reflexivity|]. split; [|left; lia].
  intros d Hd. rewrite (C d) by (rewrite B; lia). replace (d <=? b) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

(** a trip at BAD leaves with ret Z_DATA_ERROR *)
Lemma disp_bad_leave : forall w w1, is_mode (w_s w) = BAD -> dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 ->
  ir_ret (w_r w1) = Z_DATA_ERROR.
Proof.
  intros w w1 HM E. unfold dispatch in E. cbv [abind gs] in E. cbv zeta in E. rewrite HM in E. cbn in E.
  injection E as <-. reflexivity.
Qed.

Lemma exit_core' : forall (D : Z) (s' : inflate_state) (c' : icall) (r' : iregs) (cw : icall) (sw : inflate_state)
    (rw : iregs) (su s1 : inflate_state) (zr : ZRet) (Lw : list Z) (zc1 : ZCall) (dI dO NIb NOb : Z),
  ir_out r' - ir_left r' = ir_put r' -> ir_ret r' = Z_OK ->
  0 <= ir_next r' -> 0 <= ir_put r' -> 0 <= ir_have r' -> 0 <= ir_left r' -> 0 <= dI -> 0 <= dO ->
  ir_next r' + ir_have r' + dI = NIb -> ir_put r' + ir_left r' + dO = NOb -> ir_in r' + dI = NIb ->
  NIb < rt_bud -> NOb < 2 ^ 64 ->
  ic_input cw = arr_of_list Lw -> zlength Lw = NIb ->
  zc_input zc1 = skipn (Z.to_nat (ir_next r')) Lw -> zc_avail_out zc1 = arr_len (ic_outbuf cw) - ir_put r' ->
  arr_len (ic_outbuf cw) = NOb -> zc_strm zc1 = zr_strm zr ->
  (forall i, ir_put r' <= i -> arr_get (ic_outbuf cw) i = 0) ->
  (forall i, arr_get (ic_outbuf cw) i = arr_get (ic_outbuf c') i) ->
  PF s' su -> is_hold su = ir_hold r' -> is_bits su = ir_bits r' -> is_check su = is_check s' ->
  is_total su = is_total s' -> WINF D s' su (ic_outbuf c') (ir_put r') ->
  leave_tail Z_NO_FLUSH su (w_c (RESTORE (mkW s' c' r'))) r' = (s1, zr) ->
  let P := partner dI dO (mkW sw cw rw) (mkW s' c' r') in
  let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
  RelH (ir_next r') (ir_put r') (call_start s1 zc1) P1 /\ JR D (ir_next r') (ir_put r') (call_start s1 zc1) P1.
Proof.
  intros D s' c' r' cw sw rw su s1 zr Lw zc1 dI dO NIb NOb H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
    H18 H19 H20 H21 H22 H23 H24 H25 H26 (W1 & W2 & W3) HL.
  exact (exit_core D s' c' r' cw sw rw su s1 zr Lw zc1 dI dO NIb NOb H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
    H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 W1 W2 W3 HL).
Qed.

(** (3b), the RelH branch with JR: T_exit's first and third conjuncts. *)
Theorem exit_relH : forall D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
  0 <= NOb < 2 ^ 64 -> 0 <= NIb < rt_bud ->
  More dI dO Vm W -> pinv NIs NOs WNs TOTs Vm -> pinv NIb NOb WNb TOTb W ->
  dispatch ivar_slow Z_NO_FLUSH Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  is_mode (w_s V') <> DICTID -> is_mode (w_s V') <> DICT -> 0 <= is_wbits (w_s V') <= 15 ->
  D <= 2 ^ is_wbits (w_s V') ->
  inf_leave_p ans Z_NO_FLUSH V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
  ic_input (w_c W) = arr_of_list Lw ->
  zc_input zc1 = skipn (Z.to_nat (ir_next (w_r V'))) Lw ->
  zc_avail_out zc1 = arr_len (ic_outbuf (w_c W)) - ir_put (w_r V') ->
  zc_strm zc1 = zr_strm zr ->
  Z0 W ->
  let a := ir_next (w_r V') in let b := ir_put (w_r V') in
  let y1 := call_start s1 zc1 in
  let P := partner dI dO W V' in
  let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
  ir_out (w_r V') - ir_left (w_r V') = b -> RelH a b y1 P1 /\ JR D a b y1 P1.
Proof.
  intros D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1 HOb HIb M PV PW E Hret ND1 ND2 H15
    HD HL HM1 HLw Hzi Hzo Hzs Z0W a b y1 P P1 Hacc.
  (* the leave's facts *)
  pose proof PV as PV0. destruct PV0 as ((HIs & HOs) & _ & _ & XIV0 & _).
  assert (AP : apost NIs NOs WNs TOTs Vm (dispatch ivar_slow Z_NO_FLUSH Vm)).
  { edestruct dispatch_ok as [_ X]; [ .. | exact X ]; eassumption. }
  rewrite E in AP. cbn [apost] in AP. destruct AP as (LR' & SI' & BI' & CK' & WX').
  destruct (PT_dispatch _ _ _ _ _ PV V' E) as (_ & MM & _).
  assert (MB : is_mode (w_s V') <> BAD).
  { unfold xinv in XIV0. cbv zeta in XIV0. destruct XIV0 as ([RV0|MV0] & _).
    - destruct (RET_dispatch_q _ _ E RV0) as [(_ & _ & X)|[(_ & R)|(_ & R)]]; [exact X | | ];
        rewrite Hret in R; discriminate R.
    - rewrite (disp_bad_leave _ _ MV0 E) in Hret. discriminate Hret. }
  pose proof PV as PV1. destruct PV1 as (_ & LRV1 & _).
  destruct Vm as [sv cv rv]. apply LRNGq_iff in LRV1. destruct LRV1 as (SRV & _ & RRV & _ & _).
  assert (HlenV : 0 <= is_length sv).
  { destruct SRV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LEN & _). lia. }
  destruct RRV as (_ & HhV & _ & _ & HlV & _).
  destruct (OF_dispatch (mkW sv cv rv) HhV HlV HlenV) as [_ OL]. destruct (OL V' E) as [Ept Eob].
  destruct W as [sw cw rw], V' as [s' c' r']. cbn [w_s w_c w_r] in *.
  more_open M. cbn [w_s w_c w_r] in *.
  destruct PV as (_ & LRV & _). destruct PW as (_ & LRW & _).
  apply LRNGq_iff in LRV, LRW, LR'.
  destruct LRV as (_ & _ & RV & _ & _). destruct LRW as (_ & CW & RW & _ & _).
  destruct LR' as (S' & C' & R' & W' & _).
  destruct RV as (RV1 & RV2 & RV3 & RV4 & RV5 & RV6 & _).
  destruct RW as (RW1 & RW2 & RW3 & RW4 & RW5 & RW6 & _).
  destruct R' as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & _).
  destruct CW as (CW1 & CW2 & _).
  destruct C' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CT & _).
  destruct S' as (SM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & _ & _ & _ & _ & _ & _ & S34 & _).
  destruct SI' as ((WH1 & WH2) & (WN1 & WN2) & _).
  destruct W' as (WW1 & WW2 & WW3 & WW4).
  assert (EI : NIb = NIs + dI) by (clear - rtbud_ge__ RV3 RW3 Hnx Hhv; lia).
  assert (EO : NOb = NOs + dO) by (clear - rtbud_ge__ RV6 RW6 Hpt Hlf; lia).
  (* the premises exit_core' shares across the three window cases *)
  assert (A1 : ir_next r' + ir_have r' + dI = NIb) by (clear - rtbud_ge__ N3 EI; lia).
  assert (A2 : ir_put r' + ir_left r' + dO = NOb) by (clear - rtbud_ge__ N6 EO; lia).
  assert (A3 : ir_in r' + dI = NIb) by (clear - rtbud_ge__ N7 EI; lia).
  assert (A4 : zlength Lw = NIb) by (rewrite <- arr_len_of_list, <- HLw; exact CW1).
  assert (A5 : forall i, ir_put r' <= i -> arr_get (ic_outbuf cw) i = 0).
  { intros i Hi. apply Z0W. cbn [w_r w_c]. rewrite Hpt, <- Ept. exact Hi. }
  assert (A6 : forall i, arr_get (ic_outbuf cw) i = arr_get (ic_outbuf c') i) by (intros i; rewrite Eob; apply Hob).
  assert (A7 : 0 <= ic_total_out c') by (clear - rtbud_ge__ CT; lia).
  assert (Mlt : is_mode s' < BAD) by (unfold BAD, MEM in *; clear - rtbud_ge__ MM MB; lia).
  (* the exit's window cases *)
  unfold inf_leave_p in HL. cbv zeta in HL. unfold RESTORE in HL. cbv zeta in HL.
  cbn [w_s w_c w_r is_wsize is_mode is_window_blk iset_bits iset_hold ic_avail_out ic_outbuf ic_next_out
    icset_avail_in icset_next_in icset_avail_out icset_next_out ir_out ir_left ir_put] in HL.
  unfold leave_need in HL.
  cbn [is_wsize is_mode iset_bits iset_hold ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out]
    in HL.
  replace (is_mode s' <? BAD) with true in HL by (symmetry; apply Z.ltb_lt; exact Mlt).
  replace (Z_NO_FLUSH =? Z_FINISH) with false in HL by reflexivity.
  rewrite ?(wrap32_id (ir_out r' - ir_left r')) in HL by (clear - rtbud_ge__ Hacc N4 N5 N6 HOs; lia).
  rewrite Hacc in HL. cbn [negb andb orb] in HL. rewrite ?andb_true_r, ?orb_true_r in HL.
  assert (Hb32 : 0 <= ir_put r' < 2 ^ 64) by (clear - rtbud_ge__ N4 N6 N5 HOs; lia).
  assert (Hbig : NIb < rt_bud /\ NOb < 2 ^ 64) by (clear - rtbud_ge__ HIb HOb; lia). destruct Hbig as (HNI & HNO).
  pose proof (pow_w_range _ H15) as PW15.
  pose proof (restore_PF (mkW s' c' r')) as PFR. cbn [w_s RESTORE] in PFR. cbv zeta in PFR. cbn [w_s] in PFR.
  revert HL.
  destruct (Z.eqb_spec (is_wsize s') 0) as [Ews|Ews]; destruct (Z.eqb_spec (ir_out r') (ir_left r')) as [Eol|Eol];
    cbn [negb orb andb]; intros HL.
  - (* no window, no output: the window is not touched *)
    cbv beta iota zeta in HL. injection HL as HL _.
    assert (Hb0 : ir_put r' = 0) by (clear - rtbud_ge__ Hacc Eol; lia).
    assert (Wh0 : is_whave s' = 0) by (clear - rtbud_ge__ WH1 WH2 Ews; lia).
    refine (exit_core' D s' c' r' cw sw rw _ s1 zr Lw zc1 dI dO NIb NOb Hacc Hret N1 N4 N2 N5 HdI HdO A1 A2 A3 HNI HNO
      HLw A4 Hzi Hzo CW2 Hzs A5 A6 PFR eq_refl eq_refl eq_refl eq_refl _ HL).
    unfold WINF. cbn [is_whave is_wsize iset_bits iset_hold]. rewrite Hb0, Wh0, Ews.
    split; [reflexivity|]. split; [intros d Hd; exfalso; clear - rtbud_ge__ Hd; lia | right; split; [reflexivity | lia]].
  - (* no window yet, some output: allocate (or take the granted block), then copy *)
    assert (Wh0 : is_whave s' = 0) by (clear - rtbud_ge__ WH1 WH2 Ews; lia).
    destruct (is_window_blk s') as [bk|] eqn:Eblk.
    + cbv beta iota zeta in HL. injection HL as HL _.
      assert (WNs32 : WNs = 2 ^ is_wbits s').
      { destruct WW2 as [X|X]; [exfalso; apply WW3 in X; congruence | exact X]. }
      refine (exit_core' D s' c' r' cw sw rw _ s1 zr Lw zc1 dI dO NIb NOb Hacc Hret N1 N4 N2 N5 HdI HdO A1 A2 A3 HNI HNO
        HLw A4 Hzi Hzo CW2 Hzs A5 A6 (PF_trans _ _ _ PFR (uw_core_PF _ _ _ _)) _ _ _ _ _ HL);
        [ rewrite uw_core_hold; reflexivity | rewrite uw_core_bits; reflexivity | rewrite uw_core_check; reflexivity
        | rewrite uw_core_total; reflexivity | ].
      apply (winf_init D); cbn [is_wsize is_wbits is_window iset_bits iset_hold]; [exact Ews | exact H15 | exact HD | | exact Hb32
        | exact Wh0].
      rewrite WW1. exact WNs32.
    + destruct ans as [[bb g]|].
      * cbv beta iota zeta in HL. injection HL as HL _.
        refine (exit_core' D s' c' r' cw sw rw _ s1 zr Lw zc1 dI dO NIb NOb Hacc Hret N1 N4 N2 N5 HdI HdO A1 A2 A3 HNI
          HNO HLw A4 Hzi Hzo CW2 Hzs A5 A6
          (PF_trans _ _ _ (PF_trans _ _ _ PFR (uw_fresh_PF _ _ _)) (uw_core_PF _ _ _ _)) _ _ _ _ _ HL);
          [ rewrite uw_core_hold; reflexivity | rewrite uw_core_bits; reflexivity | rewrite uw_core_check; reflexivity
          | rewrite uw_core_total; reflexivity | ].
        apply (winf_init D); unfold uw_fresh; cbn [is_wsize is_wbits is_window iset_bits iset_hold iset_window
          iset_window_blk]; [exact Ews | exact H15 | exact HD | | exact Hb32 | exact Wh0].
        unfold iarr_u8_of. rewrite arr_len_init. exact (shl32_1_w _ H15).
      * cbv beta iota zeta in HL. injection HL as HS1 _ _. exfalso. apply HM1. rewrite <- HS1. reflexivity.
  - (* a live window: copy (b may be 0) *)
    destruct (is_window_blk s') as [bk|] eqn:Eblk.
    + cbv beta iota zeta in HL. injection HL as HL _.
      assert (WNs32 : is_wsize s' = 2 ^ is_wbits s' /\ WNs = 2 ^ is_wbits s').
      { destruct WW4 as [X|X]; [contradiction|]. destruct WW2 as [Y|Y]; [exfalso; apply Ews; rewrite X, Y; reflexivity|].
        rewrite X, Y. split; reflexivity. }
      destruct WNs32 as (Ws32 & WNs32).
      refine (exit_core' D s' c' r' cw sw rw _ s1 zr Lw zc1 dI dO NIb NOb Hacc Hret N1 N4 N2 N5 HdI HdO A1 A2 A3 HNI HNO
        HLw A4 Hzi Hzo CW2 Hzs A5 A6 (PF_trans _ _ _ PFR (uw_core_PF _ _ _ _)) _ _ _ _ _ HL);
        [ rewrite uw_core_hold; reflexivity | rewrite uw_core_bits; reflexivity | rewrite uw_core_check; reflexivity
        | rewrite uw_core_total; reflexivity | ].
      apply (winf_live D (2 ^ is_wbits s')); cbn [is_wsize is_wnext is_whave is_window iset_bits iset_hold];
        try reflexivity;
        [ exact HD | exact PW15 | exact Ws32 | rewrite WW1; exact WNs32 | clear - rtbud_ge__ WN1 WN2 Ws32; lia
        | clear - rtbud_ge__ WH1 WH2 Ws32; lia
        | intros X; apply S34; [rewrite Ws32; lia | rewrite Ws32; exact X] | exact Hb32 ].
    + exfalso. destruct WW4 as [X|X]; [contradiction|]. apply Ews. rewrite X. apply WW3. reflexivity.
  - (* a live window, output *)
    destruct (is_window_blk s') as [bk|] eqn:Eblk.
    + cbv beta iota zeta in HL. injection HL as HL _.
      assert (WNs32 : is_wsize s' = 2 ^ is_wbits s' /\ WNs = 2 ^ is_wbits s').
      { destruct WW4 as [X|X]; [contradiction|]. destruct WW2 as [Y|Y]; [exfalso; apply Ews; rewrite X, Y; reflexivity|].
        rewrite X, Y. split; reflexivity. }
      destruct WNs32 as (Ws32 & WNs32).
      refine (exit_core' D s' c' r' cw sw rw _ s1 zr Lw zc1 dI dO NIb NOb Hacc Hret N1 N4 N2 N5 HdI HdO A1 A2 A3 HNI HNO
        HLw A4 Hzi Hzo CW2 Hzs A5 A6 (PF_trans _ _ _ PFR (uw_core_PF _ _ _ _)) _ _ _ _ _ HL);
        [ rewrite uw_core_hold; reflexivity | rewrite uw_core_bits; reflexivity | rewrite uw_core_check; reflexivity
        | rewrite uw_core_total; reflexivity | ].
      apply (winf_live D (2 ^ is_wbits s')); cbn [is_wsize is_wnext is_whave is_window iset_bits iset_hold];
        try reflexivity;
        [ exact HD | exact PW15 | exact Ws32 | rewrite WW1; exact WNs32 | clear - rtbud_ge__ WN1 WN2 Ws32; lia
        | clear - rtbud_ge__ WH1 WH2 Ws32; lia
        | intros X; apply S34; [rewrite Ws32; lia | rewrite Ws32; exact X] | exact Hb32 ].
    + exfalso. destruct WW4 as [X|X]; [contradiction|]. apply Ews. rewrite X. apply WW3. reflexivity.
Qed.

(** (3b), the RelHC branch: T_exit's second conjunct.  The call's output was already accounted (out = left): the
    exit copies 0 bytes (and updates nothing at all when no window exists), so the next call starts from the
    partner's state with check / total unchanged and total_out unchanged mod 2^64. *)
Theorem exit_relHC : forall D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
  0 <= NOb < 2 ^ 64 -> 0 <= NIb < rt_bud ->
  More dI dO Vm W -> pinv NIs NOs WNs TOTs Vm -> pinv NIb NOb WNb TOTb W ->
  dispatch ivar_slow Z_NO_FLUSH Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  is_mode (w_s V') <> DICTID -> is_mode (w_s V') <> DICT -> 0 <= is_wbits (w_s V') <= 15 ->
  D <= 2 ^ is_wbits (w_s V') ->
  inf_leave_p ans Z_NO_FLUSH V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
  ic_input (w_c W) = arr_of_list Lw ->
  zc_input zc1 = skipn (Z.to_nat (ir_next (w_r V'))) Lw ->
  zc_avail_out zc1 = arr_len (ic_outbuf (w_c W)) - ir_put (w_r V') ->
  zc_strm zc1 = zr_strm zr ->
  Z0 W ->
  let a := ir_next (w_r V') in let b := ir_put (w_r V') in
  let y1 := call_start s1 zc1 in
  let P := partner dI dO W V' in
  let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
  ir_out (w_r V') = ir_left (w_r V') -> RelHC a b y1 P1.
Proof.
  intros D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1 HOb HIb M PV PW E Hret ND1 ND2 H15 HD
    HL HM1 HLw Hzi Hzo Hzs Z0W a b y1 P P1 Hol0.
  (* the leave's facts (as in exit_relH) *)
  pose proof PV as PV0. destruct PV0 as ((HIs & HOs) & _ & _ & XIV0 & _).
  assert (AP : apost NIs NOs WNs TOTs Vm (dispatch ivar_slow Z_NO_FLUSH Vm)).
  { edestruct dispatch_ok as [_ X]; [ .. | exact X ]; eassumption. }
  rewrite E in AP. cbn [apost] in AP. destruct AP as (LR' & SI' & BI' & CK' & WX').
  destruct (PT_dispatch _ _ _ _ _ PV V' E) as (_ & MM & _).
  assert (MB : is_mode (w_s V') <> BAD).
  { unfold xinv in XIV0. cbv zeta in XIV0. destruct XIV0 as ([RV0|MV0] & _).
    - destruct (RET_dispatch_q _ _ E RV0) as [(_ & _ & X)|[(_ & R)|(_ & R)]]; [exact X | | ];
        rewrite Hret in R; discriminate R.
    - rewrite (disp_bad_leave _ _ MV0 E) in Hret. discriminate Hret. }
  pose proof PV as PV1. destruct PV1 as (_ & LRV1 & _).
  destruct Vm as [sv cv rv]. apply LRNGq_iff in LRV1. destruct LRV1 as (SRV & _ & RRV & _ & _).
  assert (HlenV : 0 <= is_length sv).
  { destruct SRV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LEN & _). lia. }
  destruct RRV as (_ & HhV & _ & _ & HlV & _).
  destruct (OF_dispatch (mkW sv cv rv) HhV HlV HlenV) as [_ OL]. destruct (OL V' E) as [Ept Eob].
  destruct W as [sw cw rw], V' as [s' c' r']. cbn [w_s w_c w_r] in *.
  more_open M. cbn [w_s w_c w_r] in *.
  destruct PV as (_ & LRV & _). destruct PW as (_ & LRW & _).
  apply LRNGq_iff in LRV, LRW, LR'.
  destruct LRV as (_ & _ & RV & _ & _). destruct LRW as (_ & CW & RW & _ & _).
  destruct LR' as (S' & C' & R' & W' & _).
  destruct RV as (RV1 & RV2 & RV3 & RV4 & RV5 & RV6 & _).
  destruct RW as (RW1 & RW2 & RW3 & RW4 & RW5 & RW6 & _).
  destruct R' as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & _).
  destruct CW as (CW1 & CW2 & _).
  destruct S' as (SM & _ & _ & _ & _ & _ & _ & STt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & _ & _ & _ & _ & _ & _ & S34 & _).
  destruct W' as (WW1 & WW2 & WW3 & WW4).
  assert (EI : NIb = NIs + dI) by (clear - rtbud_ge__ RV3 RW3 Hnx Hhv; lia).
  assert (EO : NOb = NOs + dO) by (clear - rtbud_ge__ RV6 RW6 Hpt Hlf; lia).
  assert (A1 : ir_next r' + ir_have r' + dI = NIb) by (clear - rtbud_ge__ N3 EI; lia).
  assert (A2 : ir_put r' + ir_left r' + dO = NOb) by (clear - rtbud_ge__ N6 EO; lia).
  assert (A3 : ir_in r' + dI = NIb) by (clear - rtbud_ge__ N7 EI; lia).
  assert (A4 : zlength Lw = NIb) by (rewrite <- arr_len_of_list, <- HLw; exact CW1).
  assert (A5 : forall i, ir_put r' <= i -> arr_get (ic_outbuf cw) i = 0).
  { intros i Hi. apply Z0W. cbn [w_r w_c]. rewrite Hpt, <- Ept. exact Hi. }
  assert (Mlt : is_mode s' < BAD) by (unfold BAD, MEM in *; clear - rtbud_ge__ MM MB; lia).
  (* the exit: the copy is 0 bytes *)
  unfold inf_leave_p in HL. cbv zeta in HL. unfold RESTORE in HL. cbv zeta in HL.
  cbn [w_s w_c w_r is_wsize is_mode is_window_blk iset_bits iset_hold ic_avail_out ic_outbuf ic_next_out
    icset_avail_in icset_next_in icset_avail_out icset_next_out ir_out ir_left ir_put] in HL.
  unfold leave_need in HL.
  cbn [is_wsize is_mode iset_bits iset_hold ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out]
    in HL.
  replace (is_mode s' <? BAD) with true in HL by (symmetry; apply Z.ltb_lt; exact Mlt).
  replace (Z_NO_FLUSH =? Z_FINISH) with false in HL by reflexivity.
  replace ((ir_out r' - ir_left r')) with 0 in HL by (rewrite Hol0, Z.sub_diag; reflexivity).
  replace (ir_out r' =? ir_left r') with true in HL by (symmetry; apply Z.eqb_eq; exact Hol0).
  cbn [negb andb orb] in HL. rewrite ?andb_true_r, ?orb_true_r, ?orb_false_r, ?andb_false_r in HL.
  assert (Hbig : NIb < rt_bud /\ NOb < 2 ^ 64) by (clear - rtbud_ge__ HIb HOb; lia). destruct Hbig as (HNI & HNO).
  pose proof (restore_PF (mkW s' c' r')) as PFR. cbn [w_s RESTORE] in PFR. cbv zeta in PFR. cbn [w_s] in PFR.
  revert HL.
  destruct (Z.eqb_spec (is_wsize s') 0) as [Ews|Ews]; cbn [negb orb andb]; intros HL.
  - (* no window: nothing is updated *)
    cbv beta iota zeta in HL. injection HL as HL _.
    exact (exit_coreHC s' c' r' cw sw rw _ s1 zr Lw zc1 dI dO NIb NOb Hol0 Hret N1 N4 N2 N5 HdI HdO A1 A2 A3 HNI HNO
      HLw A4 Hzi Hzo CW2 Hzs A5 STt PFR eq_refl eq_refl eq_refl eq_refl HL).
  - (* a live window: the copy step with 0 bytes *)
    destruct (is_window_blk s') as [bk|] eqn:Eblk.
    + cbv beta iota zeta in HL. injection HL as HL _.
      refine (exit_coreHC s' c' r' cw sw rw _ s1 zr Lw zc1 dI dO NIb NOb Hol0 Hret N1 N4 N2 N5 HdI HdO A1 A2 A3 HNI HNO
        HLw A4 Hzi Hzo CW2 Hzs A5 STt (PF_trans _ _ _ PFR (uw_core_PF _ _ _ _)) _ _ _ _ HL);
        [ rewrite uw_core_hold; reflexivity | rewrite uw_core_bits; reflexivity | rewrite uw_core_check; reflexivity
        | rewrite uw_core_total; reflexivity ].
    + exfalso. destruct WW4 as [X|X]; [contradiction|]. apply Ews. rewrite X. apply WW3. reflexivity.
Qed.

(** pc-inflate's T_exitw (R2W/ZTW, I4a        split), stated as the target itself (g-residue). *)
Theorem exit_T : UB.R2W.ZTW.T_exitw.
Proof.
  unfold UB.R2W.ZTW.T_exitw.
  (* unfold has zeta-reduced the statement's lets, so a / b / y1 / P / P1 are not introduced *)
  intros D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 HD
    H11 H12 H13 H14 H15 H16 H17.
  split; [| split].
  - intros Hacc.
    exact (proj1 (exit_relH D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1 H1 H2 H3 H4 H5 H6
      H7 H8 H9 H10 HD H11 H12 H13 H14 H15 H16 H17 Hacc)).
  - intros Hol.
    exact (exit_relHC D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1 H1 H2 H3 H4 H5 H6 H7 H8
      H9 H10 HD H11 H12 H13 H14 H15 H16 H17 Hol).
  - intros Hacc.
    exact (proj2 (exit_relH D NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1 H1 H2 H3 H4 H5 H6
      H7 H8 H9 H10 HD H11 H12 H13 H14 H15 H16 H17 Hacc)).
Qed.

End RtBudS.
