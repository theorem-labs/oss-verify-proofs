(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZExitC — Z1 piece (3b), the exit's core: the call exit relates the next big call to the partner (       ,
                ;           Z1 split, pc-inflate's        spec with amendment 3 (JR = the window clause))

    [exit_core]: the exit's arithmetic, from the window-updated state [su] (wsize / whave / bytes as [uw_core_win]
    gives them) through leave_tail and call_start, field by field into RelH and JR.
    [exit_coreHC] (              , pc-inflate's        /        RelHC): the same exit when the call's output was
    already accounted (out = left, after CHECK): nothing is copied or checked, total / tout gain 0, into RelHC.
    RelH's tout is pc-inflate's wrap64 form (ZHist 32e6cbaf), so no range premise on total_out is left. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZExitWin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma nth_skipn_z : forall (l : list Z) k n, nth n (skipn k l) 0 = nth (k + n) l 0.
Proof.
  induction l as [|x l IH]; intros [|k] n; cbn [skipn]; [destruct n; reflexivity | destruct n; reflexivity
    | reflexivity | apply IH].
Qed.

Lemma length_skipn_z : forall (l : list Z) k, length (skipn k l) = (length l - k)%nat.
Proof. induction l as [|x l IH]; intros [|k]; cbn; [reflexivity | reflexivity | reflexivity | apply IH]. Qed.

Lemma zlength_skipn_z : forall (l : list Z) n, 0 <= n <= zlength l -> zlength (skipn (Z.to_nat n) l) = zlength l - n.
Proof. intros l n Hn. unfold zlength in *. rewrite length_skipn_z. lia. Qed.

Lemma arr_get_of_list : forall l j, 0 <= j < zlength l -> arr_get (arr_of_list l) j = nth (Z.to_nat j) l 0.
Proof.
  intros l j Hj. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 j 0). unfold arr_inb.
  rewrite arr_len_make. replace ((0 <=? j) && (j <? 0 + zlength l) && ((0 <=? j) && (j <? zlength l))) with true.
  - f_equal. lia.
  - symmetry. repeat rewrite andb_true_iff. rewrite !Z.leb_le, !Z.ltb_lt. lia.
Qed.

Lemma UPDATE_CHECK_bytes_flags : forall s t, is_flags s = is_flags t -> UPDATE_CHECK_bytes s = UPDATE_CHECK_bytes t.
Proof. intros s t H. unfold UPDATE_CHECK_bytes. rewrite H. reflexivity. Qed.

Lemma winbyte_mode : forall s m d, winbyte (iset_mode s m) d = winbyte s d.
Proof. intros s m d. reflexivity. Qed.

End RtBudS.
Local Ltac sred := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
       is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
       is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
       is_self_blk iset_mode iset_window iset_wnext iset_whave iset_wsize iset_window_blk iset_total iset_check iset_hold
       iset_bits
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type
       ic_msg icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in
       icset_total_out icset_adler icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret
       w_s w_c w_r wset_s wset_c wset_r zc_input zc_avail_out zc_strm zr_strm zs_total_in zs_total_out zs_adler
       zs_data_type zs_msg zstrm_of_icall zret_of_icall fst snd negb andb orb] in *.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arr_slice_ext_all : forall (a a' : arr) ofs n, (forall i, arr_get a' i = arr_get a i) ->
  arr_slice a' ofs n = arr_slice a ofs n.
Proof.
  intros a a' ofs n H. unfold arr_slice. generalize (Z.to_nat n) as k. intros k. revert ofs.
  induction k as [|k IH]; intros ofs; cbn [arr_slice_nat]; [reflexivity|]. rewrite H, IH. reflexivity.
Qed.

Lemma UPDATE_CHECK_bytes_eq : forall s t c1 c2 l1 l2, is_flags s = is_flags t -> c1 = c2 -> l1 = l2 ->
  UPDATE_CHECK_bytes s c1 l1 = UPDATE_CHECK_bytes t c2 l2.
Proof. intros s t c1 c2 l1 l2 H <- <-. unfold UPDATE_CHECK_bytes. rewrite H. reflexivity. Qed.

End RtBudS.
Local Ltac relh_fields sv su rv Ec PFu Hzi Hzo Hzs HLw HLl Hol Z0W Hob Hwh Hwin Hho Hbi Hck Htt Hret Ha Fu :=
  constructor; sred;
  [ (* rh_s *) unfold patch; unfold PF, patch in PFu; destruct sv, su; sred; injection PFu; intros; subst;
      reflexivity
  | (* rh_next *) lia
  | (* rh_have *) rewrite Hzi, zlength_skipn_z by lia; lia
  | (* rh_put *) lia
  | (* rh_left *) rewrite Hzo; lia
  | (* rh_hold *) exact Hho
  | (* rh_bits *) exact Hbi
  | (* rh_in *) rewrite Hzi, zlength_skipn_z by lia; lia
  | (* rh_out *) rewrite Hzo; lia
  | (* rh_ret *) symmetry; exact Hret
  | (* rh_input *) let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; rewrite Hzi in Hi |- *;
      rewrite zlength_skipn_z in Hi by lia; rewrite HLw;
      rewrite !arr_get_of_list by (rewrite ?zlength_skipn_z by lia; lia);
      rewrite nth_skipn_z; f_equal; lia
  | (* rh_outbuf *) let j := fresh "j" in let Hj := fresh "Hj" in intros j Hj; rewrite arr_get_make; symmetry;
      apply Z0W; lia
  | (* rh_olen *) rewrite arr_len_make; exact Hzo
  | (* rh_msg *) reflexivity
  | (* rh_whave *) exact Hwh
  | (* rh_win *) let d := fresh "d" in let Hd := fresh "Hd" in intros d Hd; rewrite ?winbyte_mode;
      unfold winbyte at 1; sred; fold (winbyte su d); rewrite (Hwin d Hd); unfold hbyte; sred;
      rewrite ?winbyte_mode; destruct (d <=? ir_put rv); [symmetry; apply Hob | reflexivity]
  | (* rh_check *) rewrite Ec;
      first [ exact Hck
            | (apply UPDATE_CHECK_bytes_eq; [ sred; exact Fu | exact Hck |
               replace (ir_put rv - ir_put rv) with 0 by lia; apply arr_slice_ext_all; intros; symmetry; apply Hob ]) ]
  | (* rh_total *) rewrite Htt; reflexivity
  | (* rh_tout *) reflexivity
  | (* rh_a *) exact Ha
  | (* rh_b *) lia
  | (* rh_nh *) rewrite Hzi, zlength_skipn_z by lia; rewrite Hzo; lia ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** The exit from the window-updated state [su] (RESTORE's state at the leave, then updatewindow). *)
Lemma exit_core : forall (D : Z) (s' : inflate_state) (c' : icall) (r' : iregs) (cw : icall) (sw : inflate_state)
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
  is_total su = is_total s' ->
  is_whave su = Z.min (is_wsize su) (is_whave s' + ir_put r') ->
  (forall d, 1 <= d <= is_whave su ->
     winbyte su d = if d <=? ir_put r' then arr_get (ic_outbuf c') (ir_put r' - d) else winbyte s' (d - ir_put r')) ->
  (D <= is_wsize su \/ (ir_put r' = 0 /\ is_whave s' <= is_wsize su)) ->
  leave_tail Z_NO_FLUSH su (w_c (RESTORE (mkW s' c' r'))) r' = (s1, zr) ->
  let P := partner dI dO (mkW sw cw rw) (mkW s' c' r') in
  let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
  RelH (ir_next r') (ir_put r') (call_start s1 zc1) P1 /\ JR D (ir_next r') (ir_put r') (call_start s1 zc1) P1.
Proof.
  intros D s' c' r' cw sw rw su s1 zr Lw zc1 dI dO NIb NOb
    Hacc Hret Ha Hb Hh Hl HdI HdO EI EO Ein HNI HNO HLw HLl Hzi Hzo Hol Hzs Z0W Hob PFu Hho Hbi Hck Htt
    Hwh Hwin Hjr HL P P1.
  pose proof (PF_is_mode _ _ PFu) as Mu. pose proof (PF_is_wrap _ _ PFu) as Wu. pose proof (PF_is_flags _ _ PFu) as Fu.
  unfold RESTORE, leave_tail in HL. cbv zeta in HL. sred.
  rewrite ?(wrap32_id (ir_out r' - ir_left r')) in HL by lia. rewrite Hacc in HL.
  rewrite Wu in HL.
  destruct (negb (Z.land (is_wrap s') 4 =? 0) && negb (ir_put r' =? 0)) eqn:Ec; sred; injection HL as <- <-;
    unfold call_start, LOAD, icall_of_zcall, P1, P, partner; cbv zeta; sred; rewrite Hzs; sred;
    rewrite Mu; destruct (is_mode s' =? TYPE) eqn:ET; sred;
    (split; [ relh_fields s' su r' Ec PFu Hzi Hzo Hzs HLw HLl Hol Z0W Hob Hwh Hwin Hho Hbi Hck Htt Hret Ha Fu
            | unfold JR; sred; exact Hjr ]).
Qed.

Lemma wrap64_idem : forall z, wrap64 (wrap64 z) = wrap64 z.
Proof. intros z. apply wrap64_id. apply wrap64_range. Qed.

End RtBudS.
Local Ltac relhc_fields sv su PFu Hzi Hzo HLw Z0W Hho Hbi Hck Htt Hret Ha Htr :=
  constructor; sred;
  [ (* rc_s *) unfold patch; unfold PF, patch in PFu; destruct sv, su; sred; injection PFu; intros; subst;
      reflexivity
  | (* rc_next *) lia
  | (* rc_have *) rewrite Hzi, zlength_skipn_z by lia; lia
  | (* rc_put *) lia
  | (* rc_left *) rewrite Hzo; lia
  | (* rc_hold *) exact Hho
  | (* rc_bits *) exact Hbi
  | (* rc_in *) rewrite Hzi, zlength_skipn_z by lia; lia
  | (* rc_out *) rewrite Hzo; lia
  | (* rc_ret *) symmetry; exact Hret
  | (* rc_input *) let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; rewrite Hzi in Hi |- *;
      rewrite zlength_skipn_z in Hi by lia; rewrite HLw;
      rewrite !arr_get_of_list by (rewrite ?zlength_skipn_z by lia; lia);
      rewrite nth_skipn_z; f_equal; lia
  | (* rc_outbuf *) let j := fresh "j" in let Hj := fresh "Hj" in intros j Hj; rewrite arr_get_make; symmetry;
      apply Z0W; lia
  | (* rc_olen *) rewrite arr_len_make; exact Hzo
  | (* rc_msg *) reflexivity
  | (* rc_check *) exact Hck
  | (* rc_total *) rewrite Htt, Z.add_0_r; apply wrap64_id; exact Htr
  | (* rc_tout *) rewrite Z.add_0_r; apply wrap64_idem
  | (* rc_a *) exact Ha
  | (* rc_b *) lia
  | (* rc_nh *) rewrite Hzi, zlength_skipn_z by lia; rewrite Hzo; lia ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** The exit when the call's output was already accounted (out = left): copy 0, from the window-stepped state [su]. *)
Lemma exit_coreHC : forall (s' : inflate_state) (c' : icall) (r' : iregs) (cw : icall) (sw : inflate_state)
    (rw : iregs) (su s1 : inflate_state) (zr : ZRet) (Lw : list Z) (zc1 : ZCall) (dI dO NIb NOb : Z),
  ir_out r' = ir_left r' -> ir_ret r' = Z_OK ->
  0 <= ir_next r' -> 0 <= ir_put r' -> 0 <= ir_have r' -> 0 <= ir_left r' -> 0 <= dI -> 0 <= dO ->
  ir_next r' + ir_have r' + dI = NIb -> ir_put r' + ir_left r' + dO = NOb -> ir_in r' + dI = NIb ->
  NIb < rt_bud -> NOb < 2 ^ 64 ->
  ic_input cw = arr_of_list Lw -> zlength Lw = NIb ->
  zc_input zc1 = skipn (Z.to_nat (ir_next r')) Lw -> zc_avail_out zc1 = arr_len (ic_outbuf cw) - ir_put r' ->
  arr_len (ic_outbuf cw) = NOb -> zc_strm zc1 = zr_strm zr ->
  (forall i, ir_put r' <= i -> arr_get (ic_outbuf cw) i = 0) ->
  0 <= is_total s' < 2 ^ 64 ->
  PF s' su -> is_hold su = ir_hold r' -> is_bits su = ir_bits r' -> is_check su = is_check s' ->
  is_total su = is_total s' ->
  leave_tail Z_NO_FLUSH su (w_c (RESTORE (mkW s' c' r'))) r' = (s1, zr) ->
  let P := partner dI dO (mkW sw cw rw) (mkW s' c' r') in
  let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
  RelHC (ir_next r') (ir_put r') (call_start s1 zc1) P1.
Proof.
  intros s' c' r' cw sw rw su s1 zr Lw zc1 dI dO NIb NOb
    Hol0 Hret Ha Hb Hh Hl HdI HdO EI EO Ein HNI HNO HLw HLl Hzi Hzo Hol Hzs Z0W Htr PFu Hho Hbi Hck Htt HL P P1.
  pose proof (PF_is_mode _ _ PFu) as Mu. pose proof (PF_is_wrap _ _ PFu) as Wu.
  unfold RESTORE, leave_tail in HL. cbv zeta in HL. sred.
  replace ((ir_out r' - ir_left r')) with 0 in HL by (rewrite Hol0, Z.sub_diag; reflexivity).
  cbn [Z.eqb] in HL. rewrite andb_false_r in HL. sred. injection HL as <- <-.
  unfold call_start, LOAD, icall_of_zcall, P1, P, partner; cbv zeta; sred; rewrite Hzs; sred;
    rewrite Mu; destruct (is_mode s' =? TYPE) eqn:ET; sred;
    relhc_fields s' su PFu Hzi Hzo HLw Z0W Hho Hbi Hck Htt Hret Ha Htr.
Qed.

End RtBudS.
