(* pc-inflate            (          step (5), inflateInit2_'s whole call on ASan): the model side, image free:
   - U's inflateInit2_ state facts (DU/Zi/ZiInit2U's init_pre2 / init_st2 / reset_init2 / seq_init2 and ZiInitU's
     reset_fst), restated without U's imports;
   - inflateReset2 on inflateInit2_'s state at ASan's windowBits reading (A_ir2Stmt.ir2_ok / ir2_wrap / ir2_bits), and
     its boolean test [ir2_okb];
   - inflateInit2_m cut at its zalloc ([i2k], the continuation), and the continuation's run under the logging hooks
     at any ghost log ([i2k_runA]): it ticks nothing, it frees the state when windowBits is refused, it does not read
     the log (ZLiftSplitA.zliftD_splitA's premises).
   zlib 1.4 (                 , after the hand-off; MODEL FACT): spec/zmodel/Inflate.inflateReset2 now also stores
   reqwrap := wrap and reqbits := windowBits (inflate.c l.176-177, the lead's edit of 11-12), so the state
   inflateReset2 hands to inflateReset is iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w:
   [init_pre2A] and [ir2_runA_ok] say so (they said iset_wbits (iset_wrap s wr) w).
   Also 1.4 (Inflate.inflateInit2_m's line [14]): inflateInit2_ zeroes the grant (zmemzero(state)), so the fresh
   model state is is_of_oracle .. (fun _ => 0) b: the grant's bytes [g] are NOT read. [init_pre2A] and [i2s0] keep
   their argument g (the citers pass it) and ignore it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateIeq.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Lemma reset_fstA : forall s z z', fst (fst (Inflate.inflateReset ivar_16 s z)) = fst (fst (Inflate.inflateReset ivar_16 s z')).
Proof.
  intros s z z'. unfold Inflate.inflateReset, Inflate.inflateResetKeep.
  destruct (Inflate.inflateStateCheck s); [reflexivity|].
  destruct (Inflate.inflateStateCheck _); reflexivity.
Qed.

(** ** the state inflateInit2_ leaves: the oracle's fresh state, no window, HEAD, then inflateReset2's pure part *)
Definition init_pre2A (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  iset_reqbits
    (iset_wbits
       (iset_reqwrap
          (iset_wrap (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ => 0) b) None) (arr_make 0 0))
                                HEAD) wr) wr) w) w.
Definition init_st2A (g : Z -> Z) (b : Prog.blk) (wr w : Z) : inflate_state :=
  fst (fst (Inflate.inflateReset ivar_16 (init_pre2A g b wr w) zstrm0)).

Lemma reset_init2A : forall g b wr w, Inflate.inflateReset ivar_16 (init_pre2A g b wr w) (zs_set_msg MSG_NULL zstrm0)
  = (init_st2A g b wr w, mkZS 0 0 (if wr =? 0 then 0 else Z.land wr 1) 0 MSG_NULL, Z_OK).
Proof.
  intros g b wr w. unfold init_st2A. rewrite (reset_fstA (init_pre2A g b wr w) zstrm0 (zs_set_msg MSG_NULL zstrm0)).
  unfold init_pre2A, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  destruct (wr =? 0); reflexivity.
Qed.

Lemma init_st2A_wbits : forall g b wr w, is_wbits (init_st2A g b wr w) = w.
Proof. intros. reflexivity. Qed.
Lemma init_st2A_wrap : forall g b wr w, is_wrap (init_st2A g b wr w) = wr.
Proof. intros. reflexivity. Qed.
Lemma init_st2A_self : forall g b wr w, is_self_blk (init_st2A g b wr w) = b.
Proof. intros. unfold init_st2A, init_pre2A, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2A_wblk : forall g b wr w, is_window_blk (init_st2A g b wr w) = None.
Proof. intros. unfold init_st2A, init_pre2A, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2A_head : forall g b wr w, is_head (init_st2A g b wr w) = 0.
Proof. intros. unfold init_st2A, init_pre2A, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.
Lemma init_st2A_wsize : forall g b wr w, is_wsize (init_st2A g b wr w) = 0.
Proof. intros. unfold init_st2A, init_pre2A, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn. reflexivity. Qed.

Lemma seq_init2A : forall g g' b wr w, 0 <= wr <= 7 -> 0 <= w <= 15 ->
  InflateIeq.SEQ (init_st2A g b wr w) (init_st2A g' b wr w).
Proof.
  intros g g' b wr w WRR WR. unfold InflateIeq.SEQ, InflateIeq.SEQX.
  rewrite ?init_st2A_wbits, ?init_st2A_wrap.
  unfold init_st2A, init_pre2A, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbn.
  repeat split; try reflexivity; try discriminate; try (intros; discriminate); try (intros; lia); try lia.
  all: match goal with |- context [is_wbits ?t] => change (is_wbits t) with w end; lia.
Qed.

(** zlib 1.4 (the     's        of       ): the representation's relation is ZiSeqR.SEQr; the two initial states
    hold the same requested pair (wr, w), whatever the hook answers *)
Lemma init_st2A_reqwrap : forall g b wr w, is_reqwrap (init_st2A g b wr w) = wr.
Proof. intros. reflexivity. Qed.
Lemma init_st2A_reqbits : forall g b wr w, is_reqbits (init_st2A g b wr w) = w.
Proof. intros. reflexivity. Qed.
Lemma seqr_init2A : forall g g' b wr w, 0 <= wr <= 7 -> 0 <= w <= 15 ->
  ZiSeqR.SEQr (init_st2A g b wr w) (init_st2A g' b wr w).
Proof.
  intros g g' b wr w WRR WR. apply ZiSeqR.seqr_mk; [exact (seq_init2A g g' b wr w WRR WR)| |].
  - rewrite (init_st2A_reqwrap g' b wr w), (init_st2A_reqwrap g b wr w). exact eq_refl.
  - rewrite (init_st2A_reqbits g' b wr w), (init_st2A_reqbits g b wr w). exact eq_refl.
Qed.

(** ** ASan's windowBits reading, as a test *)
Definition ir2_okb (w : Z) : bool :=
  (if w <? 0 then -15 <=? w else true)
  && ((A_ir2Stmt.ir2_bits w =? 0) || ((8 <=? A_ir2Stmt.ir2_bits w) && (A_ir2Stmt.ir2_bits w <=? 15))).

Lemma ir2_okb_iff : forall w, ir2_okb w = true <-> A_ir2Stmt.ir2_ok w.
Proof.
  intros w. unfold ir2_okb, A_ir2Stmt.ir2_ok. rewrite andb_true_iff, orb_true_iff, andb_true_iff, Z.eqb_eq, !Z.leb_le.
  destruct (Z.ltb_spec w 0) as [H|H]; rewrite ?Z.leb_le; split; intros [X Y]; split; try exact Y; try lia; auto.
Qed.

(** inflateReset2 on a state with no window, at a windowBits ASan accepts / refuses *)
Lemma ir2_runA_ok : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (wb : Z) (g : St),
  Inflate.inflateStateCheck s = false -> is_window_blk s = None -> A_ir2Stmt.ir2_ok wb ->
  Inflate.inflateReset2 ivar_16 hooks s z wb g =
    Prog.MRet (Inflate.inflateReset ivar_16
                 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s (A_ir2Stmt.ir2_wrap wb)) (A_ir2Stmt.ir2_wrap wb))
                                           (A_ir2Stmt.ir2_bits wb)) (A_ir2Stmt.ir2_bits wb)) z, g).
Proof.
  intros St hooks s z wb g C WB OK. unfold Inflate.inflateReset2. rewrite C. revert OK.
  unfold A_ir2Stmt.ir2_ok, A_ir2Stmt.ir2_wrap, A_ir2Stmt.ir2_bits.
  destruct (Z.ltb_spec wb 0) as [Hn|Hn]; intros [OK1 OK2]; cbv beta iota zeta.
  - replace (wb <? -15) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (negb (- wb =? 0) && ((- wb <? 8) || (15 <? - wb))) with false
      by (destruct OK2 as [E|E]; [rewrite E; reflexivity|];
          symmetry; apply andb_false_iff; right; apply orb_false_iff; split; apply Z.ltb_ge; lia).
    rewrite WB. reflexivity.
  - set (w := if wb <? 48 then Z.land wb 15 else wb) in *.
    replace (negb (w =? 0) && ((w <? 8) || (15 <? w))) with false
      by (destruct OK2 as [E|E]; [rewrite E; reflexivity|];
          symmetry; apply andb_false_iff; right; apply orb_false_iff; split; apply Z.ltb_ge; lia).
    rewrite WB. reflexivity.
Qed.

Lemma ir2_runA_bad : forall {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (wb : Z) (g : St),
  Inflate.inflateStateCheck s = false -> ~ A_ir2Stmt.ir2_ok wb ->
  Inflate.inflateReset2 ivar_16 hooks s z wb g = Prog.MRet ((s, z, Z_STREAM_ERROR), g).
Proof.
  intros St hooks s z wb g C NOK. unfold Inflate.inflateReset2. rewrite C. revert NOK.
  unfold A_ir2Stmt.ir2_ok, A_ir2Stmt.ir2_bits.
  destruct (Z.ltb_spec wb 0) as [Hn|Hn]; intros NOK; cbv beta iota zeta.
  - destruct (Z.ltb_spec wb (-15)) as [Hb|Hb]; [reflexivity|].
    destruct (negb (- wb =? 0) && ((- wb <? 8) || (15 <? - wb))) eqn:ER; [reflexivity|].
    exfalso. apply NOK. split; [intros _; lia|].
    apply andb_false_iff in ER as [ER|ER]; [left; apply negb_false_iff, Z.eqb_eq in ER; exact ER|].
    apply orb_false_iff in ER as [E1 E2]. apply Z.ltb_ge in E1, E2. right. lia.
  - set (w := if wb <? 48 then Z.land wb 15 else wb) in *.
    destruct (negb (w =? 0) && ((w <? 8) || (15 <? w))) eqn:ER; [reflexivity|].
    exfalso. apply NOK. split; [intros X; lia|].
    apply andb_false_iff in ER as [ER|ER]; [left; apply negb_false_iff, Z.eqb_eq in ER; exact ER|].
    apply orb_false_iff in ER as [E1 E2]. apply Z.ltb_ge in E1, E2. right. lia.
Qed.

(** ** inflateInit2_m cut at its zalloc *)
Definition i2z0 : zstrm := zs_set_msg MSG_NULL zstrm0.
Definition i2s0 (g : Z -> Z) (b : Prog.blk) : inflate_state :=
  iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ => 0) b) None) (arr_make 0 0)) HEAD.

(** the continuation after [zalloc hooks 1 SIZEOF_inflate_state] *)
Definition i2k (wb : Z) {St : Type} (r : option (Prog.blk * (Z -> Z))) (hooks : zhooks St)
    : SM St (option inflate_state * ZRet) :=
  match r with
  | None => sret (None, zret0 i2z0 Z_MEM_ERROR)
  | Some (b, g) =>
      sbind (Inflate.inflateReset2 ivar_16 hooks (i2s0 g b) i2z0 wb)
            (fun r2 => let '(s, z, ret) := r2 in
                       if negb (ret =? Z_OK) then sbind (zfree hooks b) (fun _ => sret (None, zret0 z ret))
                       else sret (Some s, zret0 z ret))
  end.

Lemma i2_splitA : forall {St : Type} (hooks : zhooks St) (wb : Z),
  Inflate.inflateInit2_m ivar_16 hooks (mkZCall [] 0 zstrm0) wb
  = sbind (zalloc hooks 1 SIZEOF_inflate_state) (fun r => i2k wb r hooks).
Proof. intros. reflexivity. Qed.

(** the continuation's result and its log *)
Definition i2k_res (wb : Z) (r : option (Prog.blk * (Z -> Z))) : option inflate_state * ZRet :=
  match r with
  | None => (None, zret0 i2z0 Z_MEM_ERROR)
  | Some (b, g) =>
      if ir2_okb wb
      then (Some (init_st2A g b (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb)),
            zret0 (mkZS 0 0 (if A_ir2Stmt.ir2_wrap wb =? 0 then 0 else Z.land (A_ir2Stmt.ir2_wrap wb) 1) 0 MSG_NULL) Z_OK)
      else (None, zret0 i2z0 Z_STREAM_ERROR)
  end.
Definition i2k_log (wb : Z) (r : option (Prog.blk * (Z -> Z))) : list zev :=
  match r with
  | Some (b, _) => if ir2_okb wb then [] else [ZF b]
  | None => []
  end.

Lemma i2k_runA : forall (req garb : Z -> Z -> Z) wb r t sc cf l,
  i2k wb r (hooksD req garb) (mkG t sc cf l) = Prog.MRet (i2k_res wb r, mkG t sc cf (i2k_log wb r ++ l)).
Proof.
  intros req garb wb r t sc cf l. destruct r as [[b g]|]; [| reflexivity].
  unfold i2k, i2k_res, i2k_log, sbind. destruct (ir2_okb wb) eqn:OK.
  - apply ir2_okb_iff in OK.
    rewrite (ir2_runA_ok (hooksD req garb) (i2s0 g b) i2z0 wb (mkG t sc cf l) eq_refl eq_refl OK). cbn [Prog.mbind fst snd].
    change (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (i2s0 g b) (A_ir2Stmt.ir2_wrap wb)) (A_ir2Stmt.ir2_wrap wb))
                                     (A_ir2Stmt.ir2_bits wb)) (A_ir2Stmt.ir2_bits wb))
      with (init_pre2A g b (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb)).
    unfold i2z0. rewrite reset_init2A. reflexivity.
  - assert (NOK : ~ A_ir2Stmt.ir2_ok wb) by (intros X; apply ir2_okb_iff in X; rewrite X in OK; discriminate OK).
    rewrite (ir2_runA_bad (hooksD req garb) (i2s0 g b) i2z0 wb (mkG t sc cf l) eq_refl NOK). reflexivity.
Qed.
