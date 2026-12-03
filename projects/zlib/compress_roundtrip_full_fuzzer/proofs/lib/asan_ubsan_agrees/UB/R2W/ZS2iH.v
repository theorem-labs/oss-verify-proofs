(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of            (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2iH — small facts for the one-call relation (pc-inflate,           ; Z1's S2, piece 4)

    - the exit: when it does not end in MEM, and what it does to the window size;
    - dispatch at the end modes (DONE, BAD, MEM, SYNC), and a leave from LENGTH or DONE;
    - a run from a state at BAD, MEM or SYNC never leaves at DONE. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2g.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2c.
Import ListNotations.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

(** ** The exit *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma inf_leave_mem2 : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  is_mode (w_s w) <> MEM -> (is_window_blk (w_s w) <> None \/ ans <> None \/ asked = None) -> is_mode s1 <> MEM.
Proof.
  intros ans fl w s1 zr asked H Hm Hw. unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need fl _ _ _).
  - destruct (is_window_blk _) as [b|] eqn:Wb.
    + injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4).
      rewrite A4, uw_core_mode. exact Hm.
    + destruct ans as [[b g]|].
      * injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4).
        rewrite A4, uw_core_mode, uw_fresh_mode. exact Hm.
      * exfalso. injection H as _ _ Ha.
        destruct Hw as [Hw | [Hw | Hw]].
        -- apply Hw. rewrite <- Wb. reflexivity.
        -- apply Hw. reflexivity.
        -- rewrite Hw in Ha. discriminate Ha.
  - injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4). rewrite A4. exact Hm.
Qed.

Lemma leave_tail_keep : forall fl s c r s1 zr, leave_tail fl s c r = (s1, zr) ->
  is_wsize s1 = is_wsize s /\ is_window_blk s1 = is_window_blk s /\ is_wbits s1 = is_wbits s
  /\ is_wrap s1 = is_wrap s /\ is_flags s1 = is_flags s.
Proof.
  intros fl s c r s1 zr H. unfold leave_tail in H. cbv zeta in H.
  destruct (negb (Z.land (is_wrap _) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0));
    injection H as <- _; repeat split.
Qed.

End RtBudS.
Ltac uwc := intros s src e c; unfold uw_core; cbv zeta;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma uw_core_wsize : forall s src e c,
  is_wsize (uw_core s src e c) = (if is_wsize s =? 0 then shl32 1 (is_wbits s) else is_wsize s).
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  destruct (is_wsize s =? 0); repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.
Lemma uw_core_wblk : forall s src e c, is_window_blk (uw_core s src e c) = is_window_blk s. Proof. uwc. Qed.
Lemma uw_core_wbits : forall s src e c, is_wbits (uw_core s src e c) = is_wbits s. Proof. uwc. Qed.
Lemma uw_core_wrap : forall s src e c, is_wrap (uw_core s src e c) = is_wrap s. Proof. uwc. Qed.
Lemma uw_core_flags : forall s src e c, is_flags (uw_core s src e c) = is_flags s. Proof. uwc. Qed.

(** [leave_need] at the exit, read off the leave state's registers. *)
Definition LNx (fl : Z) (w : iw) : bool :=
  negb (is_wsize (w_s w) =? 0)
  || (negb (ir_out (w_r w) =? ir_left (w_r w)) && (is_mode (w_s w) <? BAD)
      && ((is_mode (w_s w) <? CHECK) || negb (fl =? Z_FINISH))).

Lemma leave_need_LNx : forall fl w, leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) = LNx fl w.
Proof. intros fl w. reflexivity. Qed.

(** The exit's window size and the fields it keeps. *)
Lemma leave_keep : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) -> is_mode s1 <> MEM ->
  is_wsize s1 = (if LNx fl w then (if is_wsize (w_s w) =? 0 then shl32 1 (is_wbits (w_s w)) else is_wsize (w_s w))
                 else is_wsize (w_s w))
  /\ is_wbits s1 = is_wbits (w_s w) /\ is_wrap s1 = is_wrap (w_s w) /\ is_flags s1 = is_flags (w_s w)
  /\ (is_window_blk (w_s w) <> None -> is_window_blk s1 = is_window_blk (w_s w))
  /\ (asked <> None -> exists b g, ans = Some (b, g) /\ is_window_blk s1 = Some b).
Proof.
  intros ans fl w s1 zr asked H Hm. unfold inf_leave_p in H. cbv zeta in H. rewrite leave_need_LNx in H.
  destruct (LNx fl w) eqn:L.
  - destruct (is_window_blk (w_s (RESTORE w))) as [b|] eqn:Wb.
    + injection H as H <-. destruct (leave_tail_keep _ _ _ _ _ _ H) as (K1 & K2 & K3 & K4 & K5).
      rewrite K1, uw_core_wsize. split; [reflexivity|]. rewrite K3, uw_core_wbits. split; [reflexivity|].
      rewrite K4, uw_core_wrap. split; [reflexivity|]. rewrite K5, uw_core_flags. split; [reflexivity|].
      split; [intros _; rewrite K2, uw_core_wblk; reflexivity | intros X; exfalso; apply X; reflexivity].
    + destruct ans as [[b g]|].
      * injection H as H <-. destruct (leave_tail_keep _ _ _ _ _ _ H) as (K1 & K2 & K3 & K4 & K5).
        rewrite K1, uw_core_wsize. split; [reflexivity|]. rewrite K3, uw_core_wbits. split; [reflexivity|].
        rewrite K4, uw_core_wrap. split; [reflexivity|]. rewrite K5, uw_core_flags. split; [reflexivity|].
        split; [intros X; exfalso; apply X; exact Wb|].
        intros _. exists b, g. split; [reflexivity|]. rewrite K2, uw_core_wblk. reflexivity.
      * exfalso. injection H as <- _ _. apply Hm. reflexivity.
  - injection H as H <-. destruct (leave_tail_keep _ _ _ _ _ _ H) as (K1 & K2 & K3 & K4 & K5).
    rewrite K1, K3, K4, K5. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros _; exact K2 | intros X; exfalso; apply X; reflexivity].
Qed.

(** ** Dispatch at the end modes *)

Lemma disp_done : forall fl w, is_mode (w_s w) = DONE ->
  dispatch ivar_slow fl w = ALeave (wset_r w (irset_ret (w_r w) Z_STREAM_END)).
Proof. intros fl w M. rewrite (dispatch_sel fl w), M. reflexivity. Qed.

Lemma disp_bad : forall fl w, is_mode (w_s w) = BAD ->
  dispatch ivar_slow fl w = ALeave (wset_r w (irset_ret (w_r w) Z_DATA_ERROR)).
Proof. intros fl w M. rewrite (dispatch_sel fl w), M. reflexivity. Qed.

Lemma disp_mem : forall fl w, is_mode (w_s w) = MEM -> dispatch ivar_slow fl w = ARet Z_MEM_ERROR w.
Proof. intros fl w M. rewrite (dispatch_sel fl w), M. reflexivity. Qed.

Lemma disp_sync : forall fl w, is_mode (w_s w) = SYNC -> dispatch ivar_slow fl w = ARet Z_STREAM_ERROR w.
Proof. intros fl w M. rewrite (dispatch_sel fl w), M. reflexivity. Qed.

(** A run from BAD, MEM or SYNC never leaves at DONE. *)
Lemma ends_bad : forall fl w m pm yf, is_mode (w_s w) = BAD \/ is_mode (w_s w) = MEM \/ is_mode (w_s w) = SYNC ->
  StepsN ivar_slow fl m w pm -> dispatch ivar_slow fl pm = ALeave yf -> is_mode (w_s yf) = DONE -> False.
Proof.
  intros fl w m pm yf HM SN Ep Hd.
  assert (D : dispatch ivar_slow fl w = ALeave (wset_r w (irset_ret (w_r w) Z_DATA_ERROR))
              \/ (exists rc, dispatch ivar_slow fl w = ARet rc w)).
  { destruct HM as [M | [M | M]].
    - left. exact (disp_bad fl w M).
    - right. exists Z_MEM_ERROR. exact (disp_mem fl w M).
    - right. exists Z_STREAM_ERROR. exact (disp_sync fl w M). }
  inversion SN as [w' H1 H2 | m' w' u v Ed _ H1 H2 H3]; subst.
  - destruct D as [D | (rc & D)]; rewrite D in Ep; [| discriminate Ep].
    injection Ep as <-. cbn [w_s wset_r] in Hd.
    destruct HM as [M | [M | M]]; rewrite M in Hd; cbv in Hd; discriminate Hd.
  - destruct D as [D | (rc & D)]; rewrite D in Ed; discriminate Ed.
Qed.

Lemma StepsN_leave_start : forall fl m w pm w1, StepsN ivar_slow fl m w pm -> dispatch ivar_slow fl w = ALeave w1 ->
  pm = w.
Proof. intros fl m w pm w1 S E. destruct S as [w0 | n w0 u v Ed _]; [reflexivity | rewrite Ed in E; discriminate E]. Qed.

Lemma bind_leave : forall {A B} (m : AM A) (f : A -> AM B) w w1, abind m f w = ALeave w1 ->
  m w = ALeave w1 \/ exists y w2, m w = ARun y w2 /\ f y w2 = ALeave w1.
Proof.
  intros A B m f w w1 E. rewrite abind_run in E. destruct (m w) as [y w2 | w2 | rc w2].
  - right. exists y, w2. split; [reflexivity | exact E].
  - left. injection E as <-. reflexivity.
  - discriminate E.
Qed.

(** A leave from LENGTH or DONE is at LENGTH or DONE. *)
Lemma post_leave_mode : forall fl w w1, is_mode (w_s w) = LENGTH \/ is_mode (w_s w) = DONE ->
  dispatch ivar_slow fl w = ALeave w1 -> is_mode (w_s w1) = LENGTH \/ is_mode (w_s w1) = DONE.
Proof.
  intros fl w w1 HM E. destruct HM as [M | M].
  - rewrite (dispatch_sel fl w), M in E. change (sel fl LENGTH) with arm_LENGTH in E.
    unfold arm_LENGTH in E. rewrite gs_bind in E. cbv beta in E.
    destruct (bind_leave _ _ _ _ E) as [E1 | (st & w2 & E1 & E2)].
    + destruct (negb (is_wrap (w_s w) =? 0) && negb (is_flags (w_s w) =? 0)); [| discriminate E1].
      destruct (bind_leave _ _ _ _ E1) as [E3 | ([] & w3 & E3 & E4)].
      * left. unfold NEEDBITS in E3. rewrite (nb_leave_s 8 32 w w1 E3). exact M.
      * exfalso. revert E4. cbv [abind HOLD gs gr go_bad set_msg set_mode uc us INITBITS ur aret].
        repeat match goal with |- context [if ?c then _ else _] => destruct c end; intros E4; discriminate E4.
    + destruct st.
      * right. revert E2. cbv [abind set_mode us arm_DONE ur aleave]. intros E2. injection E2 as <-. reflexivity.
      * exfalso. cbv [aret] in E2. discriminate E2.
  - right. rewrite (disp_done fl w M) in E. injection E as <-. exact M.
Qed.

(** A call from LENGTH or DONE whose leave is not at BAD leaves from its start. *)
Lemma post_start : forall fl w v V', is_mode (w_s w) = LENGTH \/ is_mode (w_s w) = DONE ->
  Steps ivar_slow fl w v -> dispatch ivar_slow fl v = ALeave V' -> is_mode (w_s V') <> BAD -> v = w.
Proof.
  intros fl w v V' HM S Ev HB. destruct S as [w0 | w0 u v0 Ed S']; [reflexivity|].
  exfalso.
  assert (Mu : is_mode (w_s u) = BAD).
  { apply (run_post_bad fl w0 u); [| exact Ed]. destruct HM as [X | X]; [right; left; exact X | right; right; left; exact X]. }
  destruct S' as [u0 | u0 u2 v2 Ed2 _].
  - rewrite (disp_bad fl u0 Mu) in Ev. injection Ev as <-. apply HB. exact Mu.
  - rewrite (disp_bad fl u0 Mu) in Ed2. discriminate Ed2.
Qed.

(** ** A call's start *)

Lemma cs_mode : forall s zc, is_mode s <> TYPE -> is_mode (w_s (call_start s zc)) = is_mode s.
Proof.
  intros s zc H. unfold call_start, LOAD. cbn [w_s wset_r].
  destruct (Z.eqb_spec (is_mode s) TYPE); [contradiction | reflexivity].
Qed.

Lemma cs_wbits : forall s zc, is_wbits (w_s (call_start s zc)) = is_wbits s.
Proof. intros s zc. unfold call_start, LOAD. cbn [w_s wset_r]. destruct (is_mode s =? TYPE); reflexivity. Qed.

Lemma cs_put : forall s zc, ir_put (w_r (call_start s zc)) = 0.
Proof. intros s zc. reflexivity. Qed.

Lemma cs_ic : forall s zc,
  ic_input (w_c (call_start s zc)) = arr_of_list (zc_input zc)
  /\ arr_len (ic_outbuf (w_c (call_start s zc))) = zc_avail_out zc
  /\ ic_next_in (w_c (call_start s zc)) = 0 /\ ic_avail_in (w_c (call_start s zc)) = zlength (zc_input zc)
  /\ ic_next_out (w_c (call_start s zc)) = 0 /\ ic_avail_out (w_c (call_start s zc)) = zc_avail_out zc.
Proof.
  intros s zc. split; [reflexivity|]. split; [exact (arr_len_make (zc_avail_out zc) 0)|].
  repeat split.
Qed.

(** ** Ranges *)

Definition zsok (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Lemma zret_ok_zsok : forall zr, zret_ok zr -> zsok (zr_strm zr).
Proof. intros zr (_ & H). exact H. Qed.

Lemma zcall_ok_mk : forall l ao zs, Forall (fun b => 0 <= b < 256) l -> zlength l < rt_bud -> 0 <= ao < 2 ^ 64 ->
  zsok zs -> zcall_ok (mkZCall l ao zs).
Proof.
  intros l ao zs H1 H2 H3 (Z1 & Z2 & Z3 & Z4). unfold zcall_ok. cbn [zc_input zc_avail_out zc_strm].
  (* U twin: zcall_ok takes the call below 2^64; this maker keeps its 2^32 premises *)
  split; [exact H1|]. split; [lia|]. split; [lia|]. split; [exact Z1|]. split; [exact Z2|].
  split; [exact Z3 | exact Z4].
Qed.

Lemma Forall_mod256 : forall l, Forall (fun b => 0 <= b < 256) (map (fun v => v mod 256) l).
Proof.
  intros l. apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (v & <- & _).
  apply Z.mod_pos_bound. lia.
Qed.

Lemma zlen_map : forall (f : Z -> Z) (l : list Z), zlength (map f l) = zlength l.
Proof. intros f l. unfold zlength. rewrite length_map. reflexivity. Qed.

Lemma zlen_skipn : forall (l : list Z) n, 0 <= n <= zlength l -> zlength (skipn (Z.to_nat n) l) = zlength l - n.
Proof. intros l n Hn. unfold zlength in *. rewrite length_skipn. lia. Qed.

Lemma aol_mod_range : forall l i, 0 <= arr_get (arr_of_list (map (fun v => v mod 256) l)) i < 256.
Proof.
  intros l i. rewrite aol_get.
  destruct ((0 <=? i) && (i <? zlength (map (fun v => v mod 256) l))); [| lia].
  destruct (nth_in_or_default (Z.to_nat i) (map (fun v => v mod 256) l) 0) as [Hin | Hd].
  - apply in_map_iff in Hin. destruct Hin as (v & Ev & _). rewrite <- Ev. apply Z.mod_pos_bound. lia.
  - rewrite Hd. lia.
Qed.

Lemma LR_regs : forall NI NO WN TOT0 w, LRNGq NI NO WN TOT0 w ->
  0 <= ir_next (w_r w) /\ 0 <= ir_have (w_r w) /\ ir_next (w_r w) + ir_have (w_r w) = NI
  /\ 0 <= ir_put (w_r w) /\ 0 <= ir_left (w_r w) /\ ir_put (w_r w) + ir_left (w_r w) = NO.
Proof. intros NI NO WN TOT0 w H. unfold LRNGq in H. cbv zeta in H. tauto. Qed.

Lemma LR_outb : forall NI NO WN TOT0 w, LRNGq NI NO WN TOT0 w ->
  forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf (w_c w)) i < 256.
Proof. intros NI NO WN TOT0 w H. unfold LRNGq in H. cbv zeta in H. tauto. Qed.

Lemma LR_mode : forall NI NO WN TOT0 w, LRNGq NI NO WN TOT0 w -> HEAD <= is_mode (w_s w) <= SYNC.
Proof. intros NI NO WN TOT0 w H. unfold LRNGq, SRNGq in H. cbv zeta in H. tauto. Qed.

(** OF_dispatch's three range premises (              ), from pinv. *)
Lemma pinv_rng3 : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w ->
  0 <= ir_have (w_r w) /\ 0 <= ir_left (w_r w) /\ 0 <= is_length (w_s w).
Proof.
  intros NI NO WN TOT0 w (_ & LR & _). destruct (LR_regs _ _ _ _ _ LR) as (_ & H1 & _ & _ & H2 & _).
  split; [exact H1|]. split; [exact H2|]. unfold LRNGq, SRNGq in LR. cbv zeta in LR. tauto.
Qed.

End RtBudS.
