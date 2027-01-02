(*                   (the CARw package, TEAM BOARD       ). NEW, image-free.
   One inflate call keeps W0 = `Z.land (is_wrap s) 3 = 0 -> is_flags s = -1`, CARw's third conjunct
   (InflateCarReq: the ruled `wrap = 0 -> flags = -1` on wrap's low two bits; zlib 1.4's inflateSync needs it on
   the found path: a raw stream never saw a header, so its flags are still -1 and sync takes the wrap := 0 arm).
   Why it holds: no arm of inflate() writes wrap; flags is written at three places only: FLAGS's `flags := hold`
   (reached with mode = FLAGS, where the carrier's LXN gives a gzip wrap: bit 1) and HEAD's two `flags := 0` (behind
   the header check, whose first test is `wrap & 1 = 0`). So the keep-walk carries W0 through every arm but those
   two, and the flags-blind WNZ = `Z.land (is_wrap s) 3 <> 0` through FLAGS's chain and HEAD's zlib tail.
   The frame is InflateLxsFrame's (kp / hp, pc-inflate           ) with two flags-and-wrap predicates in place of
   LXP / LXG; LXN itself is taken from InflateLxsFrame.kp_dispatch_lx. The call level is the dsl's inflate_hm under
   any hooks, with NO premise on the call (no zcall_ok, no input bound): the header loop is related to the plain
   loop by InflateHmBridge.hsim_loop (equal up to is_length), and the leave keeps wrap and flags (DU/ZtKeepQ's
   uw_wq / ileave_wq texts). The arms call `w0_inflate_car` (from CAR s and the conjunct at s). *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inflate InflateArms
  HarnessFacts InflateInv InflateInvCall InflateInvW InflateInvC InflateInvApi InflateLeave InflateCarDef InflateCarrier
  InflatePHead InflateCall InflateWbFrame InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq InflateHmBridge InflateLxsFrame InflateCarInflate.
Local Open Scope Z_scope.

Definition W0 (s : inflate_state) : Prop := Z.land (is_wrap s) 3 = 0 -> is_flags s = -1.
Definition WNZ (s : inflate_state) : Prop := Z.land (is_wrap s) 3 <> 0.
Lemma w0_of_wnz : forall s, WNZ s -> W0 s.
Proof. intros s N E. exfalso. exact (N E). Qed.

(** both read wrap and flags only *)
Lemma w0_f5 : forall s t, InflateLxsFrame.F5 s t -> W0 s -> W0 t.
Proof. intros s t (E1 & _ & E3 & _) H. unfold W0 in *. rewrite E1, E3. exact H. Qed.
Lemma W0_mode : forall s m, W0 s -> m <> FLAGS -> W0 (iset_mode s m).
Proof. intros s m H _. unfold W0 in *. InflateLxsFrame.cbl. exact H. Qed.
Lemma W0_fields : forall s t, is_wrap t = is_wrap s -> is_wbits t = is_wbits s -> is_flags t = is_flags s ->
  is_havedict t = is_havedict s -> is_mode t = is_mode s -> W0 s -> W0 t.
Proof. intros s t E1 _ E3 _ _ H. unfold W0 in *. rewrite E1, E3. exact H. Qed.
Lemma WNZ_mode : forall s m, WNZ s -> m <> FLAGS -> WNZ (iset_mode s m).
Proof. intros s m H _. unfold WNZ in *. InflateLxsFrame.cbl. exact H. Qed.
Lemma WNZ_fields : forall s t, is_wrap t = is_wrap s -> is_wbits t = is_wbits s -> is_flags t = is_flags s ->
  is_havedict t = is_havedict s -> is_mode t = is_mode s -> WNZ s -> WNZ t.
Proof. intros s t E1 _ _ _ _ H. unfold WNZ in *. rewrite E1. exact H. Qed.

Lemma kp_crc_input_w0 : forall n, kp W0 (crc_input n).
Proof. intros n [s c r] H. exact H. Qed.
Lemma kp_crc_input_wnz : forall n, kp WNZ (crc_input n).
Proof. intros n [s c r] H. exact H. Qed.
Lemma kp_fast_w0 : kp W0 (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. exact (InflateLxsFrame.kp_fast_P W0 W0_mode W0_fields). Qed.
Lemma kp_fast_wnz : kp WNZ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. exact (InflateLxsFrame.kp_fast_P WNZ WNZ_mode WNZ_fields). Qed.

(** a setter step: the new state has the old wrap (and, for W0, the old flags); a flags write closes under WNZ only *)
Ltac w_close Hs := first [exact Hs | (unfold W0, WNZ in *; InflateLxsFrame.cbl; exact Hs)].
Ltac w_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  w_close Hs.

(** InflateLxsFrame's kp_t, for any of the two predicates *)
Ltac kpw :=
  first [assumption | kpw0]
with kpw0 :=
  lazymatch goal with
  | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kpw
  | |- kp _ (abind aget _) => apply kp_aget; intros ?; kpw
  | |- kp _ (abind _ _) => apply kp_bind; [kpw| intros ?; kpw]
  | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; kpw
  | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kpw
  | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kpw
  | |- kp _ (aret _) => apply kp_ret
  | |- kp _ aleave => apply kp_leave
  | |- kp _ (areturn _) => apply kp_return
  | |- kp _ (gr _) => apply kp_gr
  | |- kp _ (ur _) => apply kp_ur
  | |- kp _ (uc _) => apply kp_uc
  | |- kp _ (gs _) => apply kp_gs
  | |- kp _ (us _) => apply kp_us; w_us
  | |- kp _ PULLBYTE => apply kp_PULLBYTE
  | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
  | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
  | |- kp W0 (crc_input _) => apply kp_crc_input_w0
  | |- kp WNZ (crc_input _) => apply kp_crc_input_wnz
  | |- kp W0 (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_w0
  | |- kp WNZ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_wnz
  | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
  | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                            cbn [w_s w_c w_r] in Hw |- *;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            cbn [rkp w_s wset_s wset_c wset_r]; w_close Hw
  | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat;
                  kpw
  | |- kp _ _ => progress cbv zeta; kpw
  end.

Ltac arms_unfold_w := unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC,
  name_like, arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS,
  arm_CODELENS, arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
  arm_BAD, arm_MEM, arm_SYNC.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma kp_lenlens_while1_w : forall k, kp W0 (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kpw. Qed.
  Lemma kp_lenlens_while2_w : forall k, kp W0 (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kpw. Qed.
  Lemma kp_codelens_body_w : kp W0 codelens_body.
  Proof. unfold codelens_body. kpw. Qed.
  Lemma kp_codelens_while_w : forall k, kp W0 (codelens_while k).
  Proof. pose proof kp_codelens_body_w. induction k as [|k IH]; cbn [codelens_while]; kpw. Qed.

  Ltac arm_kpw := pose proof (kp_lenlens_while1_w 19); pose proof (kp_lenlens_while2_w 19);
    pose proof (kp_codelens_while_w 321); arms_unfold_w; kpw.

  (** every arm but HEAD and FLAGS keeps W0 (none writes wrap or flags) *)
  Lemma kp_TIME_w : kp W0 arm_TIME. Proof. arm_kpw. Qed.
  Lemma kp_OS_w : kp W0 arm_OS. Proof. arm_kpw. Qed.
  Lemma kp_EXLEN_w : kp W0 arm_EXLEN. Proof. arm_kpw. Qed.
  Lemma kp_EXTRA_w : kp W0 arm_EXTRA. Proof. arm_kpw. Qed.
  Lemma kp_NAME_w : kp W0 arm_NAME. Proof. arm_kpw. Qed.
  Lemma kp_COMMENT_w : kp W0 arm_COMMENT. Proof. arm_kpw. Qed.
  Lemma kp_HCRC_w : kp W0 arm_HCRC. Proof. arm_kpw. Qed.
  Lemma kp_DICTID_w : kp W0 (arm_DICTID iv flush). Proof. arm_kpw. Qed.
  Lemma kp_DICT_w : kp W0 (arm_DICT iv flush). Proof. arm_kpw. Qed.
  Lemma kp_TYPE_w : kp W0 (arm_TYPE iv flush). Proof. arm_kpw. Qed.
  Lemma kp_TYPEDO_w : kp W0 (arm_TYPEDO iv flush). Proof. arm_kpw. Qed.
  Lemma kp_STORED_w : kp W0 (arm_STORED iv flush). Proof. arm_kpw. Qed.
  Lemma kp_COPY__w : kp W0 arm_COPY_. Proof. arm_kpw. Qed.
  Lemma kp_COPY_w : kp W0 arm_COPY. Proof. arm_kpw. Qed.
  Lemma kp_TABLE_w : kp W0 (arm_TABLE iv flush). Proof. arm_kpw. Qed.
  Lemma kp_LENLENS_w : kp W0 (arm_LENLENS iv flush). Proof. arm_kpw. Qed.
  Lemma kp_CODELENS_w : kp W0 (arm_CODELENS iv flush). Proof. arm_kpw. Qed.
  Lemma kp_LEN__w : kp W0 (arm_LEN_ iv). Proof. arm_kpw. Qed.
  Lemma kp_LEN_w : kp W0 (arm_LEN iv). Proof. arm_kpw. Qed.
  Lemma kp_LENEXT_w : kp W0 (arm_LENEXT iv). Proof. arm_kpw. Qed.
  Lemma kp_DIST_w : kp W0 (arm_DIST iv). Proof. arm_kpw. Qed.
  Lemma kp_DISTEXT_w : kp W0 (arm_DISTEXT iv). Proof. arm_kpw. Qed.
  Lemma kp_MATCH_w : kp W0 (arm_MATCH iv). Proof. arm_kpw. Qed.
  Lemma kp_LIT_w : kp W0 arm_LIT. Proof. arm_kpw. Qed.
  Lemma kp_CHECK_w : kp W0 arm_CHECK. Proof. arm_kpw. Qed.
  Lemma kp_LENGTH_w : kp W0 arm_LENGTH. Proof. arm_kpw. Qed.
  Lemma kp_DONE_w : kp W0 arm_DONE. Proof. arm_kpw. Qed.
  Lemma kp_BAD_w : kp W0 arm_BAD. Proof. arm_kpw. Qed.
  Lemma kp_MEM_w : kp W0 arm_MEM. Proof. arm_kpw. Qed.
  Lemma kp_SYNC_w : kp W0 arm_SYNC. Proof. arm_kpw. Qed.

  (** FLAGS and the chain behind it (TIME .. HCRC), under a wrap that is not 0: flags := hold is free there *)
  Lemma kp_FLAGS_wnz : kp WNZ arm_FLAGS.
  Proof. arms_unfold_w; kpw. Qed.

  (** HEAD: wrap 0 goes to TYPEDO; the gzip magic writes no flags; the zlib header passes `wrap & 1 <> 0` before
      its `flags := 0`, so the low bits are not 0 for the rest of the arm (head_lx's walk up to that test) *)
  Lemma land_3_1 : forall w, Z.land (Z.land w 3) 1 = Z.land w 1.
  Proof. intros w. rewrite <- Z.land_assoc. reflexivity. Qed.

  Lemma head_w0 : InflateLxsFrame.hp W0 W0 (arm_HEAD iv).
  Proof.
    unfold arm_HEAD. apply InflateLxsFrame.hp_gs. intros s0 H0.
    set (P1 := fun t : inflate_state => W0 t /\ t = s0).
    assert (K1 : forall t, P1 t -> W0 t) by (intros t [Ht _]; exact Ht).
    apply InflateLxsFrame.hp_ifd; intros Ew.
    - unfold set_mode. apply InflateLxsFrame.hp_us. intros t [Ht _]. unfold W0 in *. InflateLxsFrame.cbl. exact Ht.
    - apply (InflateLxsFrame.hp_bind _ P1 W0);
        [apply InflateLxsFrame.hp_kp; [apply kp_NEEDBITS_k| intros t Ht; exact Ht]| | exact K1].
      intros _. unfold HOLD. apply InflateLxsFrame.hp_gr. intros r.
      apply InflateLxsFrame.hp_ifd; intros Eg.
      + (* gzip: wbits, the check, CRC2, INITBITS, mode FLAGS: no flags write *)
        apply (InflateLxsFrame.hp_weaken W0 W0); [exact K1|].
        apply InflateLxsFrame.hp_kp; [kpw| intros t Ht; exact Ht].
      + (* zlib: the header check has `wrap & 1 = 0` as its first test *)
        unfold BITS. apply InflateLxsFrame.hp_gr. intros r1.
        apply InflateLxsFrame.hp_ifd; intros Eb1.
        * apply (InflateLxsFrame.hp_weaken W0 W0); [exact K1|].
          apply InflateLxsFrame.hp_kp; [kpw| intros t Ht; exact Ht].
        * apply Bool.orb_false_iff in Eb1 as [Eb1 _]. apply Z.eqb_neq in Eb1.
          apply (InflateLxsFrame.hp_weaken WNZ W0).
          { intros t [_ ->]. unfold WNZ. intros X0. apply Eb1.
            rewrite <- (land_3_1 (is_wrap s0)), X0. reflexivity. }
          apply InflateLxsFrame.hp_kp; [kpw| exact w0_of_wnz].
  Qed.
End Arms.

(** ** the dispatch and the loop: LXN (InflateLxsFrame) and W0 together *)
Definition LW (s : inflate_state) : Prop := InflateLxsFrame.LXN s /\ W0 s.

Ltac kp_arm_w :=
  first [ eapply kp_TIME_w | eapply kp_OS_w | eapply kp_EXLEN_w | eapply kp_EXTRA_w | eapply kp_NAME_w
        | eapply kp_COMMENT_w | eapply kp_HCRC_w | eapply kp_DICTID_w | eapply kp_DICT_w | eapply kp_TYPE_w
        | eapply kp_TYPEDO_w | eapply kp_STORED_w | eapply kp_COPY__w | eapply kp_COPY_w | eapply kp_TABLE_w
        | eapply kp_LENLENS_w | eapply kp_CODELENS_w | eapply kp_LEN__w | eapply kp_LEN_w | eapply kp_LENEXT_w
        | eapply kp_DIST_w | eapply kp_DISTEXT_w | eapply kp_MATCH_w | eapply kp_LIT_w | eapply kp_CHECK_w
        | eapply kp_LENGTH_w | eapply kp_DONE_w | eapply kp_BAD_w | eapply kp_MEM_w | eapply kp_SYNC_w ].

Ltac dsp_w :=
  apply InflateLxsFrame.hp_ifd;
  [ let E := fresh "E" in intros E;
    solve [ apply (InflateLxsFrame.hp_weaken W0 W0); [intros ? [[_ ?] _]; assumption|];
            apply InflateLxsFrame.hp_kp; [kp_arm_w| intros ? ?; assumption] ]
  | intros ? ].

(*                [kp_arm_w] tries its 30 lemmas in dispatch order, so the k-th arm paid k-1 failed [eapply]
   unifications (which unfold the arm bodies): [repeat dsp_w] took 45 s.  [kp_arm_wl] picks the lemma by the arm's
   head constant.  Local, used only below; [kp_arm_w] / [dsp_w] and every statement are unchanged. *)
Local Ltac kp_arm_wl :=
  lazymatch goal with
  | |- kp _ arm_TIME => eapply kp_TIME_w
  | |- kp _ arm_OS => eapply kp_OS_w
  | |- kp _ arm_EXLEN => eapply kp_EXLEN_w
  | |- kp _ arm_EXTRA => eapply kp_EXTRA_w
  | |- kp _ arm_NAME => eapply kp_NAME_w
  | |- kp _ arm_COMMENT => eapply kp_COMMENT_w
  | |- kp _ arm_HCRC => eapply kp_HCRC_w
  | |- kp _ (arm_DICTID _ _) => eapply kp_DICTID_w
  | |- kp _ (arm_DICT _ _) => eapply kp_DICT_w
  | |- kp _ (arm_TYPE _ _) => eapply kp_TYPE_w
  | |- kp _ (arm_TYPEDO _ _) => eapply kp_TYPEDO_w
  | |- kp _ (arm_STORED _ _) => eapply kp_STORED_w
  | |- kp _ arm_COPY_ => eapply kp_COPY__w
  | |- kp _ arm_COPY => eapply kp_COPY_w
  | |- kp _ (arm_TABLE _ _) => eapply kp_TABLE_w
  | |- kp _ (arm_LENLENS _ _) => eapply kp_LENLENS_w
  | |- kp _ (arm_CODELENS _ _) => eapply kp_CODELENS_w
  | |- kp _ (arm_LEN_ _) => eapply kp_LEN__w
  | |- kp _ (arm_LEN _) => eapply kp_LEN_w
  | |- kp _ (arm_LENEXT _) => eapply kp_LENEXT_w
  | |- kp _ (arm_DIST _) => eapply kp_DIST_w
  | |- kp _ (arm_DISTEXT _) => eapply kp_DISTEXT_w
  | |- kp _ (arm_MATCH _) => eapply kp_MATCH_w
  | |- kp _ arm_LIT => eapply kp_LIT_w
  | |- kp _ arm_CHECK => eapply kp_CHECK_w
  | |- kp _ arm_LENGTH => eapply kp_LENGTH_w
  | |- kp _ arm_DONE => eapply kp_DONE_w
  | |- kp _ arm_BAD => eapply kp_BAD_w
  | |- kp _ arm_MEM => eapply kp_MEM_w
  | |- kp _ arm_SYNC => eapply kp_SYNC_w
  end.

Local Ltac dsp_wl :=
  apply InflateLxsFrame.hp_ifd;
  [ let E := fresh "E" in intros E;
    solve [ apply (InflateLxsFrame.hp_weaken W0 W0); [intros ? [[_ ?] _]; assumption|];
            apply InflateLxsFrame.hp_kp; [kp_arm_wl| intros ? ?; assumption] ]
  | intros ? ].

Lemma hp_dispatch_w0 : forall iv flush, InflateLxsFrame.hp LW W0 (dispatch iv flush).
Proof.
  intros iv flush. unfold dispatch. apply InflateLxsFrame.hp_gs. intros s0 [L0 H0]. cbv zeta.
  apply InflateLxsFrame.hp_ifd; intros E0.
  { apply (InflateLxsFrame.hp_weaken W0 W0); [intros t [[_ Ht] _]; exact Ht|]. apply head_w0. }
  apply InflateLxsFrame.hp_ifd; intros E.
  { (* FLAGS: its mode gives the gzip wrap (LXN's last clause), so wrap is not 0 *)
    apply Z.eqb_eq in E. apply (InflateLxsFrame.hp_weaken WNZ W0).
    - intros t [_ ->]. destruct L0 as (_ & _ & _ & _ & HF). unfold WNZ.
      destruct (HF E) as [X|[X|[X|X]]]; rewrite X; intros X0; vm_compute in X0; discriminate X0.
    - apply InflateLxsFrame.hp_kp; [apply kp_FLAGS_wnz| exact w0_of_wnz]. }
  repeat dsp_wl.
  apply InflateLxsFrame.hp_kp; [apply kp_return| intros t [[_ Ht] _]; exact Ht].
Qed.

Lemma kp_dispatch_lw : forall iv flush, iv_16 iv = true -> kp LW (dispatch iv flush).
Proof.
  intros iv flush H16 w [L H].
  pose proof (InflateLxsFrame.kp_dispatch_lx iv flush H16 w L) as X.
  pose proof (hp_dispatch_w0 iv flush w (conj L H)) as Y.
  destruct (dispatch iv flush w) as [u a'|a'|rc a']; cbn [rkp] in X, Y |- *; exact (conj X Y).
Qed.

Lemma inf_loop_lw : forall iv flush w, iv_16 iv = true -> LW (w_s w) -> LW (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H16 Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => LW (w_s w)) (fun p => LW (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp_dispatch_lw iv flush H16 a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.

(** ** the call: the dsl's inflate_hm under any hooks *)
(** the header loop: InflateHmBridge.hsim_loop relates it to the plain loop up to is_length *)
Lemma loop_h_w0 : forall iv flush w hd, iv_16 iv = true -> LW (w_s w) ->
  W0 (w_s (fst (snd (inf_loop_h iv flush (w, hd))))).
Proof.
  intros iv flush w hd H16 L.
  pose proof (InflateHmBridge.hsim_loop iv flush w w hd (or_introl eq_refl)) as (_ & S).
  pose proof (inf_loop_lw iv flush w H16 L) as (_ & X).
  destruct S as [E|(l & E & _)]; rewrite E; [exact X|].
  unfold InflateHmBridge.wl. cbn [w_s]. unfold W0 in *. InflateLxsFrame.cbl. exact X.
Qed.

(** the leave keeps wrap and flags (DU/ZtKeepQ's uw_wq / ileave_wq texts, for this pair; spec/zmodel cannot load
    DU, so the monad inversion is restated) *)
Lemma mbind_ret_inv_w : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b, Prog.mbind m f = Prog.MRet b ->
  exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a|bs k|c|k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

Definition wf (s : inflate_state) : Z * Z := (is_wrap s, is_flags s).

Lemma uw_wf : forall St (hooks : zhooks St) s src e c g s' g',
  updatewindow hooks s src e c g = Prog.MRet (Some s', g') -> wf s' = wf s.
Proof.
  intros St hooks s src e c g s' g' E. unfold updatewindow, sbind in E. apply mbind_ret_inv_w in E.
  destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  assert (H1 : forall s1, so = Some s1 -> wf s1 = wf s).
  { intros s1 ->. destruct (is_window_blk s) as [b|].
    - unfold sret in E1. injection E1 as <- _. reflexivity.
    - unfold sbind in E1. apply mbind_ret_inv_w in E1. destruct E1 as ([r g2] & _ & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. destruct r as [[b gr]|]; [injection E1 as <- _; reflexivity| discriminate E1]. }
  destruct so as [s1|]; [| unfold sret in E2; discriminate E2].
  specialize (H1 s1 eq_refl). rewrite <- H1. cbv zeta in E2.
  set (s2 := if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1) in E2.
  assert (H2 : wf s2 = wf s1) by (subst s2; destruct (is_wsize s1 =? 0); reflexivity).
  clearbody s2. rewrite <- H2.
  repeat (match type of E2 with context [if ?b then _ else _] => destruct b end).
  all: unfold sret in E2; injection E2 as <- _; reflexivity.
Qed.

Lemma ileave_wf : forall St (hooks : zhooks St) flush w g s' zr g',
  inf_leave_h hooks flush w g = Prog.MRet ((s', zr), g') -> wf s' = wf (w_s w).
Proof.
  intros St hooks flush w g s' zr g' E. unfold inf_leave_h, RESTORE in E. cbv zeta in E.
  match type of E with context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota in E.
  all: unfold sbind in E; apply mbind_ret_inv_w in E; destruct E as ([so g1] & E1 & E2); cbv beta in E2; cbn [fst snd] in E2.
  all: destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _.
  all: match type of E1 with context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  all: first [ apply uw_wf in E1; rewrite E1; reflexivity
             | unfold sret in E1; injection E1 as <- _; reflexivity
             | reflexivity ].
Qed.

(** W0 through inflate_hm (DU/ZtKeepQ.ihm_carw's skeleton: the entry's TYPE -> TYPEDO, the header loop, the leave) *)
Theorem w0_inflate_h : forall iv {St} (hooks : zhooks St) s zc flush hd g s' zr hd' g',
  inflate_hm iv hooks s zc flush hd g = Prog.MRet (((s', zr), hd'), g') ->
  iv_16 iv = true -> InflateLxsFrame.LXN s -> W0 s -> W0 s'.
Proof.
  intros iv St hooks s zc flush hd g s' zr hd' g' E H16 L H. unfold inflate_hm in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _ _; exact H|].
  cbv zeta in E.
  set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s) in E.
  assert (L1 : LW s1).
  { subst s1. split; [exact (InflateLxsFrame.lxn_sent s L)|].
    destruct (is_mode s =? TYPE); [unfold W0 in *; InflateLxsFrame.cbl; exact H| exact H]. }
  clearbody s1.
  match type of E with context [inf_loop_h ?iv0 ?fl ?x] =>
    pose proof (loop_h_w0 iv0 fl (fst x) (snd x) H16 L1) as K; cbn [fst snd] in K;
    destruct (inf_loop_h iv0 fl x) as [stop [w1 hd1]] end.
  cbn [fst snd] in K.
  destruct stop; cbv beta iota in E.
  all: first [ unfold sret in E; injection E as <- _ _ _; exact K
             | unfold sbind in E; apply mbind_ret_inv_w in E; destruct E as ([[s2 zr2] g2] & E2 & E3);
               cbv beta in E3; cbn [fst snd] in E3; unfold sret in E3; injection E3 as <- _ _ _;
               pose proof (ileave_wf _ _ _ _ _ _ _ _ E2) as F; unfold wf in F; injection F as F1 F2;
               unfold W0 in *; rewrite F1, F2; exact K ].
Qed.

(** the form the arms call: from the carrier *)
Theorem w0_inflate_car : forall iv {St} (hooks : zhooks St) s zc flush hd g s' zr hd' g',
  inflate_hm iv hooks s zc flush hd g = Prog.MRet (((s', zr), hd'), g') ->
  iv_16 iv = true -> CAR s -> W0 s -> W0 s'.
Proof.
  intros iv St hooks s zc flush hd g s' zr hd' g' E H16 C H.
  pose proof C as (_ & _ & _ & _ & LX).
  exact (w0_inflate_h iv hooks s zc flush hd g s' zr hd' g' E H16
           (proj1 (proj1 (InflateCarInflate.lxsw_split s) LX)) H).
Qed.
