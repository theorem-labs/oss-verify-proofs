(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bFinS — S2 at every flush, Z_FINISH included (pc-inflate,           ;        I4b)

    A slow session whose calls carry any flushes runs alike with the same session whose Z_FINISH calls are made at
    Z_NO_FLUSH instead ([fixfl]), up to two things: a Z_FINISH call may answer Z_BUF_ERROR where the other answers Z_OK,
    and once a Z_FINISH call stopped past CHECK without a window, the two states differ in the window fields only
    (ZL2/I4bFinW, ZL2/I4bFin). [HR] is that relation on handles (with each handle's window pointer backed by a window
    block); [sim_step] is one call, [run_fin] the session, and [S2_finalWA] S2 at every flush, from ZL2/I4bS2n's
    S2_finalWF on the fixed session. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRet.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFlush.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2k.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2n.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition fixfl (fl : Z) : Z := if fl =? Z_FINISH then Z_NO_FLUSH else fl.

Lemma fixfl_cases : forall fl, (fl <> Z_FINISH /\ fixfl fl = fl) \/ (fl = Z_FINISH /\ fixfl fl = Z_NO_FLUSH).
Proof.
  intros fl. unfold fixfl. destruct (Z.eqb_spec fl Z_FINISH) as [E | E];
    [right; split; [exact E | reflexivity] | left; split; [exact E | reflexivity]].
Qed.

Lemma fixfl_nofin : forall fl, fixfl fl <> Z_FINISH.
Proof. intros fl. unfold fixfl. destruct (Z.eqb_spec fl Z_FINISH) as [E | E]; [discriminate | exact E]. Qed.

(** ** Loop facts *)

Lemma iterK_win : forall n fl w,
  match iterK_nat n (stepf ivar_slow fl) w with
  | inl a => is_window_blk (w_s a) = is_window_blk (w_s w)
  | inr (SLeave, v) => is_window_blk (w_s v) = is_window_blk (w_s w)
  | inr (SRet _, _) => True
  end.
Proof.
  induction n as [|n IH]; intros fl w; cbn [iterK_nat]; [reflexivity|].
  rewrite (stepf_eq ivar_slow fl w).
  destruct (dispatch ivar_slow fl w) as [[] a | a | rc a] eqn:E.
  - pose proof (IH fl a) as I. destruct (WIN_dispatch fl w) as [W1 _]. destruct (W1 a E) as (_ & Wb & _).
    destruct (iterK_nat n (stepf ivar_slow fl) a) as [a' | [[|rc'] v]]; [| | exact I]; rewrite I; exact Wb.
  - destruct (WIN_dispatch fl w) as [_ W2]. destruct (W2 a E) as (_ & Wb & _). exact Wb.
  - exact I.
Qed.

Lemma loop_win : forall fl w V', inf_loop ivar_slow fl w = (SLeave, V') ->
  is_window_blk (w_s V') = is_window_blk (w_s w).
Proof.
  intros fl w V' E. unfold inf_loop in E. rewrite iterZ_nat in E.
  pose proof (iterK_win (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) fl w) as I.
  unfold stepf in I.
  destruct (iterK_nat _ _ w) as [a | [[|rc] v]]; injection E; intros; subst; first [exact I | discriminate].
Qed.

Lemma iterK_post_leave : forall n iv fl w, PostM (is_mode (w_s w)) ->
  match iterK_nat n (stepf iv fl) w with inl _ => True | inr (st, _) => st = SLeave end.
Proof.
  induction n as [|n IH]; intros iv fl w HM; cbn [iterK_nat]; [exact I|].
  rewrite (stepf_eq iv fl w). destruct (dispatch iv fl w) as [[] a | a | rc a] eqn:E.
  - apply IH. right; right; right. exact (post_run iv fl w a HM E).
  - reflexivity.
  - exfalso. exact (post_noret iv fl w rc a HM E).
Qed.

Lemma loop_post_leave : forall iv fl w, PostM (is_mode (w_s w)) -> fst (inf_loop iv fl w) = SLeave.
Proof.
  intros iv fl w HM. unfold inf_loop. rewrite iterZ_nat.
  pose proof (iterK_post_leave (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) iv fl w HM) as I.
  unfold stepf in I. destruct (iterK_nat _ _ w) as [a | [st v]]; [reflexivity | exact I].
Qed.

Lemma slow_ret_rc : forall fl w rc y, inf_loop ivar_slow fl w = (SRet rc, y) -> RCODE rc.
Proof.
  intros fl w rc y E. destruct (inf_loop_cases ivar_slow fl w (SRet rc) y E)
    as [(D & _) | [(rc' & D & u & _ & Ed) | (D & _)]]; try discriminate D.
  injection D as D. subst. exact (RETRET_dispatch ivar_slow fl u _ y Ed).
Qed.

(** ** The call start and the exit *)

Lemma isc_post : forall s, PostM (is_mode s) -> inflateStateCheck s = false.
Proof. intros s [M | [M | [M | M]]]; unfold inflateStateCheck; rewrite M; reflexivity. Qed.

Lemma cs_wblk : forall s zc, is_window_blk (w_s (call_start s zc)) = is_window_blk s.
Proof. intros s zc. unfold call_start. destruct (is_mode s =? TYPE); reflexivity. Qed.

Lemma cs_EQW : forall s t zc, WD s t -> is_mode s <> TYPE -> EQW (call_start s zc) (call_start t zc).
Proof.
  intros s t zc H M. rewrite <- H. generalize (winof t) as W. intros [a b c0 d e]. clear H.
  destruct s as [m0 l0 wr0 hd0 fg0 dm0 ck0 tt0 he0 wb0 ws0 wh0 wn0 wi0 wbl0 ho0 bi0 le0 of0 ex0 lc0 dc0 lb0 db0 nc0 nl0
                 nd0 hv0 nx0 ln0 wk0 cd0 sa0 ba0 wa0 sb0].
  cbn [is_mode] in M. unfold call_start. cbn [swin iset_window_blk iset_window iset_wnext iset_whave iset_wsize is_mode
    wv_size wv_have wv_next wv_win wv_blk].
  rewrite (proj2 (Z.eqb_neq _ _) M).
  split; [reflexivity|]. split; [reflexivity|]. unfold WD. cbn. reflexivity.
Qed.

Lemma leave_shape : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  (ans = None /\ asked <> None /\ is_window_blk (w_s w) = None /\ zr_rc zr = Z_MEM_ERROR)
  \/ exists s', WD (w_s (RESTORE w)) s' /\ leave_tail fl s' (w_c (RESTORE w)) (w_r (RESTORE w)) = (s1, zr)
       /\ (asked = None -> is_window_blk s' = is_window_blk (w_s w))
       /\ (asked <> None -> is_window_blk (w_s w) = None /\ exists b g, ans = Some (b, g) /\ is_window_blk s' = Some b).
Proof.
  intros ans fl w s1 zr asked H. unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need fl _ _ _).
  - destruct (is_window_blk (w_s (RESTORE w))) as [b|] eqn:Wb.
    + injection H as H <-. right. eexists. split; [| split; [exact H | split]].
      * apply WD_uw_core.
      * intros _. rewrite uw_core_wblk. reflexivity.
      * intros X. exfalso. apply X. reflexivity.
    + destruct ans as [[b g]|].
      * injection H as H <-. right. eexists. split; [| split; [exact H | split]].
        -- exact (WD_trans _ _ _ (WD_uw_fresh _ b g) (WD_uw_core _ _ _ _)).
        -- intros X. exfalso. discriminate X.
        -- intros _. split; [exact Wb|]. exists b, g. split; [reflexivity|]. rewrite uw_core_wblk. reflexivity.
      * injection H as _ <- <-. left. split; [reflexivity|]. split; [discriminate|]. split; [exact Wb | reflexivity].
  - injection H as H <-. right. exists (w_s (RESTORE w)). split; [apply WD_refl|]. split; [exact H|].
    split; [intros _; reflexivity | intros X; exfalso; apply X; reflexivity].
Qed.

(** leave_need at Z_FINISH is leave_need at Z_NO_FLUSH, except after CHECK (and before BAD) *)
Lemma ln_finish : forall s c r, leave_need Z_FINISH s c r = leave_need Z_NO_FLUSH s c r
  \/ (CHECK <= is_mode s < BAD /\ leave_need Z_FINISH s c r = false /\ leave_need Z_NO_FLUSH s c r = true
      /\ is_wsize s = 0).
Proof.
  intros s c r. unfold leave_need. change (Z_FINISH =? Z_FINISH) with true. change (Z_NO_FLUSH =? Z_FINISH) with false.
  cbn [negb]. rewrite !orb_false_r, !orb_true_r, andb_true_r.
  destruct (is_wsize s =? 0) eqn:W; cbn [negb orb]; [| left; reflexivity].
  destruct (ir_out r =? ic_avail_out c); cbn [negb andb]; [left; reflexivity|].
  destruct (is_mode s <? BAD) eqn:B; cbn [andb]; [| left; reflexivity].
  destruct (is_mode s <? CHECK) eqn:C; [left; reflexivity|]. right.
  apply Z.ltb_lt in B. apply Z.ltb_ge in C. apply Z.eqb_eq in W.
  split; [lia|]. split; [reflexivity|]. split; [reflexivity | exact W].
Qed.

Lemma leave_tail_fst : forall fl1 fl2 s c r, fst (leave_tail fl1 s c r) = fst (leave_tail fl2 s c r).
Proof.
  intros fl1 fl2 s c r. unfold leave_tail. cbv zeta.
  destruct (negb (Z.land (is_wrap (iset_total s (wrap64 (is_total s + (ir_out r - ic_avail_out c))))) 4 =? 0)
            && negb ((ir_out r - ic_avail_out c) =? 0)); reflexivity.
Qed.

(** The exit, branch by branch (stated as equations, so that no hypothesis is reduced through inf_leave_p: the
    kernel's re-check of such reductions was slow). *)
Lemma ilp_nl : forall ans fl w, leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) = false ->
  inf_leave_p ans fl w = (leave_tail fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)), None).
Proof. intros ans fl w H. unfold inf_leave_p. cbv zeta. rewrite H. reflexivity. Qed.

Lemma ilp_blk : forall ans fl w b, leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) = true ->
  is_window_blk (w_s (RESTORE w)) = Some b ->
  inf_leave_p ans fl w
    = (leave_tail fl (uw_core (w_s (RESTORE w)) (ic_outbuf (w_c (RESTORE w))) (ic_next_out (w_c (RESTORE w)))
                        ((ir_out (w_r (RESTORE w)) - ic_avail_out (w_c (RESTORE w)))))
         (w_c (RESTORE w)) (w_r (RESTORE w)), None).
Proof. intros ans fl w b H Wb. unfold inf_leave_p. cbv zeta. rewrite H, Wb. reflexivity. Qed.

Lemma ilp_ask : forall fl w b g, leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) = true ->
  is_window_blk (w_s (RESTORE w)) = None ->
  inf_leave_p (Some (b, g)) fl w
    = (leave_tail fl (uw_core (uw_fresh (w_s (RESTORE w)) b g) (ic_outbuf (w_c (RESTORE w)))
                        (ic_next_out (w_c (RESTORE w))) ((ir_out (w_r (RESTORE w)) - ic_avail_out (w_c (RESTORE w)))))
         (w_c (RESTORE w)) (w_r (RESTORE w)), Some (mul32 (shl32 1 (is_wbits (w_s (RESTORE w)))) 1)).
Proof. intros fl w b g H Wb. unfold inf_leave_p. cbv zeta. rewrite H, Wb. reflexivity. Qed.

Lemma ilp_mem : forall fl w, leave_need fl (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) = true ->
  is_window_blk (w_s (RESTORE w)) = None ->
  inf_leave_p None fl w
    = ((iset_mode (w_s (RESTORE w)) MEM, zret_of_icall (w_c (RESTORE w)) Z_MEM_ERROR),
       Some (mul32 (shl32 1 (is_wbits (w_s (RESTORE w)))) 1)).
Proof. intros fl w H Wb. unfold inf_leave_p. cbv zeta. rewrite H, Wb. reflexivity. Qed.

(** pairs without reducing their components (the kernel's re-check of [fst (leave_tail ..)] against a reduced form
    unfolds leave_tail: slow) *)
Lemma pair_split : forall {A B C} (x : A * B) (y : C) a b c, (x, y) = ((a, b), c) -> x = (a, b) /\ y = c.
Proof. intros A B C x y a b c H. injection H as H1 H2. split; assumption. Qed.

Lemma pair_eq_inv : forall {A B} (a a' : A) (b b' : B), (a, b) = (a', b') -> a = a' /\ b = b'.
Proof. intros A B a a' b b' H. injection H as H1 H2. split; assumption. Qed.

Lemma lt_fst_eq : forall fl1 fl2 s c r s1 z1 s2 z2,
  leave_tail fl1 s c r = (s1, z1) -> leave_tail fl2 s c r = (s2, z2) -> s1 = s2.
Proof.
  intros fl1 fl2 s c r s1 z1 s2 z2 H1 H2. pose proof (leave_tail_fst fl1 fl2 s c r) as E. rewrite H1, H2 in E. exact E.
Qed.

(** Two exits from one state with the same leave_need: the same window question; with the same answer, the same
    state. *)
Lemma leave_same_branch : forall ansF ansN flF flN w s1F zF aF s1N zN aN,
  leave_need flF (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w))
    = leave_need flN (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) ->
  inf_leave_p ansF flF w = ((s1F, zF), aF) -> inf_leave_p ansN flN w = ((s1N, zN), aN) ->
  aF = aN /\ (ansF = ansN -> s1F = s1N).
Proof.
  intros ansF ansN flF flN w s1F zF aF s1N zN aN LN PF PN.
  destruct (leave_need flN (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w))) eqn:LNN.
  - destruct (is_window_blk (w_s (RESTORE w))) as [b|] eqn:Wb.
    + rewrite (ilp_blk ansF flF w b LN Wb) in PF. rewrite (ilp_blk ansN flN w b LNN Wb) in PN.
      destruct (pair_split _ _ _ _ _ PF) as (TF & AF). destruct (pair_split _ _ _ _ _ PN) as (TN & AN).
      split; [rewrite <- AF, <- AN; reflexivity|]. intros _. exact (lt_fst_eq _ _ _ _ _ _ _ _ _ TF TN).
    + destruct ansF as [[bF gF]|]; destruct ansN as [[bN gN]|].
      * rewrite (ilp_ask flF w bF gF LN Wb) in PF. rewrite (ilp_ask flN w bN gN LNN Wb) in PN.
        destruct (pair_split _ _ _ _ _ PF) as (TF & AF). destruct (pair_split _ _ _ _ _ PN) as (TN & AN).
        split; [rewrite <- AF, <- AN; reflexivity|]. intros E. injection E as <- <-.
        exact (lt_fst_eq _ _ _ _ _ _ _ _ _ TF TN).
      * rewrite (ilp_ask flF w bF gF LN Wb) in PF. rewrite (ilp_mem flN w LNN Wb) in PN.
        destruct (pair_split _ _ _ _ _ PF) as (TF & AF). destruct (pair_split _ _ _ _ _ PN) as (TN & AN).
        split; [rewrite <- AF, <- AN; reflexivity | intros E; discriminate E].
      * rewrite (ilp_mem flF w LN Wb) in PF. rewrite (ilp_ask flN w bN gN LNN Wb) in PN.
        destruct (pair_split _ _ _ _ _ PF) as (TF & AF). destruct (pair_split _ _ _ _ _ PN) as (TN & AN).
        split; [rewrite <- AF, <- AN; reflexivity | intros E; discriminate E].
      * rewrite (ilp_mem flF w LN Wb) in PF. rewrite (ilp_mem flN w LNN Wb) in PN.
        destruct (pair_split _ _ _ _ _ PF) as (TF & AF). destruct (pair_split _ _ _ _ _ PN) as (TN & AN).
        split; [rewrite <- AF, <- AN; reflexivity|]. intros _.
        rewrite TF in TN. exact (proj1 (pair_eq_inv _ _ _ _ TN)).
  - rewrite (ilp_nl ansF flF w LN) in PF. rewrite (ilp_nl ansN flN w LNN) in PN.
    destruct (pair_split _ _ _ _ _ PF) as (TF & AF). destruct (pair_split _ _ _ _ _ PN) as (TN & AN).
    split; [rewrite <- AF, <- AN; reflexivity|]. intros _. exact (lt_fst_eq _ _ _ _ _ _ _ _ _ TF TN).
Qed.

(** ** One call *)

Section Sim.
Context {ptr : Type}.

Definition I1 (i : istate ptr) : Prop := ii_w i <> None -> is_window_blk (ii_x i) <> None.

Definition HR (iF iN : istate ptr) : Prop :=
  I1 iF /\ I1 iN
  /\ (iF = iN \/ (ii_z iF = ii_z iN /\ ii_s iF = ii_s iN /\ WD (ii_x iF) (ii_x iN) /\ PostM (is_mode (ii_x iF)))).

Definition GOODC (c : Z) : Prop := c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END.

Definition CREL (cF cN : Z) : Prop := cF = cN \/ (cF = Z_BUF_ERROR /\ cN = Z_OK).

Lemma zstep_effI : forall iv (i : istate ptr) inb ao pw jw fl, izc_ok inb ao = true ->
  exists ans s1 zr asked w',
    zstep iv i inb ao (Some (pw, jw)) fl
      = (mkIState s1 (zr_strm zr) (ii_s i) w', zr_consumed zr, zr_output zr, zr_rc zr, imsg (zs_msg (zr_strm zr)))
    /\ inflate_p iv ans (ii_x i) (izc i inb ao) fl = ((s1, zr), asked)
    /\ ((ii_w i <> None /\ ans = None /\ w' = ii_w i)
        \/ (ii_w i = None /\ ans = Some (IB_WINDOW, jorc jw) /\ asked <> None /\ w' = Some pw)
        \/ (ii_w i = None /\ ans = None /\ asked = None /\ w' = None)).
Proof.
  intros iv i inb ao pw jw fl Hok. unfold zstep. rewrite Hok. cbn [negb].
  destruct (inflate_p iv None (ii_x i) (izc i inb ao) fl) as [[s0 zr0] asked0] eqn:E0.
  destruct (ii_w i) as [w|] eqn:Ew.
  - exists None, s0, zr0, asked0, (Some w). split; [reflexivity|]. split; [exact E0|].
    left. split; [discriminate|]. split; reflexivity.
  - cbn [snd fst]. destruct asked0 as [k|].
    + destruct (inflate_p iv (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) fl) as [[s1 zr1] asked1] eqn:E1.
      exists (Some (IB_WINDOW, jorc jw)), s1, zr1, asked1, (Some pw). split; [reflexivity|]. split; [exact E1|].
      right; left. split; [reflexivity|]. split; [reflexivity|]. split; [| reflexivity].
      pose proof (asked_indep iv (Some (IB_WINDOW, jorc jw)) None (ii_x i) (izc i inb ao) fl) as AI.
      rewrite E1, E0 in AI. cbn [snd] in AI. rewrite AI. discriminate.
    + exists None, s0, zr0, None, None. split; [reflexivity|]. split; [exact E0|].
      right; right. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

Definition CASE (i : istate ptr) (ans : option (blk * (Z -> Z))) (asked : option Z) (w' : option ptr)
    (pw : ptr) (jw : list Z) : Prop :=
  (ii_w i <> None /\ ans = None /\ w' = ii_w i)
  \/ (ii_w i = None /\ ans = Some (IB_WINDOW, jorc jw) /\ asked <> None /\ w' = Some pw)
  \/ (ii_w i = None /\ ans = None /\ asked = None /\ w' = None).

(** The exit after the loop's leave at [sV], when the loop kept the block: never MEM, a leave_tail of a state equal
    to the leave state outside the window fields, and the new handle's pointer backed by a block. *)
Lemma call_out : forall (i : istate ptr) ans s1 zr asked w' pw jw fl sV,
  I1 i -> is_window_blk (w_s sV) = is_window_blk (ii_x i) ->
  inf_leave_p ans fl sV = ((s1, zr), asked) -> CASE i ans asked w' pw jw ->
  exists s', WD (w_s (RESTORE sV)) s' /\ leave_tail fl s' (w_c (RESTORE sV)) (w_r (RESTORE sV)) = (s1, zr)
    /\ (w' <> None -> is_window_blk s1 <> None).
Proof.
  intros i ans s1 zr asked w' pw jw fl sV HI Wb El Hc.
  destruct (leave_shape ans fl sV s1 zr asked El) as [(A1 & A2 & A3 & _) | (s' & W' & L' & B1 & B2)].
  - exfalso. destruct Hc as [(Hw & _ & _) | [(_ & Ha & _) | (_ & _ & Hk & _)]].
    + apply (HI Hw). rewrite <- Wb. exact A3.
    + rewrite A1 in Ha. discriminate Ha.
    + exact (A2 Hk).
  - exists s'. split; [exact W'|]. split; [exact L'|].
    destruct (leave_tail_keep _ _ _ _ _ _ L') as (_ & K2 & _). rewrite K2.
    destruct Hc as [(Hw & Ha & ->) | [(_ & Ha & Hk & ->) | (_ & _ & _ & ->)]].
    + intros _. destruct asked as [k|].
      * destruct (B2 ltac:(discriminate)) as (_ & b & g & Hb & _). rewrite Ha in Hb. discriminate Hb.
      * rewrite (B1 eq_refl), Wb. exact (HI Hw).
    + intros _. destruct (B2 Hk) as (_ & b & g & _ & Eb). rewrite Eb. discriminate.
    + intros X. exfalso. apply X. reflexivity.
Qed.

(** two calls from states equal outside the window fields, past CHECK *)
Lemma sim_post : forall (iF iN : istate ptr) inb ao pw jw fl ansF s1F zF aF wF ansN s1N zN aN wN,
  I1 iF -> I1 iN -> ii_z iF = ii_z iN -> ii_s iF = ii_s iN -> WD (ii_x iF) (ii_x iN) -> PostM (is_mode (ii_x iF)) ->
  inflate_p ivar_slow ansF (ii_x iF) (izc iF inb ao) fl = ((s1F, zF), aF) ->
  inflate_p ivar_slow ansN (ii_x iN) (izc iN inb ao) (fixfl fl) = ((s1N, zN), aN) ->
  CASE iF ansF aF wF pw jw -> CASE iN ansN aN wN pw jw ->
  zr_consumed zF = zr_consumed zN /\ zr_output zF = zr_output zN /\ CREL (zr_rc zF) (zr_rc zN)
  /\ HR (mkIState s1F (zr_strm zF) (ii_s iF) wF) (mkIState s1N (zr_strm zN) (ii_s iN) wN).
Proof.
  intros iF iN inb ao pw jw fl ansF s1F zF aF wF ansN s1N zN aN wN I1F I1N Ez Es Wd Pm PF PN CF CN.
  assert (Ezc : izc iN inb ao = izc iF inb ao) by (unfold izc; rewrite Ez; reflexivity). rewrite Ezc in PN.
  set (zc := izc iF inb ao) in *.
  assert (MF : is_mode (ii_x iF) <> TYPE) by (destruct Pm as [M | [M | [M | M]]]; rewrite M; discriminate).
  assert (PmN : PostM (is_mode (ii_x iN))) by (rewrite (WD_mode _ _ Wd); exact Pm).
  rewrite (inflate_p_unf ivar_slow ansF (ii_x iF) zc fl (isc_post _ Pm)) in PF.
  rewrite (inflate_p_unf ivar_slow ansN (ii_x iN) zc (fixfl fl) (isc_post _ PmN)) in PN.
  pose proof (cs_EQW (ii_x iF) (ii_x iN) zc Wd MF) as E0.
  assert (P0 : PostM (is_mode (w_s (call_start (ii_x iF) zc)))) by (rewrite cs_mode; [exact Pm | exact MF]).
  destruct (loop_post ivar_slow fl (fixfl fl) _ _ E0 P0) as (L1 & L2 & L3).
  pose proof (loop_post_leave ivar_slow fl _ P0) as LF.
  destruct (inf_loop ivar_slow fl (call_start (ii_x iF) zc)) as [stF VF] eqn:ELF.
  destruct (inf_loop ivar_slow (fixfl fl) (call_start (ii_x iN) zc)) as [stN VN] eqn:ELN.
  cbn [fst snd] in L1, L2, L3, LF. subst stF. subst stN. cbv beta iota in PF, PN.
  assert (WbF : is_window_blk (w_s VF) = is_window_blk (ii_x iF)) by (rewrite (loop_win _ _ _ ELF); apply cs_wblk).
  assert (WbN : is_window_blk (w_s VN) = is_window_blk (ii_x iN)) by (rewrite (loop_win _ _ _ ELN); apply cs_wblk).
  destruct (call_out iF ansF s1F zF aF wF pw jw fl VF I1F WbF PF CF) as (sF' & WF' & LTF & IF').
  destruct (call_out iN ansN s1N zN aN wN pw jw (fixfl fl) VN I1N WbN PN CN) as (sN' & WN' & LTN & IN').
  destruct (EQW_RESTORE VF VN L2) as (Rc & Rr & Rs).
  rewrite <- Rc, <- Rr in LTN.
  assert (Wd' : WD sF' sN') by exact (WD_trans _ _ _ (WD_sym _ _ WF') (WD_trans _ _ _ Rs WN')).
  assert (Hfl : fl = fixfl fl \/ (fl = Z_FINISH /\ fixfl fl = Z_NO_FLUSH)).
  { destruct (fixfl_cases fl) as [(_ & E) | E]; [left; symmetry; exact E | right; exact E]. }
  destruct (leave_tail_cmp fl (fixfl fl) sF' sN' (w_c (RESTORE VF)) (w_r (RESTORE VF)) Wd' Hfl)
    as (T1 & T2 & T3 & T4 & T5 & T6).
  rewrite LTF in T1, T2, T3, T4, T5, T6. rewrite LTN in T1, T2, T3, T4, T5. cbn [fst snd] in T1, T2, T3, T4, T5, T6.
  split; [exact T3|]. split; [exact T4|]. split; [exact T5|].
  split; [exact IF'|]. split; [exact IN'|]. right. cbn [ii_z ii_s ii_x].
  split; [exact T2|]. split; [exact Es|]. split; [exact T1|].
  rewrite T6, (WD_mode _ _ WF'). exact L3.
Qed.

(** the same handle, one call at Z_FINISH against the same call at Z_NO_FLUSH (or the same flush) *)
Lemma sim_same : forall (i : istate ptr) inb ao pw jw fl ansF s1F zF aF wF ansN s1N zN aN wN,
  I1 i ->
  inflate_p ivar_slow ansF (ii_x i) (izc i inb ao) fl = ((s1F, zF), aF) ->
  inflate_p ivar_slow ansN (ii_x i) (izc i inb ao) (fixfl fl) = ((s1N, zN), aN) ->
  CASE i ansF aF wF pw jw -> CASE i ansN aN wN pw jw ->
  ~ GOODC (zr_rc zN)
  \/ (zr_consumed zF = zr_consumed zN /\ zr_output zF = zr_output zN /\ CREL (zr_rc zF) (zr_rc zN)
      /\ HR (mkIState s1F (zr_strm zF) (ii_s i) wF) (mkIState s1N (zr_strm zN) (ii_s i) wN)).
Proof.
  intros i inb ao pw jw fl ansF s1F zF aF wF ansN s1N zN aN wN HI PF PN CF CN.
  set (zc := izc i inb ao) in *.
  destruct (inflateStateCheck (ii_x i)) eqn:Hck.
  { left. unfold inflate_p in PN. rewrite Hck in PN. injection PN as _ <- _.
    unfold GOODC. cbn. intros [X | [X | X]]; discriminate X. }
  rewrite (inflate_p_unf ivar_slow ansF (ii_x i) zc fl Hck) in PF.
  rewrite (inflate_p_unf ivar_slow ansN (ii_x i) zc (fixfl fl) Hck) in PN.
  assert (EL0 : inf_loop ivar_slow fl (call_start (ii_x i) zc) = inf_loop ivar_slow (fixfl fl) (call_start (ii_x i) zc)).
  { destruct (fixfl_cases fl) as [(_ & ->) | (-> & ->)]; [reflexivity | apply inf_loop_finish]. }
  rewrite EL0 in PF.
  destruct (inf_loop ivar_slow (fixfl fl) (call_start (ii_x i) zc)) as [[|rc] V'] eqn:EL.
  2: { left. cbv beta iota in PN. injection PN as _ <- _. cbn [zr_rc zret_of_icall].
       pose proof (slow_ret_rc _ _ _ _ EL) as R. unfold RCODE in R. unfold GOODC.
       intros [X | [X | X]]; destruct R as [R | [R | R]]; rewrite R in X; discriminate X. }
  cbv beta iota in PF, PN.
  assert (Wb : is_window_blk (w_s V') = is_window_blk (ii_x i)) by (rewrite (loop_win _ _ _ EL); apply cs_wblk).
  destruct (call_out i ansF s1F zF aF wF pw jw fl V' HI Wb PF CF) as (sF' & WF' & LTF & IF').
  destruct (call_out i ansN s1N zN aN wN pw jw (fixfl fl) V' HI Wb PN CN) as (sN' & WN' & LTN & IN').
  set (sR := w_s (RESTORE V')) in *. set (cR := w_c (RESTORE V')) in *. set (rR := w_r (RESTORE V')) in *.
  assert (Hfl : fl = fixfl fl \/ (fl = Z_FINISH /\ fixfl fl = Z_NO_FLUSH)).
  { destruct (fixfl_cases fl) as [(_ & E) | E]; [left; symmetry; exact E | right; exact E]. }
  assert (Wd' : WD sF' sN') by exact (WD_trans _ _ _ (WD_sym _ _ WF') WN').
  destruct (leave_tail_cmp fl (fixfl fl) sF' sN' cR rR Wd' Hfl) as (T1 & T2 & T3 & T4 & T5 & T6).
  rewrite LTF in T1, T2, T3, T4, T5, T6. rewrite LTN in T1, T2, T3, T4, T5. cbn [fst snd] in T1, T2, T3, T4, T5, T6.
  right. split; [exact T3|]. split; [exact T4|]. split; [exact T5|].
  split; [exact IF'|]. split; [exact IN'|].
  (* the two exits took the same branch (then the handles are the same), or a Z_FINISH exit past CHECK skipped
     the window update (then both are past CHECK) *)
  assert (LN : leave_need fl sR cR rR = leave_need (fixfl fl) sR cR rR
               \/ (CHECK <= is_mode sR < BAD /\ leave_need fl sR cR rR = false)).
  { destruct (fixfl_cases fl) as [(_ & ->) | (-> & ->)]; [left; reflexivity|].
    destruct (ln_finish sR cR rR) as [X | (X1 & X2 & _)]; [left; exact X | right; split; assumption]. }
  destruct LN as [LN | (LM & LN)].
  - left.
    (* the same leave_need: the same window question, so the same case, the same answer and the same state *)
    destruct (leave_same_branch ansF ansN fl (fixfl fl) V' s1F zF aF s1N zN aN LN PF PN) as (EA & ES).
    subst aN.
    assert (EAns : ansF = ansN /\ wF = wN).
    { destruct CF as [(F1 & F2 & F3) | [(F1 & F2 & F3 & F4) | (F1 & F2 & F3 & F4)]];
        destruct CN as [(N1 & N2 & N3) | [(N1 & N2 & N3 & N4) | (N1 & N2 & N3 & N4)]];
        try (exfalso; congruence); split; congruence. }
    destruct EAns as (EAn & <-). rewrite (ES EAn), T2. reflexivity.
  - (* a Z_FINISH exit past CHECK skipped the window update: both handles are past CHECK *)
    right. cbn [ii_z ii_s ii_x]. split; [exact T2|]. split; [reflexivity|]. split; [exact T1|].
    rewrite T6, (WD_mode _ _ WF'). fold sR. unfold PostM, CHECK, LENGTH, DONE, BAD in *. lia.
Qed.

Theorem sim_step : forall (iF iN : istate ptr) inb ao pw jw fl, HR iF iN ->
  let '(iF1, uF, oF, cF, _) := zstep ivar_slow iF inb ao (Some (pw, jw)) fl in
  let '(iN1, uN, oN, cN, _) := zstep ivar_slow iN inb ao (Some (pw, jw)) (fixfl fl) in
  ~ GOODC cN \/ (uF = uN /\ oF = oN /\ CREL cF cN /\ HR iF1 iN1).
Proof.
  intros iF iN inb ao pw jw fl (I1F & I1N & HD).
  destruct (izc_ok inb ao) eqn:Hok.
  2: { unfold zstep. rewrite Hok. cbn [negb]. right. split; [reflexivity|]. split; [reflexivity|].
       split; [left; reflexivity|]. split; [exact I1F|]. split; [exact I1N | exact HD]. }
  destruct (zstep_effI ivar_slow iF inb ao pw jw fl Hok) as (ansF & s1F & zF & aF & wF & EF & PF & CF).
  destruct (zstep_effI ivar_slow iN inb ao pw jw (fixfl fl) Hok) as (ansN & s1N & zN & aN & wN & EN & PN & CN).
  rewrite EF, EN. cbv beta iota.
  destruct HD as [<- | (Ez & Es & Wd & Pm)].
  - exact (sim_same iF inb ao pw jw fl ansF s1F zF aF wF ansN s1N zN aN wN I1F PF PN CF CN).
  - right. exact (sim_post iF iN inb ao pw jw fl ansF s1F zF aF wF ansN s1N zN aN wN I1F I1N Ez Es Wd Pm PF PN CF CN).
Qed.

(** ** The session *)

Definition fixop (o : @ziopF ptr) : @ziopF ptr := mkZIOpF (zf_extra o) (zf_ao o) (zf_alloc o) (fixfl (zf_fl o)).

Theorem run_fin : forall (ops : list (@ziopF ptr)) (iF iN : istate ptr) u iF' uF codesF outsF iN' uN codesN outsN,
  HR iF iN -> Forall (fun o => zf_alloc o <> None) ops ->
  zrun ivar_slow iF u ops = (iF', uF, codesF, outsF) ->
  zrun ivar_slow iN u (map fixop ops) = (iN', uN, codesN, outsN) ->
  Forall GOODC codesN ->
  uF = uN /\ outsF = outsN /\ Forall2 CREL codesF codesN.
Proof.
  induction ops as [|o ops IH]; intros iF iN u iF' uF codesF outsF iN' uN codesN outsN H Ha EF EN Hg.
  - cbn in EF, EN. injection EF as <- <- <- <-. injection EN as <- <- <- <-. split; [reflexivity|].
    split; [reflexivity | constructor].
  - inversion Ha as [|o' os' Ha1 Ha2]; subst.
    destruct (zf_alloc o) as [[pw jw]|] eqn:Al; [| contradiction].
    cbn [zrun map] in EF, EN. cbn [fixop zf_extra zf_ao zf_alloc zf_fl] in EN. rewrite Al in EF, EN.
    pose proof (sim_step iF iN (u ++ zf_extra o) (zf_ao o) pw jw (zf_fl o) H) as ST.
    destruct (zstep ivar_slow iF (u ++ zf_extra o) (zf_ao o) (Some (pw, jw)) (zf_fl o)) as [[[[i1 u1] o1] c1] m1].
    destruct (zstep ivar_slow iN (u ++ zf_extra o) (zf_ao o) (Some (pw, jw)) (fixfl (zf_fl o)))
      as [[[[j1 v1] p1] d1] n1].
    destruct (zrun ivar_slow i1 (skipn (Z.to_nat u1) (u ++ zf_extra o)) ops) as [[[i2 u2] c2] o2] eqn:R1.
    destruct (zrun ivar_slow j1 (skipn (Z.to_nat v1) (u ++ zf_extra o)) (map fixop ops)) as [[[j2 v2] d2] p2] eqn:R2.
    injection EF as <- <- <- <-. injection EN as <- <- <- <-.
    inversion Hg as [|? ? Hg1 Hg2]; subst.
    destruct ST as [X | (E1 & E2 & E3 & H1)]; [exfalso; exact (X Hg1)|]. subst v1 p1.
    destruct (IH i1 j1 _ i2 u2 c2 o2 j2 v2 d2 p2 H1 Ha2 R1 R2 Hg2) as (F1 & F2 & F3).
    split; [exact F1|]. split; [rewrite F2; reflexivity | constructor; [exact E3 | exact F3]].
Qed.

Lemma CREL_good : forall cs ds, Forall2 CREL cs ds -> Forall GOODC ds -> Forall GOODC cs.
Proof.
  intros cs ds H. induction H as [|c d cs ds Hc _ IH]; intros G; [constructor|].
  inversion G as [|? ? G1 G2]; subst. constructor; [| exact (IH G2)].
  destruct Hc as [-> | (-> & _)]; [exact G1 | right; left; reflexivity].
Qed.

Lemma CREL_end : forall cs ds, Forall2 CREL cs ds -> In Z_STREAM_END cs -> In Z_STREAM_END ds.
Proof.
  intros cs ds H. induction H as [|c d cs ds Hc _ IH]; intros Hin; [contradiction|].
  destruct Hin as [-> | Hin]; [left | right; exact (IH Hin)].
  destruct Hc as [<- | (X & _)]; [reflexivity | discriminate X].
Qed.

Lemma zfed_fix : forall ops, zfed (map fixop ops) = zfed ops.
Proof. intros ops. unfold zfed. rewrite map_map. reflexivity. Qed.
End Sim.

(** ** S2 at every flush *)

Definition S2W_stmtA {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (i' : istate ptr) (u codes outs : list Z),
    HStart WB i -> zsdecH i F x -> BaseD D i F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 32) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    zrun ivar_slow i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).

Theorem S2_finalWA : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall ptr : Type, (S2W_stmtA (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW T L ptr i F x ops i' u codes outs HS Hdec HB0 HFr HF Hfed Hao Hbnd Hal Erun.
  pose proof (S2_finalWF D WB HWB HDW T L ptr) as S2.
  destruct (zrun ivar_slow i [] (map fixop ops)) as [[[iN uN] codesN] outsN] eqn:EN.
  assert (Hfed' : exists rest, zfed (map fixop ops) ++ rest = F) by (rewrite zfed_fix; exact Hfed).
  (* U twin: S2_finalWF takes the sizes below 2^64 *)
  assert (Hao' : Forall (fun o => 0 < zf_ao o < 2 ^ 64) (map fixop ops)).
  { apply Forall_map. eapply Forall_impl; [| exact Hao]. intros o Ho. cbv beta in *. cbn [fixop zf_ao] in *. lia. }
  assert (Hbnd' : Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (map fixop ops)).
  { apply Forall_map. eapply Forall_impl; [| exact Hbnd]. intros o Ho. cbv beta in *. cbn [fixop zf_ao] in *. lia. }
  assert (Hal' : Forall (fun o => zf_alloc o <> None) (map fixop ops)).
  { apply Forall_map. eapply Forall_impl; [| exact Hal]. intros o Ho. exact Ho. }
  assert (Hfl' : Forall (fun o => zf_fl o <> Z_FINISH) (map fixop ops)).
  { apply Forall_map. apply Forall_forall. intros o _. apply fixfl_nofin. }
  destruct (S2 i F x (map fixop ops) iN uN codesN outsN HS Hdec HB0 HFr ltac:(clear - rtbud_ge__ HF; lia) Hfed' Hao' Hbnd' Hal'
              Hfl' EN)
    as (C1 & C2 & C3).
  assert (HR0 : HR i i).
  { destruct HS as (_ & _ & _ & _ & _ & _ & _ & Hw). split; [intros X; exfalso; exact (X Hw)|].
    split; [intros X; exfalso; exact (X Hw) | left; reflexivity]. }
  destruct (run_fin ops i i [] i' u codes outs iN uN codesN outsN HR0 Hal Erun EN C1) as (R1 & R2 & R3).
  subst uN outsN.
  split; [exact (CREL_good codes codesN R3 C1)|]. split; [exact C2|].
  intros Hin. rewrite <- (zfed_fix ops). exact (C3 (CREL_end codes codesN R3 Hin)).
Qed.

End RtBudS.
