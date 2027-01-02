(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueFeed — G4, part 1: the harness's per-chunk inflate loop ([inflate_feed]) from IH (          ,
                ).  Discharges RtGlueDefl's FEED hypothesis.  Reads no flush point (IH3's contexts (i) and (ii) only).

    The inflate session is tracked as an [irun] from inflateInit2 over harness-shaped calls: all bytes handed so far,
    the unread input, the output so far (a prefix of X by IH2), and Z_STREAM_END iff some call answered it.  The stall
    counter is bounded through [PROG] (IH3's conclusion): a run of calls that move nothing is at most 1 + K + 1 long
    (the piece-handing call, K calls, a Z_STREAM_END call), and K <= 1022.  The checks against the data are an
    abstract [EXP] with one hypothesis [HEXP], discharged per mode (whole-file / streaming-file).
    r9 (          ,           , RtGlueIface r9): the inflate facts are taken at a size class [PE] of the stream
    (IH2P / IH3P / IH4P), with [PE enc] and the data bound [rlen X + RT_PIECE_MAX < 2 ^ 64] as Section hypotheses;
    r8's IH gives every class (RtGlueIfaceP), the 64 inflate tops give enc64. *)

From Stdlib Require Import ZArith List Lia Bool Arith Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.J1FrameE1
  Core.ZL2.J1FrameE2 Core.ZL2.RtLoop Core.ZL2.RtGlueIface Core.ZL2.RtGlueFuel Core.ZL2.RtGlueDefl Core.ZL2.RtGlueIrun
  Core.ZL2.RtGlueJ1.
Import ListNotations.
Local Open Scope Z_scope.

Definition has_end (obs : list (Z * Z * Z)) : bool := existsb (fun c => c =? RZ_STREAM_END) (map obs_code obs).

Lemma has_end_in : forall obs, has_end obs = true <-> In RZ_STREAM_END (map obs_code obs).
Proof.
  intros obs. unfold has_end. rewrite existsb_exists. split.
  - intros [c [Hc E]]. apply Z.eqb_eq in E. subst. exact Hc.
  - intros H. exists RZ_STREAM_END. split; [exact H | apply Z.eqb_refl].
Qed.

Lemma has_end_snoc : forall obs rc used n, has_end (obs ++ [(rc, used, n)]) = has_end obs || (rc =? RZ_STREAM_END).
Proof. intros. unfold has_end. rewrite map_app, existsb_app. cbn. rewrite Bool.orb_false_r. reflexivity. Qed.

Lemma bytes_app_inv : forall a b, bytes (a ++ b) -> bytes a /\ bytes b.
Proof. intros a b H. apply Forall_app in H. exact H. Qed.

Lemma bytes_firstn : forall n a, bytes a -> bytes (firstn n a).
Proof. intros n a H. unfold bytes in *. rewrite <- (firstn_skipn n a) in H. apply Forall_app in H. apply H. Qed.

(** r5's feeding discipline [ifeed_ok] along the loop: it holds of the empty session, and one more op keeps it
    when its piece is at most RT_PIECE_MAX bytes and is handed only on empty unread input. *)
Lemma ifeed_ok_nil : forall zo s0, ifeed_ok zo s0 [].
Proof.
  intros zo s0. split; [apply Forall_nil|]. intros ops1 o ops2 E. exfalso. destruct ops1; discriminate E.
Qed.

Lemma ifeed_ok_snoc : forall zo s0 ops o, ifeed_ok zo s0 ops -> rlen (io_extra o) <= RT_PIECE_MAX ->
  (io_extra o <> [] -> snd (fst (fst (irun zo s0 [] ops))) = []) -> ifeed_ok zo s0 (ops ++ [o]).
Proof.
  intros zo s0 ops o (F1 & F2) Ho Hu. split.
  - apply Forall_app. split; [exact F1 | apply Forall_cons; [exact Ho | apply Forall_nil]].
  - intros ops1 o' ops2 E Hx. destruct ops2 as [| y ys] using rev_ind.
    + apply app_inj_tail in E. destruct E as (-> & ->). exact (Hu Hx).
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E. destruct E as (E & _).
      exact (F2 ops1 o' ys E Hx).
Qed.

Section Feed.
Variables (zo : zops) (pl : rt_plan) (fs : rt_fs).
(** r9: the stream's size class *)
Variable PE : list Z -> Prop.
Hypothesis HIH2 : IH2P PE zo.
Variable K : nat.
Hypothesis HK : (K <= 1022)%nat.
Hypothesis HIH3 : IH3P PE zo K.
Variables (f : j1_fmt) (w : Z) (enc X : list Z) (iwb : Z) (s0 : IS zo).
Hypothesis HJ : J1Frame f w enc X.
Hypothesis HPE : PE enc.
Hypothesis HXB : rlen X + RT_PIECE_MAX < 2 ^ 64.
Hypothesis Hiwb : rt_iwb_ok f w iwb.
Hypothesis Hi0 : i_init zo iwb = (RZ_OK, s0).
Hypothesis Hplan : forall k, 1 <= st_in (istep pl k) <= RT_PIECE_MAX /\ 1 <= st_out (istep pl k) <= RT_PIECE_MAX
  /\ In (st_flush (istep pl k)) [RZ_NO_FLUSH; RZ_SYNC_FLUSH; RZ_BLOCK; RZ_TREES; RZ_FINISH].
Variable EXP : esrc -> nat -> list Z -> Prop.
Variable STOPPABLE : Prop.
Hypothesis HEXP : forall r outs q, EXP (r_es zo r) (r_k zo r) outs -> (exists y, outs ++ q ++ y = X) ->
  exists n go r', expect zo fs n r q = ROk (go, r') /\ (go = true -> EXP (r_es zo r') (r_k zo r') (outs ++ q))
    /\ (go = false -> STOPPABLE).

Lemma enc_bytes : bytes enc.
Proof. exact (j1_frame_bytes f w enc X HJ). Qed.

(** The session so far, between chunks. *)
Definition IINV (r : rrun zo) (out : list Z) : Prop :=
  r_iin zo r = []
  /\ exists ops obs outs, ifeed_ok zo s0 ops /\ Forall harness_iop ops /\ ifed ops = out
       /\ irun zo s0 [] ops = (r_is zo r, [], obs, outs) /\ r_end zo r = has_end obs
       /\ EXP (r_es zo r) (r_k zo r) outs.

Lemma IINV_ds : forall r out d x, IINV r out -> IINV (set_ds_din zo r d x) out.
Proof. intros r out d x H. destruct r; exact H. Qed.

(** The loop's state inside one feed of [made] after [out], with [rest] not yet handed and stall counter [st]. *)
Definition LI (out made : list Z) (r : rrun zo) (rest : list Z) (st : Z) (ops : list iop) (obs : list (Z * Z * Z))
    (outs : list Z) : Prop :=
  ifeed_ok zo s0 ops /\ Forall harness_iop ops /\ ifed ops ++ rest = out ++ made
  /\ irun zo s0 [] ops = (r_is zo r, r_iin zo r, obs, outs) /\ r_end zo r = has_end obs
  /\ EXP (r_es zo r) (r_k zo r) outs
  /\ 0 <= st <= Z.of_nat K + 2
  /\ (r_end zo r = false -> st <= Z.of_nat K + 1)
  /\ (r_end zo r = false -> 0 < st ->
        (r_iin zo r <> [] \/ rest = []) /\ exists b, PROG zo (r_is zo r) (r_iin zo r) b /\ st + Z.of_nat b <= Z.of_nat K + 1).

Definition measure (r : rrun zo) (rest : list Z) (st : Z) (outs : list Z) : Z :=
  (rlen rest + rlen (r_iin zo r) + (rlen X - rlen outs)) * (Z.of_nat K + 3) + (Z.of_nat K + 2 - st).

Hypothesis HIHC : IHC zo.
Hypothesis HIH4 : IH4P PE zo.

Lemma reach_of_run : forall ops s u obs outs, Forall harness_iop ops -> irun zo s0 [] ops = (s, u, obs, outs) ->
  ireach zo s0 s /\ bytes u.
Proof using zo f w enc X iwb s0 HJ Hiwb Hi0 HIHC.
  intros ops s u obs outs Hops Hr.
  destruct (irun_reach zo f w iwb s0 HIHC (j1_window_of_frame f w enc X HJ) Hiwb Hi0 ops s0 [] s u obs outs
              (IR0 zo s0) (Forall_nil _) Hops Hr) as (Hr' & Hu & _).
  split; assumption.
Qed.

(** One inflate call of the loop, from the session so far. *)
Lemma call_step : forall r1 u ex ops obs outs,
  Forall harness_iop ops -> irun zo s0 [] ops = (r_is zo r1, u, obs, outs) -> r_iin zo r1 = u ++ ex ->
  bytes ex -> (exists y, ifed ops ++ ex ++ y = enc) -> EXP (r_es zo r1) (r_k zo r1) outs ->
  ifeed_ok zo s0 ops -> rlen ex <= RT_PIECE_MAX -> (ex <> [] -> u = []) ->
  exists n go moved r2, inflate_call zo pl fs n r1 = ROk (go, moved, r2)
    /\ (go = false -> STOPPABLE /\ ireach zo s0 (r_is zo r2))
    /\ (go = true ->
        exists rc used outb,
          let op := mkIop ex (st_out (istep pl (r_ik zo r1))) (st_flush (istep pl (r_ik zo r1))) in
          irun zo s0 [] (ops ++ [op]) = (r_is zo r2, r_iin zo r2, obs ++ [(rc, used, rlen outb)], outs ++ outb)
          /\ r_iin zo r2 = skipn (Z.to_nat used) (u ++ ex)
          /\ r_end zo r2 = r_end zo r1 || (rc =? RZ_STREAM_END)
          /\ EXP (r_es zo r2) (r_k zo r2) (outs ++ outb)
          /\ moved = negb (rlen outb =? 0) || negb (used =? 0)
          /\ Forall harness_iop (ops ++ [op])
          /\ 0 <= used <= rlen (u ++ ex)
          /\ obs_moved (rc, used, rlen outb) = moved || (rc =? RZ_STREAM_END)
          /\ ifeed_ok zo s0 (ops ++ [op])).
Proof.
  intros r1 u ex ops obs outs Hops Hrun Hin Hex [y Hy] Hexp Hfd Hexb Hexu.
  set (room := st_out (istep pl (r_ik zo r1))). set (fl := st_flush (istep pl (r_ik zo r1))).
  set (op := mkIop ex room fl).
  destruct (Hplan (r_ik zo r1)) as (_ & Hroom & Hfl).
  assert (Hop : harness_iop op) by (split; [exact Hex | split; [exact Hroom | exact Hfl]]).
  destruct (reach_of_run ops _ _ obs outs Hops Hrun) as [Hreach Hub].
  destruct (i_call zo (r_is zo r1) (u ++ ex) room fl) as [[[rc is1] used] outb] eqn:Ec.
  assert (Hops' : Forall harness_iop (ops ++ [op])) by (apply Forall_app; split; [exact Hops | constructor; [exact Hop | constructor]]).
  assert (Hrun' := irun_snoc zo ops op s0 [] (r_is zo r1) u obs outs rc is1 used outb Hrun Ec).
  assert (Hfd' : ifeed_ok zo s0 (ops ++ [op]))
    by (apply ifeed_ok_snoc; [exact Hfd | exact Hexb | rewrite Hrun; exact Hexu]).
  destruct (HIH2 f w enc X iwb s0 (ops ++ [op]) is1 _ _ _ HJ Hiwb Hi0 Hops'
              ltac:(exists y; unfold ifed in *; rewrite map_app, concat_app; cbn; rewrite app_nil_r, <- app_assoc; exact Hy)
              Hrun' Hfd' HPE HXB) as (Hcodes & [z Hz] & _).
  destruct HIHC as [_ HC].
  destruct (HC f w iwb s0 (r_is zo r1) (u ++ ex) room fl rc is1 used outb (j1_window_of_frame f w enc X HJ) Hiwb Hi0
              Hreach (bytes_app _ _ Hub Hex) Hroom (in_iflush _ Hfl) Ec) as (Hused & _).
  rewrite map_app in Hcodes. apply Forall_app in Hcodes as [_ Hc1].
  assert (Hrc : rc = RZ_OK \/ rc = RZ_BUF_ERROR \/ rc = RZ_STREAM_END) by (inversion Hc1; assumption).
  set (r1' := mkRun zo (r_ds zo r1) is1 (r_din zo r1) (skipn (Z.to_nat used) (r_iin zo r1)) (S (r_ik zo r1))
                (r_end zo r1 || (rc =? RZ_STREAM_END)) (r_es zo r1) (r_k zo r1) (r_tr zo r1)).
  destruct (HEXP r1' outs outb Hexp ltac:(exists z; rewrite <- app_assoc in Hz; exact Hz))
    as [ne [go [r2 [He [Hgo Hstp]]]]].
  pose proof (expect_ikeep zo fs ne r1' outb) as Hk. rewrite He in Hk. destruct Hk as (_ & _ & Kis & Kin & _ & Kend).
  assert (Hreach2 : ireach zo s0 (r_is zo r2)).
  { rewrite Kis. unfold r1'. cbn [r_is].
    eapply IRs; [exact Hreach | exact (bytes_app _ _ Hub Hex) | exact Hroom | exact (in_iflush _ Hfl) | exact Ec]. }
  exists ne, go, (negb (rlen outb =? 0) || negb (used =? 0)), r2.
  split; [|split; [intros Hg; split; [exact (Hstp Hg) | exact Hreach2]|]].
  - unfold inflate_call. cbv zeta. fold room fl. rewrite Hin, Ec. unfold chk.
    assert (Ek : (rc =? RZ_OK) || (rc =? RZ_BUF_ERROR) || (rc =? RZ_STREAM_END) = true).
    { destruct Hrc as [E|[E|E]]; rewrite E; cbn; reflexivity. }
    rewrite Ek. cbn [rbind]. rewrite <- Hin. fold r1'. rewrite He. reflexivity.
  - intros Hg. exists rc, used, outb. cbv zeta. fold room fl op.
    rewrite Kis, Kin, Kend. unfold r1'. cbn [r_is r_iin r_end]. rewrite Hin.
    split; [exact Hrun'|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Hgo; exact Hg|].
    split; [reflexivity|]. split; [exact Hops'|]. split; [exact Hused|].
    split; [|exact Hfd'].
    unfold obs_moved. destruct (used =? 0), (rlen outb =? 0), (rc =? RZ_STREAM_END); reflexivity.
Qed.

(** inflate_feed's load step and body, as the model writes them *)
Definition load (r : rrun zo) (rest : list Z) : rrun zo * list Z :=
  match r_iin zo r, rest with
  | [], _ :: _ =>
      let piece := Z.min (st_in (istep pl (r_ik zo r))) (rlen rest) in
      (set_iin zo r (firstn (Z.to_nat piece) rest), skipn (Z.to_nat piece) rest)
  | _, _ => (r, rest)
  end.

Definition feed_body (F : nat) (r : rrun zo) (rest : list Z) (stall : Z) (last : bool) : rres (bool * rrun zo) :=
  if is_nil (r_iin zo r) && is_nil rest && (negb last || r_end zo r) then ROk (true, r)
  else if r_end zo r then RAb A14_feed_end
  else
    rbind (inflate_call zo pl fs F r) (fun '(go, moved, r') =>
    if negb go then ROk (false, r')
    else
      let stall' := if moved then 0 else stall + 1 in
      if RT_STALL_MAX <? stall' then RAb A15_feed_stall else inflate_feed zo pl fs F r' rest stall' last).

Lemma feed_unfold : forall F r rest st last,
  inflate_feed zo pl fs (S F) r rest st last = let '(r1, rest1) := load r rest in feed_body F r1 rest1 st last.
Proof. intros. reflexivity. Qed.

Lemma load_spec : forall r rest r1 rest1, load r rest = (r1, rest1) ->
  exists ex, rest = ex ++ rest1 /\ r_iin zo r1 = r_iin zo r ++ ex
  /\ r_is zo r1 = r_is zo r /\ r_ik zo r1 = r_ik zo r /\ r_end zo r1 = r_end zo r
  /\ r_es zo r1 = r_es zo r /\ r_k zo r1 = r_k zo r /\ r_ds zo r1 = r_ds zo r /\ r_din zo r1 = r_din zo r
  /\ (ex <> [] -> r_iin zo r = [] /\ rest <> [])
  /\ (ex = [] -> r_iin zo r <> [] \/ rest = []).
Proof.
  intros r rest r1 rest1 H. unfold load in H.
  destruct r as [ds is din iin ik en es kk tr]. cbn [r_iin r_is r_ik r_end r_es r_k r_ds r_din] in *.
  destruct iin as [|i0 u'] eqn:Eu; destruct rest as [|b rest'] eqn:Er.
  - inversion H; subst r1 rest1. exists []. cbn.
    split; [reflexivity|]. split; [reflexivity|]. repeat (split; [reflexivity|]).
    split; [intros C; contradiction C; reflexivity | intros _; right; reflexivity].
  - cbv zeta in H. inversion H; subst r1 rest1. clear H.
    set (k := Z.to_nat (Z.min (st_in (istep pl ik)) (rlen (b :: rest')))).
    exists (firstn k (b :: rest')). cbn [set_iin r_iin r_is r_ik r_end r_es r_k r_ds r_din app].
    split; [symmetry; apply firstn_skipn|]. split; [reflexivity|]. repeat (split; [reflexivity|]).
    split.
    + intros _. split; [reflexivity | discriminate].
    + intros Hn. exfalso. destruct (Hplan ik) as [[Hi1 _] _].
      assert (Hk : (1 <= k)%nat) by (subst k; unfold rlen; cbn [length]; lia).
      destruct k as [|k']; [lia|]. cbn in Hn. discriminate.
  - inversion H; subst r1 rest1. exists []. cbn.
    split; [reflexivity|]. split; [rewrite app_nil_r; reflexivity|]. repeat (split; [reflexivity|]).
    split; [intros C; contradiction C; reflexivity | intros _; right; reflexivity].
  - inversion H; subst r1 rest1. exists []. cbn.
    split; [reflexivity|]. split; [rewrite app_nil_r; reflexivity|]. repeat (split; [reflexivity|]).
    split; [intros C; contradiction C; reflexivity | intros _; left; discriminate].
Qed.

(** r5: the piece a load hands is at most RT_PIECE_MAX bytes. *)
Lemma load_len : forall r rest r1 rest1 ex, load r rest = (r1, rest1) -> r_iin zo r1 = r_iin zo r ++ ex ->
  rlen ex <= RT_PIECE_MAX.
Proof.
  intros r rest r1 rest1 ex H E. unfold load in H.
  destruct r as [ds is din iin ik en es kk tr]. cbn [r_iin] in *.
  assert (Hnil : forall l, l = l ++ ex -> rlen ex <= RT_PIECE_MAX).
  { intros l El. apply (f_equal (@length Z)) in El. rewrite length_app in El.
    destruct ex as [|e ex']; [unfold rlen, RT_PIECE_MAX; cbn; lia | cbn in El; lia]. }
  destruct iin as [|i0 u'] eqn:Eu; destruct rest as [|b rest'] eqn:Er.
  - inversion H; subst r1 rest1. exact (Hnil [] E).
  - cbv zeta in H. inversion H; subst r1 rest1. cbn [set_iin r_iin app] in E. subst ex.
    destruct (Hplan ik) as [[Hi1 Hi2] _].
    unfold rlen in *. rewrite length_firstn. unfold RT_PIECE_MAX in *. lia.
  - inversion H; subst r1 rest1. exact (Hnil _ E).
  - inversion H; subst r1 rest1. exact (Hnil _ E).
Qed.

Lemma feed_loop : forall out made last y0,
  out ++ made ++ y0 = enc -> (last = true -> out ++ made = enc) ->
  forall nm r rest st ops obs outs,
  (Z.to_nat (measure r rest st outs) <= nm)%nat ->
  LI out made r rest st ops obs outs ->
  exists n go r', inflate_feed zo pl fs n r rest st last = ROk (go, r') /\ (go = true -> IINV r' (out ++ made))
    /\ (go = false -> STOPPABLE /\ ireach zo s0 (r_is zo r')) /\ (go = true -> last = true -> r_end zo r' = true).
Proof.
  intros out made last y0 Hpre Hlast.
  induction nm as [nm IH] using lt_wf_ind.
  intros r rest st ops obs outs Hm HLI.
  destruct HLI as (Hfd & Hops & Hfed & Hrun & Hend & Hexp & Hst & Hst1 & Hst2).
  assert (Hpre2 : ifed ops ++ rest ++ y0 = enc) by (rewrite app_assoc, Hfed, <- app_assoc; exact Hpre).
  assert (Hbr : bytes rest).
  { pose proof enc_bytes as Hb. rewrite <- Hpre2 in Hb. apply bytes_app_inv in Hb as [_ Hb].
    apply bytes_app_inv in Hb as [Hb _]. exact Hb. }
  destruct (HIH2 f w enc X iwb s0 ops (r_is zo r) (r_iin zo r) obs outs HJ Hiwb Hi0 Hops
              (ex_intro _ (rest ++ y0) Hpre2) Hrun Hfd HPE HXB) as (_ & [zx Hzx] & Hc).
  destruct (load r rest) as [r1 rest1] eqn:EL.
  destruct (load_spec r rest r1 rest1 EL)
    as (ex & Erest & Ein & Eis & Eik & Eend & Ees & Ek & Eds & Edin & Hexne & Hexnil).
  assert (Hbex : bytes ex /\ bytes rest1) by (subst rest; apply bytes_app_inv; exact Hbr).
  destruct Hbex as [Hbex Hbrest1].
  destruct (is_nil (r_iin zo r1) && is_nil rest1 && (negb last || r_end zo r1)) eqn:Ex.
  - (* the loop returns *)
    exists 1%nat, true, r1. split; [|split; [|split; [intros C; discriminate C|]]].
    + rewrite feed_unfold, EL. unfold feed_body. rewrite Ex. reflexivity.
    + intros _.
      apply andb_true_iff in Ex as [Ex _]. apply andb_true_iff in Ex as [Ex1 Ex2].
      destruct (r_iin zo r1) as [|? ?] eqn:E1; [|discriminate]. destruct rest1 as [|? ?]; [|discriminate].
      symmetry in Ein. apply app_eq_nil in Ein as [Eu0 Eex]. subst ex. rewrite app_nil_r in Erest. subst rest.
      rewrite app_nil_r in Hfed.
      split; [exact E1|]. exists ops, obs, outs. split; [exact Hfd|].
      split; [exact Hops|]. split; [exact Hfed|]. split; [rewrite Eis; rewrite Eu0 in Hrun; exact Hrun|].
      split; [rewrite Eend; exact Hend|]. rewrite Ees, Ek. exact Hexp.
    + intros _ Hl. rewrite Hl in Ex. apply andb_true_iff in Ex as [_ Ex]. cbn in Ex. exact Ex.
  - destruct (r_end zo r1) eqn:Ee1.
    + (* ended: impossible here, everything was taken *)
      exfalso. assert (He : has_end obs = true) by congruence.
      apply has_end_in in He.
      destruct (Hc He) as (_ & Eu & Efed).
      assert (Hrest0 : rest = []).
      { rewrite <- Efed in Hpre2. apply (f_equal (@length Z)) in Hpre2. rewrite !length_app in Hpre2.
        destruct rest; [reflexivity | cbn in Hpre2; lia]. }
      rewrite Hrest0 in Erest. symmetry in Erest. apply app_eq_nil in Erest as [Eex Er1]. subst ex rest1.
      rewrite Ein, Eu in Ex. cbn in Ex. rewrite Bool.orb_true_r in Ex. discriminate.
    + (* a call *)
      destruct (call_step r1 (r_iin zo r) ex ops obs outs Hops ltac:(rewrite Eis; exact Hrun) Ein Hbex
                  ltac:(exists (rest1 ++ y0); rewrite <- Hpre2, Erest, <- app_assoc; reflexivity)
                  ltac:(rewrite Ees, Ek; exact Hexp) Hfd (load_len r rest r1 rest1 ex EL Ein)
                  (fun Hn => proj1 (Hexne Hn)))
        as [nc [go [moved [r2 [Hcall [Hstp Hgo]]]]]].
      destruct go.
      2:{ exists (S nc), false, r2. split; [|split; [intros C; discriminate C|split; [exact Hstp | intros C; discriminate C]]].
          rewrite feed_unfold, EL. unfold feed_body. rewrite Ee1, Ex, Hcall. reflexivity. }
      destruct (Hgo eq_refl) as [rc [used [outb (Hrun2 & Ein2 & Eend2 & Hexp2 & Emoved & Hops2 & Hused & Hobs & Hfd2)]]].
      set (op := mkIop ex (st_out (istep pl (r_ik zo r1))) (st_flush (istep pl (r_ik zo r1)))) in *.
      set (st' := if moved then 0 else st + 1).
      (* the new session facts *)
      assert (Hfed2 : ifed (ops ++ [op]) ++ rest1 = out ++ made).
      { unfold ifed in *. rewrite map_app, concat_app. cbn. rewrite app_nil_r, <- app_assoc, <- Erest. exact Hfed. }
      assert (Hend2 : r_end zo r2 = has_end (obs ++ [(rc, used, rlen outb)])).
      { rewrite Eend2, has_end_snoc. assert (Hh : has_end obs = false) by congruence. rewrite Hh, Ee1. reflexivity. }
      (* IH2 after the call *)
      assert (Hpre3 : ifed (ops ++ [op]) ++ rest1 ++ y0 = enc) by (rewrite app_assoc, Hfed2, <- app_assoc; exact Hpre).
      destruct (HIH2 f w enc X iwb s0 (ops ++ [op]) (r_is zo r2) (r_iin zo r2) _ _ HJ Hiwb Hi0 Hops2
                  (ex_intro _ (rest1 ++ y0) Hpre3) Hrun2 Hfd2 HPE HXB)
        as (_ & [zx2 Hzx2] & _).
      (* the stall bound and the new LI *)
      assert (HLI2 : LI out made r2 rest1 st' (ops ++ [op]) (obs ++ [(rc, used, rlen outb)]) (outs ++ outb)
                     /\ st' <= 1024
                     /\ measure r2 rest1 st' (outs ++ outb) < measure r rest st outs).
      { assert (Hnend : r_end zo r = false) by congruence.
        assert (Hnend1 : has_end obs = false) by congruence.
        destruct (irun_app_inv zo ops [op] s0 [] _ _ _ _ _ _ _ _ Hrun Hrun2) as [obs2 [outs2 [Hone [Eo1 Eo2]]]].
        apply app_inv_head in Eo1. apply app_inv_head in Eo2. subst obs2 outs2.
        assert (Hlen_in2 : rlen (r_iin zo r2) = rlen (r_iin zo r) + rlen ex - used)
          by (rewrite Ein2, rlen_skipn, rlen_app; [lia | exact Hused]).
        assert (Hlen_rest : rlen rest = rlen ex + rlen rest1) by (rewrite Erest, rlen_app; reflexivity).
        assert (HoutX : rlen outs + rlen outb <= rlen X)
          by (rewrite <- Hzx2, !rlen_app; pose proof (rlen_nonneg zx2); lia).
        pose proof (rlen_nonneg outb) as Hnb. pose proof (rlen_nonneg rest1) as Hnr1.
        pose proof (rlen_nonneg (r_iin zo r)) as Hnu. pose proof (rlen_nonneg ex) as Hnex.
        assert (Hst1' : st <= Z.of_nat K + 1) by (apply Hst1; exact Hnend).
        assert (HKz : Z.of_nat K <= 1022) by lia.
        unfold measure. rewrite Hlen_in2, Hlen_rest, rlen_app.
        set (k3 := Z.of_nat K + 3) in *.
        destruct moved eqn:Em.
        - (* a call that moved a byte: the stall resets *)
          assert (Hmv : 1 <= used + rlen outb).
          { rewrite Emoved in Em. destruct (rlen outb =? 0) eqn:E1; destruct (used =? 0) eqn:E2; cbn in Em;
              try discriminate; apply Z.eqb_neq in E1 || apply Z.eqb_neq in E2; lia. }
          subst st'. split; [|split; [lia | nia]].
          split; [exact Hfd2|]. split; [exact Hops2|]. split; [exact Hfed2|]. split; [exact Hrun2|]. split; [exact Hend2|].
          split; [exact Hexp2|]. split; [lia|]. split; [intros _; lia|]. intros _ C. lia.
        - assert (Hu0 : used = 0 /\ rlen outb = 0).
          { rewrite Emoved in Em. destruct (rlen outb =? 0) eqn:E1; destruct (used =? 0) eqn:E2; cbn in Em;
              try discriminate. apply Z.eqb_eq in E1, E2. lia. }
          destruct Hu0 as [Hu0 Hb0].
          subst st'.
          destruct (rc =? RZ_STREAM_END) eqn:Erc.
          + (* Z_STREAM_END with no byte: the loop returns next *)
            assert (He2 : r_end zo r2 = true) by (rewrite Eend2, ?Erc, Bool.orb_true_r; reflexivity).
            split; [|split; [lia | rewrite Hu0, Hb0; nia]].
            split; [exact Hfd2|]. split; [exact Hops2|]. split; [exact Hfed2|]. split; [exact Hrun2|]. split; [exact Hend2|].
            split; [exact Hexp2|]. split; [lia|]. rewrite He2. split; intros C; discriminate C.
          + assert (He2 : r_end zo r2 = false) by (rewrite Eend2, ?Erc, ?Ee1; reflexivity).
            assert (Hob : obs_moved (rc, used, rlen outb) = false) by (rewrite Hobs, ?Erc; reflexivity).
            assert (Hin2 : r_iin zo r2 = r_iin zo r ++ ex) by (rewrite Ein2, Hu0; reflexivity).
            (* the progress budget after the call *)
            assert (HP2 : exists b', PROG zo (r_is zo r2) (r_iin zo r2) b' /\ st + 1 + Z.of_nat b' <= Z.of_nat K + 1
                                  /\ (r_iin zo r2 <> [] \/ rest1 = [])).
            { destruct (Z.eq_dec st 0) as [Hs0|Hs0].
              - destruct ex as [|e0 ex'].
                + (* no new bytes: the state before the call is in context *)
                  assert (Hctx : ictx f enc X ops (r_iin zo r) outs).
                  { destruct (Hexnil eq_refl) as [Hu|Hr0]; [left; exact Hu|].
                    destruct (r_iin zo r) as [|i0 u'] eqn:Eu; [|left; discriminate].
                    right; left. rewrite Hr0 in Hfed. rewrite app_nil_r in Hfed. rewrite Hfed.
                    rewrite Hr0 in Erest. cbn in Erest. subst rest1.
                    rewrite ?Ein, ?Eu in Ex. cbn in Ex. destruct last; [|discriminate].
                    apply Hlast; reflexivity. }
                  assert (HPK : PROG zo (r_is zo r) (r_iin zo r) K).
                  { intros more s' u' obs' outs' Hl Hf Hr.
                    exact (HIH3 f w enc X iwb s0 ops _ _ obs outs more s' u' obs' outs' HJ Hiwb Hi0 Hops
                             (ex_intro _ (rest ++ y0) Hpre2) Hrun
                             ltac:(rewrite <- has_end_in; rewrite Hnend1; discriminate) Hctx Hl Hf Hr Hfd HPE HXB). }
                  destruct K as [|K'].
                  * exfalso. rewrite (PROG_zero1 zo _ _ op _ _ _ _ HPK eq_refl
                              ltac:(rewrite Forall_app in Hops2; destruct Hops2 as [_ Ho]; inversion Ho; assumption)
                              Hone) in Hob. discriminate.
                  * exists K'. split; [|split].
                    -- exact (PROG_step1 zo _ _ K' op _ _ _ _ HPK eq_refl
                                ltac:(rewrite Forall_app in Hops2; destruct Hops2 as [_ Ho]; inversion Ho; assumption)
                                Hone Hob).
                    -- lia.
                    -- rewrite Hin2, app_nil_r. destruct (Hexnil eq_refl) as [Hu|Hr0]; [left; exact Hu|].
                       right. rewrite Hr0 in Erest. cbn in Erest. symmetry; exact Erest.
                + (* the piece-handing call: the state after it is in context (i) *)
                  assert (Hne : r_iin zo r2 <> []).
                  { rewrite Hin2. destruct (Hexne ltac:(discriminate)) as [Hu _]. rewrite Hu. cbn. discriminate. }
                  assert (HPK : PROG zo (r_is zo r2) (r_iin zo r2) K).
                  { intros more s' u' obs' outs' Hl Hf Hr.
                    exact (HIH3 f w enc X iwb s0 (ops ++ [op]) _ _ _ _ more s' u' obs' outs' HJ Hiwb Hi0 Hops2
                             (ex_intro _ (rest1 ++ y0) Hpre3) Hrun2
                             ltac:(rewrite <- has_end_in, <- Hend2, He2; discriminate) (or_introl Hne) Hl Hf Hr Hfd2
                             HPE HXB). }
                  exists K. split; [exact HPK|]. split; [lia | left; exact Hne].
              - destruct (Hst2 Hnend ltac:(lia)) as [Hur [b [HPb Hb]]].
                destruct ex as [|e0 ex'].
                2:{ exfalso. destruct (Hexne ltac:(discriminate)) as [Hu Hr]. destruct Hur as [C|C]; contradiction. }
                destruct b as [|b'].
                + exfalso. rewrite (PROG_zero1 zo _ _ op _ _ _ _ HPb eq_refl
                              ltac:(rewrite Forall_app in Hops2; destruct Hops2 as [_ Ho]; inversion Ho; assumption)
                              Hone) in Hob. discriminate.
                + exists b'. split; [|split].
                  * exact (PROG_step1 zo _ _ b' op _ _ _ _ HPb eq_refl
                              ltac:(rewrite Forall_app in Hops2; destruct Hops2 as [_ Ho]; inversion Ho; assumption)
                              Hone Hob).
                  * lia.
                  * rewrite Hin2, app_nil_r. rewrite Erest in Hur. cbn in Hur. exact Hur. }
            destruct HP2 as [b' [HPb' [Hb' Hor]]].
            split; [|split; [lia | rewrite Hu0, Hb0; nia]].
            split; [exact Hfd2|]. split; [exact Hops2|]. split; [exact Hfed2|]. split; [exact Hrun2|]. split; [exact Hend2|].
            split; [exact Hexp2|]. split; [lia|]. split; [intros _; lia|].
            intros _ _. split; [exact Hor|]. exists b'. split; [exact HPb'|]. lia. }
      destruct HLI2 as (HLI2 & Hst' & Hmeas).
      assert (Hm0 : 0 <= measure r2 rest1 st' (outs ++ outb)).
      { destruct HLI2 as (_ & _ & _ & _ & _ & _ & Hst2' & _). unfold measure.
        assert (rlen (outs ++ outb) <= rlen X) by (rewrite <- Hzx2, !rlen_app; pose proof (rlen_nonneg zx2); lia).
        pose proof (rlen_nonneg rest1). pose proof (rlen_nonneg (r_iin zo r2)). nia. }
      destruct (IH (Z.to_nat (measure r2 rest1 st' (outs ++ outb))) ltac:(lia) r2 rest1 st' _ _ _ (le_n _) HLI2)
        as [nr [go' [r' [Hr Hpost]]]].
      exists (S (Nat.max nc nr)), go', r'. split; [|exact Hpost].
      rewrite feed_unfold, EL. unfold feed_body. rewrite Ee1, Ex.
      destruct (inflate_call_mono zo pl fs nc (Nat.max nc nr) r1 ltac:(lia)) as [E|E]; rewrite Hcall in E;
        [discriminate|]. rewrite <- E. cbn [rbind negb].
      fold st'. assert (Ens : (RT_STALL_MAX <? st') = false) by (apply Z.ltb_ge; unfold RT_STALL_MAX; lia).
      rewrite Ens.
      destruct (inflate_feed_mono zo pl fs nr (Nat.max nc nr) r2 rest1 st' last ltac:(lia)) as [E2|E2];
        rewrite Hr in E2; [discriminate | symmetry; exact E2].
Qed.

(** inflate_drain never touches deflate's state or unread input. *)
Lemma drain_keep : forall n D Xd r st, dkeep zo D Xd r ->
  rpost (fun '(_, r') => dkeep zo D Xd r') (inflate_drain zo pl fs n r st).
Proof.
  induction n as [|n IHn]; intros D Xd r st K0; cbn [inflate_drain]; [exact I|].
  dif.
  - dif; [exact I|]. eapply rpost_bind; [apply inflate_call_keep; exact K0|].
    intros [[go moved] r'] Kr'. dif; [exact Kr'|]. cbv zeta. dif; [exact I|]. apply IHn; exact Kr'.
  - dif; [exact K0 | exact I].
Qed.

(** The drain: fed exactly a flush point's stream bytes (n of them, for t data bytes), with deflate's total_in = t,
    the calls give back the data up to t and stop with total_out = total_in; never an abort. *)
Definition DI (n t : nat) (r : rrun zo) (st : Z) (ops : list iop) (obs : list (Z * Z * Z)) (outs : list Z) : Prop :=
  ifeed_ok zo s0 ops /\ Forall harness_iop ops /\ ifed ops = firstn n enc /\ r_iin zo r = []
  /\ irun zo s0 [] ops = (r_is zo r, [], obs, outs) /\ r_end zo r = has_end obs
  /\ EXP (r_es zo r) (r_k zo r) outs
  /\ 0 <= st <= Z.of_nat K + 1
  /\ (r_end zo r = false -> st <= Z.of_nat K)
  /\ (r_end zo r = false -> 0 < st -> exists b, PROG zo (r_is zo r) [] b /\ st + Z.of_nat b <= Z.of_nat K).

Lemma drain_loop : forall n t,
  J1FlushPoint2 f enc n (firstn t X) -> (t <= length X)%nat -> rlen X < 2 ^ 63 ->
  forall nm r st ops obs outs,
  d_tin zo (r_ds zo r) = Z.of_nat t ->
  (Z.to_nat ((Z.of_nat t - rlen outs) * (Z.of_nat K + 2) + (Z.of_nat K + 1 - st)) <= nm)%nat ->
  DI n t r st ops obs outs ->
  exists F go r', inflate_drain zo pl fs F r st = ROk (go, r')
    /\ (go = true -> exists ops' obs' outs', DI n t r' 0 ops' obs' outs' /\ length outs' = t)
    /\ (go = false -> STOPPABLE /\ ireach zo s0 (r_is zo r')).
Proof using zo pl fs PE HIH2 K HK HIH3 f w enc X iwb s0 HJ HPE HXB Hiwb Hi0 Hplan EXP STOPPABLE HEXP HIHC HIH4.
  intros n t Hfp Ht HX.
  induction nm as [nm IH] using lt_wf_ind.
  intros r st ops obs outs Htin Hm (Hfd & Hops & Hfed & Hu & Hrun & Hend & Hexp & Hst & Hst1 & Hst2).
  assert (Hpre : exists rest, ifed ops ++ rest = enc) by (exists (skipn n enc); rewrite Hfed; apply firstn_skipn).
  destruct (HIH2 f w enc X iwb s0 ops (r_is zo r) [] obs outs HJ Hiwb Hi0 Hops Hpre Hrun Hfd HPE HXB)
    as (Hcodes & [zx Hzx] & Hc).
  assert (Hle : (length outs <= t)%nat)
    by exact (HIH4 f w enc X iwb s0 ops _ _ obs outs t n HJ Hiwb Hi0 Hops Hfp Hfed Hrun Hfd HPE HXB).
  (* the inflate counter is the output length *)
  assert (Hout : i_tout zo (r_is zo r) = rlen outs).
  { destruct HIHC as [Hinit _].
    destruct (Hinit f w iwb s0 (j1_window_of_frame f w enc X HJ) Hiwb Hi0) as [Hti Hto].
    destruct (irun_counters zo f w iwb s0 HIHC (j1_window_of_frame f w enc X HJ) Hiwb Hi0 ops s0 [] 0 0 _ _ obs outs
                (IR0 zo s0) (Forall_nil _) ltac:(rewrite Hto; reflexivity) ltac:(rewrite Hti; reflexivity) Hops Hrun
                Hcodes)
      as (_ & _ & _ & _ & Hto2 & _).
    rewrite Hto2, Z.add_0_l. apply Z.mod_small.
    assert (rlen outs <= rlen X) by (rewrite <- Hzx, rlen_app; pose proof (rlen_nonneg zx); lia).
    pose proof (rlen_nonneg outs). lia. }
  assert (Hlenz : rlen outs <= Z.of_nat t) by (unfold rlen; lia).
  destruct (Z.ltb_spec (rlen outs) (Z.of_nat t)) as [Hlt|Hge].
  - (* below t: one more call *)
    assert (Hnend : r_end zo r = false).
    { destruct (r_end zo r) eqn:E; [|reflexivity]. exfalso.
      assert (He : has_end obs = true) by congruence. apply has_end_in in He.
      destruct (Hc He) as (Eo & _ & _). rewrite Eo in Hlt. unfold rlen in Hlt. lia. }
    destruct (call_step r [] [] ops obs outs Hops Hrun ltac:(rewrite Hu; reflexivity) (Forall_nil _)
                ltac:(exists (skipn n enc); cbn [app]; rewrite Hfed; apply firstn_skipn) Hexp
                Hfd ltac:(unfold rlen, RT_PIECE_MAX; cbn; lia) (fun C => False_ind _ (C eq_refl)))
      as [nc [go [moved [r2 [Hcall [Hstp Hgo]]]]]].
    destruct go.
    2:{ exists (S nc), false, r2. split; [|split; [intros C; discriminate C | exact Hstp]].
        cbn [inflate_drain]. rewrite Hout, Htin. destruct (Z.ltb_spec (rlen outs) (Z.of_nat t)); [|lia].
        rewrite Hnend, Hcall. reflexivity. }
    destruct (Hgo eq_refl) as [rc [used [outb (Hrun2 & Ein2 & Eend2 & Hexp2 & Emoved & Hops2 & Hused & Hobs & Hfd2)]]].
    set (op := mkIop [] (st_out (istep pl (r_ik zo r))) (st_flush (istep pl (r_ik zo r)))) in *.
    assert (Hu0 : used = 0) by (unfold rlen in Hused; cbn in Hused; lia).
    assert (Hin2 : r_iin zo r2 = []) by (rewrite Ein2, Hu0; reflexivity).
    assert (Hfed2 : ifed (ops ++ [op]) = firstn n enc) by (unfold ifed in *; rewrite map_app, concat_app; cbn; rewrite !app_nil_r; exact Hfed).
    assert (Hend2 : r_end zo r2 = has_end (obs ++ [(rc, used, rlen outb)])).
    { rewrite Eend2, has_end_snoc. assert (Hh : has_end obs = false) by congruence. rewrite Hh, Hnend. reflexivity. }
    rewrite Hin2 in Hrun2.
    destruct (irun_app_inv zo ops [op] s0 [] _ _ _ _ _ _ _ _ Hrun Hrun2) as [obs2 [outs2 [Hone [Eo1 Eo2]]]].
    apply app_inv_head in Eo1. apply app_inv_head in Eo2. subst obs2 outs2.
    assert (Hpre2 : exists rest, ifed (ops ++ [op]) ++ rest = enc) by (exists (skipn n enc); rewrite Hfed2; apply firstn_skipn).
    destruct (HIH2 f w enc X iwb s0 (ops ++ [op]) (r_is zo r2) [] _ _ HJ Hiwb Hi0 Hops2 Hpre2 Hrun2 Hfd2 HPE HXB)
      as (_ & [zx2 Hzx2] & _).
    assert (Hle2 : (length (outs ++ outb) <= t)%nat)
      by exact (HIH4 f w enc X iwb s0 (ops ++ [op]) _ _ _ _ t n HJ Hiwb Hi0 Hops2 Hfp Hfed2 Hrun2 Hfd2 HPE HXB).
    set (st' := if moved then 0 else st + 1).
    (* the progress budget *)
    assert (HB : st' <= Z.of_nat K + 1
                 /\ (r_end zo r2 = false -> st' <= Z.of_nat K)
                 /\ (r_end zo r2 = false -> 0 < st' -> exists b, PROG zo (r_is zo r2) [] b /\ st' + Z.of_nat b <= Z.of_nat K)
                 /\ (moved = false -> rlen outb = 0)).
    { assert (HstK : st <= Z.of_nat K) by (apply Hst1; exact Hnend).
      destruct moved eqn:Em.
      - subst st'. split; [lia|]. split; [intros _; lia|]. split; [intros _ C; lia | intros C; discriminate C].
      - assert (Hb0 : rlen outb = 0).
        { rewrite Emoved in Em. destruct (rlen outb =? 0) eqn:E1; [apply Z.eqb_eq in E1; exact E1|]. discriminate. }
        subst st'.
        destruct (rc =? RZ_STREAM_END) eqn:Erc.
        + (* Z_STREAM_END: the next test stops the loop *)
          assert (He2 : r_end zo r2 = true) by (rewrite Eend2, ?Erc, Bool.orb_true_r; reflexivity).
          rewrite He2. split; [lia|]. split; [intros C; discriminate C|].
          split; [intros C; discriminate C | intros _; exact Hb0].
        + assert (Hob : obs_moved (rc, used, rlen outb) = false) by (rewrite Hobs, ?Erc; reflexivity).
          assert (Hop : io_extra op = [] /\ harness_iop op)
            by (split; [reflexivity | rewrite Forall_app in Hops2; destruct Hops2 as [_ Ho]; inversion Ho; assumption]).
          destruct Hop as [Hx Hop].
          assert (Hlt' : (length outs < t)%nat) by (unfold rlen in Hlt; lia).
          assert (Hctx : ictx f enc X ops [] outs)
            by (right; right; exists t, n; split; [exact Hfp | split; [exact Ht | split; [exact Hfed | exact Hlt']]]).
          assert (HnoE : ~ In RZ_STREAM_END (map obs_code obs))
            by (rewrite <- has_end_in; rewrite <- Hend, Hnend; discriminate).
          assert (HPpre : exists b, PROG zo (r_is zo r) [] b /\ st + Z.of_nat b <= Z.of_nat K).
          { destruct (Z.eq_dec st 0) as [Hs0|Hs0].
            - exists K. split; [|lia].
              intros more s' u' obs' outs' Hl Hf Hr.
              exact (HIH3 f w enc X iwb s0 ops _ _ obs outs more s' u' obs' outs' HJ Hiwb Hi0 Hops Hpre Hrun
                       HnoE Hctx Hl Hf Hr Hfd HPE HXB).
            - apply (Hst2 Hnend). lia. }
          destruct HPpre as [b [HPb Hb]].
          destruct b as [|b'].
          * exfalso. rewrite (PROG_zero1 zo _ _ op _ _ _ _ HPb Hx Hop Hone) in Hob. discriminate.
          * split; [lia|]. split; [intros _; lia|]. split; [|intros _; exact Hb0].
            intros _ _. exists b'. split; [exact (PROG_step1 zo _ _ b' op _ _ _ _ HPb Hx Hop Hone Hob) | lia]. }
    destruct HB as (Hst'K & Hst'1 & Hst'2 & Hmb).
    assert (HDI2 : DI n t r2 st' (ops ++ [op]) (obs ++ [(rc, used, rlen outb)]) (outs ++ outb)).
    { split; [exact Hfd2|]. split; [exact Hops2|]. split; [exact Hfed2|]. split; [exact Hin2|]. split; [exact Hrun2|].
      split; [exact Hend2|]. split; [exact Hexp2|]. split; [subst st'; destruct moved; lia|].
      split; [exact Hst'1 | exact Hst'2]. }
    assert (Hm2 : (Z.of_nat t - rlen (outs ++ outb)) * (Z.of_nat K + 2) + (Z.of_nat K + 1 - st')
                  < (Z.of_nat t - rlen outs) * (Z.of_nat K + 2) + (Z.of_nat K + 1 - st)).
    { rewrite rlen_app. pose proof (rlen_nonneg outb).
      destruct moved eqn:Em.
      - assert (1 <= rlen outb).
        { destruct (rlen outb =? 0) eqn:E1; [|apply Z.eqb_neq in E1; lia].
          exfalso. revert Emoved. rewrite ?E1, ?Hu0. cbn. intros C. discriminate C. }
        subst st'. nia.
      - rewrite (Hmb eq_refl). subst st'. lia. }
    assert (Hd2 : d_tin zo (r_ds zo r2) = Z.of_nat t).
    { pose proof (inflate_call_keep zo pl fs nc (r_ds zo r) (r_din zo r) r ltac:(split; reflexivity)) as Kc.
      rewrite Hcall in Kc. destruct Kc as [Kc _]. rewrite Kc. exact Htin. }
    assert (Hnonneg : 0 <= (Z.of_nat t - rlen (outs ++ outb)) * (Z.of_nat K + 2) + (Z.of_nat K + 1 - st')).
    { assert (rlen (outs ++ outb) <= Z.of_nat t) by (unfold rlen; lia). nia. }
    destruct (IH (Z.to_nat ((Z.of_nat t - rlen (outs ++ outb)) * (Z.of_nat K + 2) + (Z.of_nat K + 1 - st')))
                ltac:(lia) r2 st' _ _ _ Hd2 (le_n _) HDI2) as [nr [go' [r' [Hr Hpost]]]].
    exists (S (Nat.max nc nr)), go', r'. split; [|exact Hpost].
    cbn [inflate_drain]. rewrite Hout, Htin. destruct (Z.ltb_spec (rlen outs) (Z.of_nat t)); [|lia].
    rewrite Hnend.
    destruct (inflate_call_mono zo pl fs nc (Nat.max nc nr) r ltac:(lia)) as [E|E]; rewrite Hcall in E;
      [discriminate|]. rewrite <- E. cbn [rbind negb].
    fold st'. assert (Ens : (RT_STALL_MAX <? st') = false) by (apply Z.ltb_ge; unfold RT_STALL_MAX; lia).
    rewrite Ens.
    destruct (inflate_drain_mono zo pl fs nr (Nat.max nc nr) r2 st' ltac:(lia)) as [E2|E2];
      rewrite Hr in E2; [discriminate | symmetry; exact E2].
  - (* at t: the loop stops with total_out = total_in *)
    exists 1%nat, true, r. split; [|split; [|intros C; discriminate C]].
    + cbn [inflate_drain]. rewrite Hout, Htin.
      destruct (Z.ltb_spec (rlen outs) (Z.of_nat t)); [lia|].
      assert (E : rlen outs = Z.of_nat t) by lia. rewrite E, Z.eqb_refl. reflexivity.
    + intros _. exists ops, obs, outs. split; [|unfold rlen in Hge; lia].
      split; [exact Hfd|]. split; [exact Hops|]. split; [exact Hfed|]. split; [exact Hu|]. split; [exact Hrun|].
      split; [exact Hend|]. split; [exact Hexp|]. split; [lia|]. split; [intros _; lia|]. intros _ C. lia.
Qed.

(** RtGlueDefl's FEED, discharged: a feed of the next chunk of ENC keeps IINV, or stops; it never aborts. *)
Theorem FEED_ok : forall r out made last,
  IINV r out -> (exists rest, out ++ made ++ rest = enc) -> (last = true -> out ++ made = enc) ->
  exists n go r', inflate_feed zo pl fs n r made 0 last = ROk (go, r') /\ (go = true -> IINV r' (out ++ made))
    /\ (go = false -> STOPPABLE /\ ireach zo s0 (r_is zo r')) /\ (go = true -> last = true -> r_end zo r' = true).
Proof using zo pl fs PE HIH2 K HK HIH3 f w enc X iwb s0 HJ HPE HXB Hiwb Hi0 Hplan EXP STOPPABLE HEXP HIHC.
  intros r out made last (Hu & ops & obs & outs & Hfd & Hops & Hfed & Hrun & Hend & Hexp) [y0 Hpre] Hlast.
  apply (feed_loop out made last y0 Hpre Hlast (Z.to_nat (measure r made 0 outs)) r made 0 ops obs outs (le_n _)).
  split; [exact Hfd|]. split; [exact Hops|]. split; [rewrite Hfed; reflexivity|]. split; [rewrite Hu; exact Hrun|].
  split; [exact Hend|]. split; [exact Hexp|]. split; [lia|]. split; [intros _; lia|]. intros _ C. lia.
Qed.

End Feed.
