(*         (Part D, ZI_RESET2,           ): the model side of ZI_RESET2, the run of InflateApi2.inflateReset2_m under
   hooksD (any request size and garbage oracle), by case: [ir2_run_se] (the stream check), [ir2_run_bad] (windowBits
   refused), [ir2_run_keep] (no window, or the window kept), [ir2_run_free] (the window freed: one ZF in the log).
   The model's free decision is [ir2_mfree], 1.3.1's (set 16, 15u: no patch 15, so no model edit); the run
   lemmas' proofs do not depend on its text. The machine walk is H_reset2U.
   zlib 1.4 (                 ): the accepted call stores the pair twice (Inflate.inflateReset2: reqwrap := wrap :=
   wr, reqbits := wbits := w), so the two accepted runs end on inflateReset of that state. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateSync.   (* the 1.4 hooked inflateReset row *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_reset2U.
Open Scope Z_scope.

(** the model's free decision, given a window: Inflate.inflateReset2's condition *)
Definition ir2_mfree (s : inflate_state) (w : Z) : bool := negb (is_wbits s =? w).

(** the two facts the proofs use about the decision *)
Lemma ir2_mfree_keep : forall s w, ir2_mfree s w = false -> is_wbits s = w.
Proof. intros s w F. unfold ir2_mfree in F. apply negb_false_iff, Z.eqb_eq in F. exact F. Qed.

Lemma ir2_mfree_free : forall s w, ir2_mfree s w = true -> is_wbits s <> w.
Proof. intros s w F. unfold ir2_mfree in F. apply negb_true_iff, Z.eqb_neq in F. exact F. Qed.

Lemma ir2_range_false : forall w, (w = 0 \/ 8 <= w <= 15) -> negb (w =? 0) && ((w <? 8) || (15 <? w)) = false.
Proof.
  intros w [->|H]; [reflexivity|].
  destruct (Z.eqb_spec w 0) as [E|E]; [reflexivity|]. cbn [negb andb].
  apply orb_false_iff. split; apply Z.ltb_ge; lia.
Qed.

Lemma ir2_range_true : forall w, negb (w =? 0) && ((w <? 8) || (15 <? w)) = false -> (w = 0 \/ 8 <= w <= 15).
Proof.
  intros w H. destruct (Z.eqb_spec w 0) as [E|E]; [left; exact E| right].
  cbn [negb andb] in H. apply orb_false_iff in H as [H1 H2]. apply Z.ltb_ge in H1, H2. lia.
Qed.

(** the decode's three components out of [ir2_wb wb = (false, wr, w)], with the range test passed; [wr] / [w]
    replaced by the decode's terms *)
Ltac ir2_split OK wr w :=
  let EB := fresh "EB" in let Ewr := fresh "Ewr" in let Ew := fresh "Ew" in
  pose proof (f_equal (fun t => fst (fst t)) OK) as EB; pose proof (f_equal (fun t => snd (fst t)) OK) as Ewr;
  pose proof (f_equal (fun t => snd t) OK) as Ew; cbn [fst snd] in EB, Ewr, Ew; clear OK;
  subst wr w; try rewrite EB; cbv beta iota zeta;
  match goal with WOK : _ \/ _ |- _ => rewrite (ir2_range_false _ WOK) end; cbv beta iota zeta.

Lemma ir2_run_se : forall (req garb : Z -> Z -> Z) s z wb (g : zghost),
  inflateStateCheck s = true -> inflateReset2_m (hooksD req garb) s z wb g = Prog.MRet ((s, z, Z_STREAM_ERROR), g).
Proof. intros req garb s z wb g C. unfold inflateReset2_m, inflateReset2. rewrite C. reflexivity. Qed.

Lemma ir2_run_bad : forall (req garb : Z -> Z -> Z) s z wb (g : zghost),
  inflateStateCheck s = false -> ~ H_reset2U.ir2_ok wb ->
  inflateReset2_m (hooksD req garb) s z wb g = Prog.MRet ((s, z, Z_STREAM_ERROR), g).
Proof.
  intros req garb s z wb g C NOK. unfold inflateReset2_m, inflateReset2. rewrite C.
  unfold H_reset2U.ir2_ok, H_reset2U.ir2_wb in NOK. revert NOK.
  destruct (wb <? 0); intros NOK; cbv beta iota zeta in NOK |- *.
  - destruct (wb <? -15) eqn:EB; [reflexivity|].
    match goal with |- (if ?b then _ else _) _ = _ => destruct b eqn:ER end; [reflexivity|].
    exfalso. apply NOK. split; [first [reflexivity| exact EB]| apply ir2_range_true; exact ER].
  - match goal with |- (if ?b then _ else _) _ = _ => destruct b eqn:ER end; [reflexivity|].
    exfalso. apply NOK. split; [reflexivity| apply ir2_range_true; exact ER].
Qed.

Lemma ir2_run_keep : forall (req garb : Z -> Z -> Z) s z wb wr w (g : zghost),
  inflateStateCheck s = false -> H_reset2U.ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
  match is_window_blk s with Some _ => ir2_mfree s w = false | None => True end ->
  inflateReset2_m (hooksD req garb) s z wb g
  = Prog.MRet (inflateReset ivar_ref (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) wr) w) w) z, g).
Proof.
  intros req garb s z wb wr w g C OK WOK NF. unfold inflateReset2_m, inflateReset2. rewrite C.
  unfold H_reset2U.ir2_wb in OK. revert OK.
  destruct (wb <? 0); intros OK; cbv beta iota zeta in OK |- *; ir2_split OK wr w;
    unfold sbind; (destruct (is_window_blk s) as [b|]; [unfold ir2_mfree in NF; rewrite NF; reflexivity| reflexivity]).
Qed.

Lemma ir2_run_free : forall (req garb : Z -> Z -> Z) s z wb wr w b (g : zghost),
  inflateStateCheck s = false -> H_reset2U.ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
  is_window_blk s = Some b -> ir2_mfree s w = true ->
  inflateReset2_m (hooksD req garb) s z wb g
  = Prog.MRet (inflateReset ivar_ref
                 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (iset_window (iset_window_blk s None) (arr_make 0 0)) wr) wr) w) w) z,
               mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZF b :: zg_log g)).
Proof.
  intros req garb s z wb wr w b g C OK WOK WB MF. unfold inflateReset2_m, inflateReset2. rewrite C.
  unfold H_reset2U.ir2_wb in OK. unfold ir2_mfree in MF. revert OK.
  destruct (wb <? 0); intros OK; cbv beta iota zeta in OK |- *; ir2_split OK wr w;
    unfold sbind; rewrite WB, MF; cbn [zfree hooksD sret Prog.mbind fst snd]; reflexivity.
Qed.

(* ===================================================================== *)
(** ** zlib 1.4's hooked inflateReset (InflateSync.inflateResetH_m): the same two accepted runs, at the stream's own
    requested pair. The row frees the window when wbits differs from reqbits, sets wbits := reqbits and wrap :=
    reqwrap, then resets; as a state that is inflateReset2's four stores at (reqwrap, reqbits), because storing the
    pair's own values back changes nothing ([irh_state_eq]). *)
(* ===================================================================== *)
Lemma irh_state_eq : forall s rw rb, is_reqwrap s = rw -> is_reqbits s = rb ->
  iset_wrap (iset_wbits s rb) rw = iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s rw) rw) rb) rb.
Proof. intros s rw rb <- <-. destruct s. reflexivity. Qed.

Lemma irh_state_eq_keep : forall s, is_wbits s = is_reqbits s ->
  iset_wrap s (is_reqwrap s)
  = iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s (is_reqwrap s)) (is_reqwrap s)) (is_reqbits s)) (is_reqbits s).
Proof. intros s E. destruct s. cbn in E |- *. subst. reflexivity. Qed.

(** no window to free: wbits is the requested one already, or there is no window *)
Lemma irh_run_keep : forall (req garb : Z -> Z -> Z) s z (g : zghost),
  inflateStateCheck s = false -> (is_wbits s = is_reqbits s \/ is_window_blk s = None) ->
  InflateSync.inflateResetH_m (hooksD req garb) s z g
  = Prog.MRet (inflateReset ivar_ref
                 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s (is_reqwrap s)) (is_reqwrap s)) (is_reqbits s)) (is_reqbits s)) z, g).
Proof.
  intros req garb s z g C H. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. rewrite C.
  destruct (Z.eqb_spec (is_wbits s) (is_reqbits s)) as [E|NE]; cbn [negb].
  - rewrite <- (irh_state_eq_keep s E). reflexivity.
  - destruct H as [E|WB]; [contradiction|]. unfold sbind. rewrite WB.
    rewrite <- (irh_state_eq s (is_reqwrap s) (is_reqbits s) eq_refl eq_refl). reflexivity.
Qed.

(** the window freed: one ZF in the log *)
Lemma irh_run_free : forall (req garb : Z -> Z -> Z) s z b (g : zghost),
  inflateStateCheck s = false -> is_wbits s <> is_reqbits s -> is_window_blk s = Some b ->
  InflateSync.inflateResetH_m (hooksD req garb) s z g
  = Prog.MRet (inflateReset ivar_ref
                 (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (iset_window (iset_window_blk s None) (arr_make 0 0))
                                                                     (is_reqwrap s)) (is_reqwrap s)) (is_reqbits s)) (is_reqbits s)) z,
               mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZF b :: zg_log g)).
Proof.
  intros req garb s z b g C NE WB. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. rewrite C.
  rewrite (proj2 (Z.eqb_neq _ _) NE). cbn [negb]. unfold sbind. rewrite WB.
  cbn [zfree hooksD sret Prog.mbind fst snd].
  rewrite <- (irh_state_eq (iset_window (iset_window_blk s None) (arr_make 0 0)) (is_reqwrap s) (is_reqbits s) eq_refl eq_refl).
  reflexivity.
Qed.
