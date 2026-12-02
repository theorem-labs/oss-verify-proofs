(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateRel RefUpdWin1 RefInflate_runA InflateCall HarnessSmall.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition rq (s : inflate_state) : Z * Z := (is_reqwrap s, is_reqbits s).

Definition ares_w {A} (a : ares A) : iw := match a with ARun _ w => w | ALeave w => w | ARet _ w => w end.

Definition RQP {A} (m : AM A) : Prop := forall w, rq (w_s (ares_w (m w))) = rq (w_s w).

Lemma RQP_ret : forall A (a : A), RQP (aret a). Proof. intros A a w. reflexivity. Qed.
Lemma RQP_leave : forall A, RQP (@aleave A). Proof. intros A w. reflexivity. Qed.
Lemma RQP_return : forall A rc, RQP (@areturn A rc). Proof. intros A rc w. reflexivity. Qed.
Lemma RQP_get : RQP aget. Proof. intros w. reflexivity. Qed.
Lemma RQP_gets : forall A (f : iw -> A), RQP (agets f). Proof. intros A f w. reflexivity. Qed.
Lemma RQP_gs : forall A (f : inflate_state -> A), RQP (gs f). Proof. intros A f w. reflexivity. Qed.
Lemma RQP_gr : forall A (f : iregs -> A), RQP (gr f). Proof. intros A f w. reflexivity. Qed.
Lemma RQP_ur : forall f, RQP (ur f). Proof. intros f w. reflexivity. Qed.
Lemma RQP_uc : forall f, RQP (uc f). Proof. intros f w. reflexivity. Qed.
Lemma RQP_us : forall f, (forall s, rq (f s) = rq s) -> RQP (us f).
Proof. intros f H w. cbn [us ares_w wset_s w_s]. apply H. Qed.
Lemma RQP_modify : forall f, (forall w, rq (w_s (f w)) = rq (w_s w)) -> RQP (amodify f).
Proof. intros f H w. cbn [amodify ares_w]. apply H. Qed.
Lemma RQP_put_ok : forall w0, RQP (aput w0) -> RQP (aput w0). Proof. auto. Qed.

Lemma RQP_bind : forall A B (m : AM A) (f : A -> AM B), RQP m -> (forall a, RQP (f a)) -> RQP (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w).
  destruct (m w) as [a w'|w'|rc w']; cbn [ares_w] in *; [rewrite (Hf a w'); exact Hm | exact Hm | exact Hm].
Qed.

Ltac rqp_step :=
  match goal with
  | |- RQP (abind _ _) => apply RQP_bind; [|intros]
  | |- RQP (aret _) => apply RQP_ret
  | |- RQP aleave => apply RQP_leave
  | |- RQP (areturn _) => apply RQP_return
  | |- RQP aget => apply RQP_get
  | |- RQP (agets _) => apply RQP_gets
  | |- RQP (gs _) => apply RQP_gs
  | |- RQP (gr _) => apply RQP_gr
  | |- RQP (ur _) => apply RQP_ur
  | |- RQP (uc _) => apply RQP_uc
  | |- RQP (us _) => apply RQP_us; intros; cbv zeta;
      repeat (match goal with |- context [match ?x with _ => _ end] => destruct x end); reflexivity
  | |- RQP (amodify _) => apply RQP_modify; intros; reflexivity
  | |- RQP (if ?b then _ else _) => destruct b
  | |- RQP (match ?x with _ => _ end) => destruct x
  | |- RQP (let _ := _ in _) => cbv zeta
  | |- RQP (fun _ => _) =>
      let w := fresh "w" in intros w; cbn beta;
      repeat (match goal with |- context [match ?x with _ => _ end] => destruct x end); reflexivity
  end.

Ltac rqp_unf :=
  unfold aux, set_back, add_back, set_mode, set_msg, go_bad, set_adler_check, CRC2, CRC4, NEEDBITS, BITS, HOLD,
         DROPBITS, INITBITS, BYTEBITS, DECODE1, DECODE2 in *.

Ltac rqp_tac := rqp_unf; repeat rqp_step.

Lemma RQP_PULLBYTE : RQP PULLBYTE.
Proof. intros w. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); reflexivity. Qed.

Lemma RQP_NEEDBITS_k : forall k n, RQP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply RQP_ret|].
  apply RQP_bind; [apply RQP_gr|]. intros b. destruct (b <? n); [|apply RQP_ret].
  apply RQP_bind; [apply RQP_PULLBYTE| intros; apply IH].
Qed.

Lemma RQP_DECODE_k : forall k p index need, RQP (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply RQP_bind; [apply RQP_gr| intros; apply RQP_gs].
  - apply RQP_bind; [apply RQP_gr|]. intros h. apply RQP_bind; [apply RQP_gr|]. intros b.
    apply RQP_bind; [apply RQP_gs|]. intros e. destruct (need e <=? b); [apply RQP_ret|].
    apply RQP_bind; [apply RQP_PULLBYTE| intros; apply IH].
Qed.

Lemma RQP_crc_input : forall copy, RQP (crc_input copy). Proof. intros copy w. reflexivity. Qed.

Create HintDb rqp.
Global Hint Resolve RQP_PULLBYTE RQP_NEEDBITS_k RQP_DECODE_k RQP_crc_input : rqp.

Lemma rq_fast : forall w, rq (w_s (inflate_fast w)) = rq (w_s w).
Proof.
  intros w. unfold inflate_fast. cbv zeta.
  destruct (iterZ _ _ _ _) as [f mm]. destruct mm as [[mode [msg|]]|]; reflexivity.
Qed.
Lemma RQP_modify_fast : RQP (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. apply RQP_modify. intros w. cbn [LOAD wset_r w_s]. rewrite rq_fast. reflexivity. Qed.
Global Hint Resolve RQP_modify_fast : rqp.

Ltac rqp_full := repeat (first [rqp_step | progress rqp_unf | solve [eauto with rqp]]).

Lemma RQP_DONE : RQP arm_DONE. Proof. unfold arm_DONE. rqp_full. Qed.
Global Hint Resolve RQP_DONE : rqp.
Lemma RQP_LENGTH : RQP arm_LENGTH. Proof. unfold arm_LENGTH. rqp_full. Qed.
Global Hint Resolve RQP_LENGTH : rqp.
Lemma RQP_CHECK : RQP arm_CHECK. Proof. unfold arm_CHECK. rqp_full. Qed.
Global Hint Resolve RQP_CHECK : rqp.
Lemma RQP_LIT : RQP arm_LIT. Proof. unfold arm_LIT. rqp_full. Qed.
Global Hint Resolve RQP_LIT : rqp.
Lemma RQP_MATCH : forall iv, RQP (arm_MATCH iv). Proof. intros. unfold arm_MATCH. rqp_full. Qed.
Global Hint Resolve RQP_MATCH : rqp.
Lemma RQP_DISTEXT : forall iv, RQP (arm_DISTEXT iv). Proof. intros. unfold arm_DISTEXT. rqp_full. Qed.
Global Hint Resolve RQP_DISTEXT : rqp.
Lemma RQP_DIST : forall iv, RQP (arm_DIST iv). Proof. intros. unfold arm_DIST. rqp_full. Qed.
Global Hint Resolve RQP_DIST : rqp.
Lemma RQP_LENEXT : forall iv, RQP (arm_LENEXT iv). Proof. intros. unfold arm_LENEXT. rqp_full. Qed.
Global Hint Resolve RQP_LENEXT : rqp.
Lemma RQP_LEN : forall iv, RQP (arm_LEN iv). Proof. intros. unfold arm_LEN. rqp_full. Qed.
Global Hint Resolve RQP_LEN : rqp.
Lemma RQP_LEN_ : forall iv, RQP (arm_LEN_ iv). Proof. intros. unfold arm_LEN_. rqp_full. Qed.
Global Hint Resolve RQP_LEN_ : rqp.
Lemma RQP_set_lens : forall a b, RQP (set_lens a b). Proof. intros. unfold set_lens. rqp_full. Qed.
Global Hint Resolve RQP_set_lens : rqp.
Lemma RQP_lens_repeat : forall a b, RQP (lens_repeat a b). Proof. intros. unfold lens_repeat. rqp_full. Qed.
Global Hint Resolve RQP_lens_repeat : rqp.
Lemma RQP_codelens_body : RQP codelens_body. Proof. unfold codelens_body. rqp_full. Qed.
Global Hint Resolve RQP_codelens_body : rqp.
Lemma RQP_codelens_while : forall k, RQP (codelens_while k).
Proof. induction k as [|k IH]; cbn [codelens_while]; rqp_full. Qed.
Global Hint Resolve RQP_codelens_while : rqp.
Lemma RQP_CODELENS : forall iv fl, RQP (arm_CODELENS iv fl). Proof. intros. unfold arm_CODELENS. rqp_full. Qed.
Global Hint Resolve RQP_CODELENS : rqp.
Lemma RQP_lenlens_while1 : forall k, RQP (lenlens_while1 k).
Proof. induction k as [|k IH]; cbn [lenlens_while1]; rqp_full. Qed.
Global Hint Resolve RQP_lenlens_while1 : rqp.
Lemma RQP_lenlens_while2 : forall k, RQP (lenlens_while2 k).
Proof. induction k as [|k IH]; cbn [lenlens_while2]; rqp_full. Qed.
Global Hint Resolve RQP_lenlens_while2 : rqp.
Lemma RQP_LENLENS : forall iv fl, RQP (arm_LENLENS iv fl). Proof. intros. unfold arm_LENLENS. rqp_full. Qed.
Global Hint Resolve RQP_LENLENS : rqp.
Lemma RQP_TABLE : forall iv fl, RQP (arm_TABLE iv fl). Proof. intros. unfold arm_TABLE. rqp_full. Qed.
Global Hint Resolve RQP_TABLE : rqp.
Lemma RQP_COPY : RQP arm_COPY. Proof. intros. unfold arm_COPY. rqp_full. Qed.
Global Hint Resolve RQP_COPY : rqp.
Lemma RQP_COPY_ : RQP arm_COPY_. Proof. intros. unfold arm_COPY_. rqp_full. Qed.
Global Hint Resolve RQP_COPY_ : rqp.
Lemma RQP_STORED : forall iv fl, RQP (arm_STORED iv fl). Proof. intros. unfold arm_STORED. rqp_full. Qed.
Global Hint Resolve RQP_STORED : rqp.
Lemma RQP_TYPEDO : forall iv fl, RQP (arm_TYPEDO iv fl). Proof. intros. unfold arm_TYPEDO. rqp_full. Qed.
Global Hint Resolve RQP_TYPEDO : rqp.
Lemma RQP_TYPE : forall iv fl, RQP (arm_TYPE iv fl). Proof. intros. unfold arm_TYPE. rqp_full. Qed.
Global Hint Resolve RQP_TYPE : rqp.
Lemma RQP_DICT : forall iv fl, RQP (arm_DICT iv fl). Proof. intros. unfold arm_DICT. rqp_full. Qed.
Global Hint Resolve RQP_DICT : rqp.
Lemma RQP_DICTID : forall iv fl, RQP (arm_DICTID iv fl). Proof. intros. unfold arm_DICTID. rqp_full. Qed.
Global Hint Resolve RQP_DICTID : rqp.
Lemma RQP_HCRC : RQP arm_HCRC. Proof. intros. unfold arm_HCRC. rqp_full. Qed.
Global Hint Resolve RQP_HCRC : rqp.
Lemma RQP_name_like : forall z, RQP (name_like z). Proof. intros. unfold name_like. rqp_full. Qed.
Global Hint Resolve RQP_name_like : rqp.
Lemma RQP_COMMENT : RQP arm_COMMENT. Proof. intros. unfold arm_COMMENT. rqp_full. Qed.
Global Hint Resolve RQP_COMMENT : rqp.
Lemma RQP_NAME : RQP arm_NAME. Proof. intros. unfold arm_NAME. rqp_full. Qed.
Global Hint Resolve RQP_NAME : rqp.
Lemma RQP_EXTRA : RQP arm_EXTRA. Proof. intros. unfold arm_EXTRA. rqp_full. Qed.
Global Hint Resolve RQP_EXTRA : rqp.
Lemma RQP_EXLEN : RQP arm_EXLEN. Proof. intros. unfold arm_EXLEN. rqp_full. Qed.
Global Hint Resolve RQP_EXLEN : rqp.
Lemma RQP_OS : RQP arm_OS. Proof. intros. unfold arm_OS. rqp_full. Qed.
Global Hint Resolve RQP_OS : rqp.
Lemma RQP_TIME : RQP arm_TIME. Proof. intros. unfold arm_TIME. rqp_full. Qed.
Global Hint Resolve RQP_TIME : rqp.
Lemma RQP_FLAGS : RQP arm_FLAGS. Proof. intros. unfold arm_FLAGS. rqp_full. Qed.
Global Hint Resolve RQP_FLAGS : rqp.
Lemma RQP_HEAD : forall iv, RQP (arm_HEAD iv). Proof. intros. unfold arm_HEAD. rqp_full. Qed.
Global Hint Resolve RQP_HEAD : rqp.
Lemma RQP_BAD : RQP arm_BAD. Proof. intros. unfold arm_BAD. rqp_full. Qed.
Global Hint Resolve RQP_BAD : rqp.
Lemma RQP_MEM : RQP arm_MEM. Proof. intros. unfold arm_MEM. rqp_full. Qed.
Global Hint Resolve RQP_MEM : rqp.
Lemma RQP_SYNC : RQP arm_SYNC. Proof. intros. unfold arm_SYNC. rqp_full. Qed.
Global Hint Resolve RQP_SYNC : rqp.
Lemma RQP_dispatch : forall iv fl, RQP (dispatch iv fl). Proof. intros. unfold dispatch. rqp_full. Qed.
Global Hint Resolve RQP_dispatch : rqp.

(** the loop: iterZ over the dispatch keeps reqwrap / reqbits *)
Lemma rq_inf_loop : forall iv fl w, rq (w_s (snd (inf_loop iv fl w))) = rq (w_s w).
Proof.
  intros iv fl w. unfold inf_loop. rewrite iterZ_nat. generalize (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) as n.
  intros n. revert w. induction n as [|n IH]; intros w; cbn [iterK_nat]; [reflexivity|].
  pose proof (RQP_dispatch iv fl w) as D. destruct (dispatch iv fl w) as [a w'|w'|rc w']; cbn [ares_w snd] in *.
  - rewrite IH. exact D.
  - exact D.
  - exact D.
Qed.

Ltac rq_ifs := cbv zeta; repeat (match goal with |- context [if ?b then _ else _] => destruct b end); reflexivity.

Lemma rq_s_rest : forall s r, rq (s_rest s r) = rq s. Proof. reflexivity. Qed.
Lemma rq_sA : forall s, rq (sA s) = rq s. Proof. intros s. unfold sA. rq_ifs. Qed.
Lemma rq_updw_core : forall s src e c, rq (updw_core s src e c) = rq s.
Proof. intros s src e c. unfold updw_core, sA. rq_ifs. Qed.
Lemma rq_uw_pure : forall s src e c ch s2, uw_pure s src e c ch = Some s2 -> rq s2 = rq s.
Proof.
  intros s src e c ch s2 H. unfold uw_pure in H. destruct (is_window_blk s) as [b|].
  - injection H; intros <-. apply rq_updw_core.
  - destruct ch as [[b g]|]; [|discriminate]. injection H; intros <-. rewrite rq_updw_core. reflexivity.
Qed.
Lemma rq_lv_pre : forall s c r, rq (fst (lv_pre s c r)) = rq s. Proof. intros s c r. unfold lv_pre. rq_ifs. Qed.
Lemma rq_lv_fin : forall fl s c r, rq (fst (lv_fin fl s c r)) = rq s. Proof. intros fl s c r. unfold lv_fin. rq_ifs. Qed.
Lemma rq_lv_mem : forall s c r, rq (fst (lv_mem s c r)) = rq s.
Proof. intros s c r. unfold lv_mem. cbn [fst]. rewrite <- (rq_lv_pre s c r). reflexivity. Qed.

(** the result: inflate_p keeps reqwrap / reqbits, at every flush *)
Theorem inflate_p_rq : forall ans s zc fl, rq (fst (fst (inflate_p ans s zc fl))) = rq s.
Proof.
  intros ans s zc fl. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p, inflate_m. rewrite Hc. reflexivity.
  - unfold inflate_p. rewrite (inflate_m_W0 dhooks) by exact Hc.
    pose proof (rq_inf_loop ivar_ref fl (W0 s zc)) as L.
    assert (E0 : rq (w_s (W0 s zc)) = rq s) by (unfold W0, s_entry; destruct (is_mode s =? TYPE); reflexivity).
    rewrite E0 in L.
    destruct (inf_loop ivar_ref fl (W0 s zc)) as [stop [s' c' r']]. cbn [snd w_s] in L.
    destruct stop as [|rc].
    + rewrite inf_leave_eq. unfold sbind. destruct (lv_cond fl (s_rest s' r') (c_rest c' r') r').
      * rewrite updatewindow_dh. cbn [mbind fst snd].
        destruct (uw_pure (s_rest s' r') _ _ _ ans) as [s2|] eqn:U; unfold sret; cbn [mbind fst snd].
        -- rewrite rq_lv_fin, (rq_uw_pure _ _ _ _ _ _ U), rq_s_rest. exact L.
        -- rewrite rq_lv_mem, rq_s_rest. exact L.
      * unfold sret. cbn [mbind fst snd]. rewrite rq_lv_fin, rq_s_rest. exact L.
    + unfold sret. cbn [fst snd]. exact L.
Qed.

Corollary inflate_p_reqwrap : forall ans s zc fl, is_reqwrap (fst (fst (inflate_p ans s zc fl))) = is_reqwrap s.
Proof. intros. pose proof (inflate_p_rq ans s zc fl) as H. unfold rq in H. injection H; intros; assumption. Qed.
Corollary inflate_p_reqbits : forall ans s zc fl, is_reqbits (fst (fst (inflate_p ans s zc fl))) = is_reqbits s.
Proof. intros. pose proof (inflate_p_rq ans s zc fl) as H. unfold rq in H. injection H; intros; assumption. Qed.
