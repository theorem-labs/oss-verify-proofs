(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the staged form-A text                              re-pathed by tool (names moved under Orig: 11) *)
(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's word B2, step 1): the deflate arms whose block-boundary row needs the slot's dsk_rdi keep
   [BlkDef.dblk]: the MIRROR of BudKeepC's per-op triples in the form the lift has at hand: the budget's whole
   precondition (dbud B d, PSd d, SB d) beside dblk d. want_def needs no new proof: BudKeepC.dT_want_def_ps (the
   slot's Pdef, hence its dsk_rdi) and BlkKeepC.dT_want_def_blk (its dsk_blk) are joined by BudKeepC.dT_and.
   EDITION 4: reset 13 (      's blk_reset14 and blk_resetkeep14), push 10 (blk_deflate_gm), params 4
   (BlkApi.blk_params_pm) and set-dictionary 6 (blk_setdict14); edition 1 (        ) had reset 13 only, edition 2
   (        ) 13 and 10, edition 3 (        ) 13, 10 and 4.
   A NEW standalone text; no existing text is touched. No open proof and no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate DeflateApi2
  DeflateGz DeflInitLib DeflateHdrpDef.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate DeflateApi2 DeflateGz DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen ArmSpec VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepB BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiBlkDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BlkApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Export BlkKeepOps.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** the tail of a walk that keeps [dblk] (the mirror of BudKeepC's kb_tail) *)
Ltac kk_tail :=
  repeat lazymatch goal with
         | |- dT dblk (bindD _ _) _ => eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros ?]
         | |- dT _ (if _ then _ else _) _ => apply dT_if
         | |- dT _ (match ?x with _ => _ end) _ => destruct x eqn:?
         | |- dT _ (DslPrimD.ret _) _ => apply dT_ret; auto
         | |- dT _ (retD _) _ => apply dT_ret; auto
         | |- dT _ (let _ := _ in _) _ => cbv zeta
         end.

Section BlkPush.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).
  #[local] Abbreviation DBLK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk.
  #[local] Abbreviation DRDI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiDefU.dsk_rdi.

  (** want_def under the budget's precondition and dblk: its stream has the budget's bound, its facts and dsk_blk *)
  Lemma dT_want_def_psk : forall B, 0 <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (want_def dmalloc dfree get_so set_so)
       (fun w d => ((dbud B d /\ SB d) /\ WB B w /\ WP w d) /\ (dblk d /\ WK w)).
  Proof.
    intros B HB. apply dT_and.
    - eapply dT_conseq; [apply (dT_want_def_ps dmalloc dfree get_so set_so B HB)| intros d [Hb _]; exact Hb| intros a d H; exact H].
    - eapply dT_conseq; [apply (dT_want_def_blk dmalloc dfree get_so set_so)| intros d [_ Hk]; exact Hk| intros a d H; exact H].
  Qed.

  (** reset (zlib 1.4): deflateReset keeps dsk_blk (blk_reset14); 1.4's deflateResetKeep does for a stream that has
      dsk_rdi (blk_resetkeep14), which the stream's facts give (Pdef's second conjunct) *)
  Lemma kk_op13 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 13) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_reset_r2, znote. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    apply (dT_conseq _ (fun d => dblk d /\ (DBLK ds /\ DRDI ds z)) _ (fun _ => dblk));
      [| intros d [[_ [_ Pd]] [Kd Wk]]; split; [exact Kd| split; [exact Wk| exact (proj1 (proj2 Pd))]]| auto].
    apply dT_pre_and. intros [WKw RD].
    (* r2 (         ): op_def_reset_r2 reads no flag, has no refusal and always calls deflateReset *)
    assert (BND : forall ds' zr, Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds', zr) -> DBLK ds').
    { intros ds' zr E.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) WKw) as R.
      rewrite E in R. cbn [fst] in R. exact R. }
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E. cbv beta iota zeta.
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact (BND _ _ eq_refl)| intros ?].
    kk_tail.
  Qed.

  (** push (edition 2 of this text): want_def's stream has its facts and dsk_blk; deflate() keeps dsk_blk for a
      stream that has dsk_rdi (      's blk_deflate_gm, with 0 <= flush from BudKeepC.def_flushes_range); the mirror
      of BudKeepC.kb_op10's walk with the invariant [dblk d /\ Pdef (d_t d) z ds] *)
  Lemma kk_op10 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 10) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_push_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    set (J := fun d : DS => dblk d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Kd Pd] E1 E2 E3. split; [eapply dblk_eqh; [exact Kd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => (J d /\ SB d) /\ DBLK ds) _ (fun _ => dblk));
      [| intros d [[[_ Sd] [_ Pd]] [Kd Wk]]; split; [split; [split; assumption| exact Sd]| exact Wk]| auto].
    apply dT_pre_and. intros WKw.
    (* t <- zget *)
    eapply dT_bind; [apply dT_tget_val| intros t]. cbv beta.
    set (J1 := fun d : DS => J d /\ t = d_t d).
    assert (TJ1 : tri J1).
    { intros d d' [Jd Et] E1 E2 E3. split; [exact (TJ d d' Jd E1 E2 E3)| rewrite E2; exact Et]. }
    apply (dT_conseq _ (fun d => J1 d /\ SB d) _ (fun _ => dblk));
      [| intros d [[Jd Sd] Et]; split; [split; assumption| exact Sd]| auto].
    destruct (negb (zt_in_ok t && zt_out_ok t)).
    { apply dT_ret. intros d [[[Kd _] _] _]. exact Kd. }
    (* inb <- stage SC_IN K_RAW *)
    eapply dT_bind; [apply (dT_stage_val _ _ J1 TJ1)| intros inb]. cbv beta. apply dT_pre_and. intros [IB IL].
    assert (TJS : tri (fun d => J1 d /\ SB d)).
    { intros d d' [Jd [S1 S2]] E1 E2 E3. split; [exact (TJ1 d d' Jd E1 E2 E3)|]. unfold SB. rewrite E1, E3. split; assumption. }
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJS (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
    eapply dT_bind; [apply (dT_KT _ _ TJS (KT_choice _))| intros fl].
    eapply dT_bind; [apply (dT_hdget_val _ _ TJS)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[[[Kc Pc] Etc] Sc] Eg].
    (* r2 (         ): no guard in the driver; this keep never used it (blk_deflate_gm takes no guard premise) *)
    destruct (deflate_gm gzh ds (mkZCall inb (Z.of_N oc) z) (def_flushes fl)) as [ds' zr] eqn:EG.
    (* deflate() keeps dsk_blk (      's row) *)
    assert (BND : DBLK ds').
    { destruct Pc as (R4 & RD & _).
      assert (F0 : 0 <= def_flushes fl) by (pose proof (def_flushes_range fl) as FR; unfold Z_NO_FLUSH in FR; lia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiSymLoU.blk_deflate_gm gzh ds z
                    (mkZCall inb (Z.of_N oc) z) (def_flushes fl) F0 RD WKw) as C.
      rewrite EG in C. cbn [fst] in C. exact C. }
    apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d Ed; subst d; exact Kc| auto].
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kk_tail.
  Qed.

  (** params (edition 3 of this text): the same stream re-filed, then deflateParams_pm, which keeps dsk_blk under the
      stream's facts (      's BlkApi.blk_params_pm: its side premises are Pdef's conjuncts); the mirror of
      BudKeepC.kb_op4's walk. THIS IS THE ARM THE CARRIER IS FOR: its own keep. *)
  Lemma kk_op4 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 4) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_params_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    set (J := fun d : DS => dblk d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Kd Pd] E1 E2 E3. split; [eapply dblk_eqh; [exact Kd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => J d /\ DBLK ds) _ (fun _ => dblk));
      [| intros d [[_ [_ Pd]] [Kd Wk]]; split; [split; assumption| exact Wk]| auto].
    apply dT_pre_and. intros WKw.
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros lv].
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros stc].
    eapply dT_bind; [apply (dT_KT _ _ TJ KT_tget)| intros t].
    destruct (negb (zt_out_ok t)).
    { apply dT_ret. intros d [Kd _]. exact Kd. }
    (* the same stream, re-filed *)
    eapply (dT_bind _ _ _ (fun _ => J)).
    { unfold hstore, DslPrimD.modify. apply dT_modify. intros d [Kd Pd].
      split; [apply dblk_set; [exact Kd| cbn; intros z' ds' E; injection E as <- <-; exact WKw]| destruct d; exact Pd]. }
    intros ?.
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJ (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
    (* r2 (         ): no D2 / 14x / C1 refusal in the driver; this keep never used them (blk_params_pm takes no
       guard premise) *)
    eapply dT_bind; [apply (dT_hdget_val _ _ TJ)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[Kc Pc] Eg].
    destruct (deflateParams_pm gzh ds (mkZCall [] (Z.of_N oc) z) (-1 + Z.of_N lv) (Z.of_N stc)) as [ds' zr] eqn:EP.
    (* deflateParams_pm keeps dsk_blk (      's row) *)
    assert (BND : DBLK ds').
    { assert (OCZ : 0 <= Z.of_N oc <= 16384) by (unfold SC_OUT in OC; lia).
      destruct Pc as (R4 & RD & TI & TO & DT & HD & HF1 & HF2). rewrite <- Eg in HD, HF1, HF2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkApi.blk_params_pm gzh ds z (Z.of_N oc)
                    (-1 + Z.of_N lv) (Z.of_N stc) R4 RD TI TO DT
                    ltac:(change (2 ^ 31) with 2147483648; lia) HD HF1 HF2 WKw) as C.
      rewrite EP in C. cbn [fst] in C. exact C. }
    apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d Ed; subst d; exact Kc| auto].
    destruct (deflatePending14_m ds') as [[x1 x2] x3].
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kk_tail.
  Qed.

  (** set-dictionary (edition 4 of this text): 1.4's deflateSetDictionary keeps dsk_blk for a stream that has
      dsk_rdi (      's blk_setdict14). The budget keeps this arm with no stream fact (BudKeepB.kb_op6); dblk's row
      needs dsk_rdi, so this keep has the form of the three above. The walk: want_def, zget, the dictionary staged,
      the call, the store. *)
  Lemma kk_op6 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 6) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_setdict, znote. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    apply (dT_conseq _ (fun d => dblk d /\ (DBLK ds /\ DRDI ds z)) _ (fun _ => dblk));
      [| intros d [[_ [_ Pd]] [Kd Wk]]; split; [exact Kd| split; [exact Wk| exact (proj1 (proj2 Pd))]]| auto].
    apply dT_pre_and. intros [WKw RD].
    (* t <- zget *)
    eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros t].
    destruct (negb (zt_dict_ok t)); [apply dT_ret; auto|].
    (* d <- stage SC_DICT K_RAW *)
    eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros dd].
    destruct (Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dd) as [ds' zr] eqn:E. cbv beta iota zeta.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiSymLoU.blk_setdict14 ds z (mkZCall [] 0 z) dd RD WKw) as R.
    rewrite E in R. cbn [fst] in R.
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact R| intros ?].
    kk_tail.
  Qed.
End BlkPush.
