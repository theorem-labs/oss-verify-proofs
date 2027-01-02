(*         (C, the arm budget;                    ): what each deflate API model call does to the budget's measure
   [sp3 s] = strstart - block_start + lookahead, read off the model functions (projections only; no record is compared).
   Tune, Prime, SetHeader, ResetKeep and Copy keep it; Reset, SetDictionary and deflateInit2_ leave it 0 (or keep it
   when the call refuses). deflate() and deflateParams (C', ZdCpTopU) are not here: they need the stream's facts. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate DeflateApi2
  DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDictU.
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Local Open Scope Z_scope.

Definition sp3 (s : deflate_state) : Z := ds_strstart s - ds_block_start s + ds_lookahead s.

Lemma tune_sp3 : forall s g l n c, sp3 (fst (deflateTune_m s g l n c)) = sp3 s.
Proof. intros s g l n c. unfold deflateTune_m. destruct (deflateStateCheck s); reflexivity. Qed.

Lemma sethdr_sp3 : forall s hid, sp3 (fst (deflateSetHeader_m s hid)) = sp3 s.
Proof. intros s hid. unfold deflateSetHeader_m. destruct (deflateStateCheck s || negb (ds_wrap s =? 2)); reflexivity. Qed.

Lemma flush_sp3 : forall s, sp3 (tr_flush_bits s) = sp3 s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush. destruct (ds_bi_valid s =? 16); [reflexivity|].
  destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.
Lemma prime_loop_sp3 : forall f s bits value, sp3 (deflatePrime_loop f s bits value) = sp3 s.
Proof.
  induction f as [|f IH]; intros s bits value; [reflexivity|]. cbn [deflatePrime_loop]. cbv zeta.
  destruct (_ =? 0); [| rewrite IH]; rewrite flush_sp3; reflexivity.
Qed.
Lemma prime_sp3 : forall s bits value, sp3 (fst (deflatePrime_m s bits value)) = sp3 s.
Proof.
  intros s bits value. unfold deflatePrime_m. destruct (deflateStateCheck s); [reflexivity|].
  destruct (_ || _); [reflexivity| apply prime_loop_sp3].
Qed.

Lemma resetkeep0_sp3 : forall s, sp3 (fst (deflateResetKeep s)) = sp3 s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|]. cbv zeta.
  destruct (ds_wrap _ <? 0); reflexivity.
Qed.
Lemma resetkeep_sp3 : forall s zc, sp3 (fst (deflateResetKeep_m s zc)) = sp3 s.
Proof.
  intros s zc. unfold deflateResetKeep_m. pose proof (resetkeep0_sp3 (set_strm s (cstrm_of_call zc))) as E.
  destruct (deflateResetKeep _) as [s1 rc]. exact E.
Qed.
Lemma lm_init_sp3 : forall s, sp3 (lm_init s) = 0.
Proof. intros s. rewrite lm_init_LM. reflexivity. Qed.
Lemma reset_sp3 : forall s zc, sp3 (fst (deflateReset_m s zc)) = 0 \/ sp3 (fst (deflateReset_m s zc)) = sp3 s.
Proof.
  intros s zc. unfold deflateReset_m, deflateReset. pose proof (resetkeep0_sp3 (set_strm s (cstrm_of_call zc))) as E.
  destruct (deflateResetKeep _) as [s1 rc]. cbv beta iota. destruct (rc =? Z_OK); cbn [fst].
  - left. apply lm_init_sp3.
  - right. exact E.
Qed.

Lemma setdict_sp3 : forall s zc d, sp3 (fst (deflateSetDictionary_m s zc d)) = 0
                                \/ sp3 (fst (deflateSetDictionary_m s zc d)) = sp3 s.
Proof.
  intros s zc d. destruct (deflateSetDictionary_m s zc d) as [s' zr] eqn:E. cbn [fst].
  destruct (ZdRdiDictU.dict_cases s zc d s' zr E) as [(-> & _)|(_ & _ & _ & _ & -> & _)]; [right; reflexivity| left].
  pose proof (ZdRdiDictU.dict_written (set_strm s (cstrm_of_call zc)) d) as (_ & L & _ & _ & _ & B).
  unfold sp3. rewrite L, B. lia.
Qed.

(** deflateInit2_ under the DSL's hooks, from any tick: a stream it returns has the measure 0 *)
Lemma sLM_sp3 : forall g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method,
  sp3 (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) = 0.
Proof.
  intros. destruct (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as (S1 & S2 & _ & S4 & _).
  unfold sp3. rewrite S1, S2, S4. reflexivity.
Qed.
Lemma init2_sp3 : forall t sc cf zc lvl method wb ml st a g' ds,
  deflateInit2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> sp3 ds = 0.
Proof.
  intros t sc cf zc lvl method wb ml st a g' ds E Hs.
  destruct (ZLogDefInit.deflateInit2_run ZHooksD.req_fa t sc cf zc lvl method wb ml st ZLogDefInit.req_fa_ok)
    as (r & g2 & E2 & _ & _ & CASES).
  change (ZLogDefInit.ggh t sc cf 0 []) with (ZHooksD.mkG t sc cf []) in E2. rewrite E2 in E. injection E as <- _.
  destruct CASES as [[N _]|(_ & _ & _ & _ & _ & _ & Hr & _)]; [rewrite N in Hs; discriminate Hs|].
  rewrite Hr in Hs. injection Hs as <-.
  unfold ZLogDefInit.gsOK. apply sLM_sp3.
Qed.

(* ---------------------------------------------------------------------------------------------------------------- *)
(** zlib 1.4 (      ,           ): the rows the arms run at 1.4 (spec/zmodel/Api14).  Prime keeps the measure (the
    pending move touches the pending buffer only); Reset leaves it 0; SetDictionary's new refusal keeps it;
    deflateInit2_ under the DSL's zero-filling hooks is the 1.3.1 row (ZLogCompress.deflateInit2_14_G0).
    ResetKeep is the row that changed: 1.4 sets block_start to the UNSIGNED WORD read of strstart and lookahead to 0,
    so the measure after it is [strstart - strstart mod 2^32]: 0 exactly when strstart is a u32.  That premise is a
    stream fact (BudKeepC.Pdef's DeflateInv.DI gives strstart <= 2 * w_size), so arm 13 moves to the arms that read
    the stream's facts. *)
Lemma pend_to_start_sp3 : forall s, sp3 (Api14.pend_to_start s) = sp3 s.
Proof. intros s. unfold Api14.pend_to_start. destruct (negb _); reflexivity. Qed.
Lemma prime14_sp3 : forall s bits value, sp3 (fst (Api14.deflatePrime14_m s bits value)) = sp3 s.
Proof.
  intros s bits value. unfold Api14.deflatePrime14_m. destruct (deflateStateCheck s); [reflexivity|].
  destruct (_ || _); [reflexivity|]. cbv zeta. destruct (_ <? _); cbn [fst]; [apply pend_to_start_sp3|].
  rewrite prime_loop_sp3. apply pend_to_start_sp3.
Qed.

Lemma setdict14_sp3 : forall s zc d, sp3 (fst (Api14.deflateSetDictionary14_m s zc d)) = 0
                                  \/ sp3 (fst (Api14.deflateSetDictionary14_m s zc d)) = sp3 s.
Proof.
  intros s zc d. unfold Api14.deflateSetDictionary14_m. destruct (_ && _); [right; reflexivity| apply setdict_sp3].
Qed.

Lemma resetkeep14_proj : forall s, deflateStateCheck s = false ->
  ds_strstart (fst (Api14.deflateResetKeep14 s)) = ds_strstart s
  /\ ds_block_start (fst (Api14.deflateResetKeep14 s)) = ds_strstart s mod 2 ^ 32
  /\ ds_lookahead (fst (Api14.deflateResetKeep14 s)) = 0.
Proof.
  intros s C. unfold Api14.deflateResetKeep14. rewrite C. cbv zeta.
  pose proof (Api14.rk_prefix_keeps s) as (_ & _ & K). revert K.
  generalize (Api14.rk_prefix s). intros x K.
  split; [exact K| split; [rewrite <- K; reflexivity| reflexivity]].
Qed.
Lemma resetkeep14_sp3 : forall s zc, 0 <= ds_strstart s < 2 ^ 32 ->
  sp3 (fst (Api14.deflateResetKeep14_m s zc)) = 0 \/ sp3 (fst (Api14.deflateResetKeep14_m s zc)) = sp3 s.
Proof.
  intros s zc SS. unfold Api14.deflateResetKeep14_m.
  destruct (deflateStateCheck (set_strm s (cstrm_of_call zc))) eqn:C.
  - right. unfold Api14.deflateResetKeep14. rewrite C. reflexivity.
  - left. destruct (resetkeep14_proj _ C) as (A1 & A2 & A3).
    destruct (Api14.deflateResetKeep14 _) as [s1 rc]. cbv beta iota. cbn [fst] in *. unfold sp3. rewrite A1, A2, A3.
    change (ds_strstart (set_strm s (cstrm_of_call zc))) with (ds_strstart s). rewrite Z.mod_small by exact SS. lia.
Qed.
Lemma reset14_sp3 : forall s zc, sp3 (fst (Api14.deflateReset14_m s zc)) = 0 \/ sp3 (fst (Api14.deflateReset14_m s zc)) = sp3 s.
Proof.
  intros s zc. unfold Api14.deflateReset14_m, Api14.deflateReset14.
  pose proof (Api14.deflateResetKeep14_ret (set_strm s (cstrm_of_call zc))) as R.
  destruct (deflateStateCheck (set_strm s (cstrm_of_call zc))) eqn:C.
  - right. unfold Api14.deflateResetKeep14. rewrite C. reflexivity.
  - left. destruct (Api14.deflateResetKeep14 _) as [s1 rc]. cbn [snd] in R. subst rc. cbv beta iota.
    change (Z_OK =? Z_OK) with true. cbv beta iota. cbn [fst]. rewrite ZLogCompress.lm_init14_eq. apply lm_init_sp3.
Qed.

Lemma init2_14_sp3 : forall t sc cf zc lvl method wb ml st a g' ds,
  Api14.deflateInit2_14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> sp3 ds = 0.
Proof. intros t sc cf zc lvl method wb ml st a g' ds. rewrite ZLogCompress.deflateInit2_14_G0. apply init2_sp3. Qed.

(** deflateCopy_ under any hooks: a copy it returns has the source's measure (only block ids change) *)
Lemma prog_bind_ret : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) r,
  Prog.mbind m f = Prog.MRet r -> exists a, m = Prog.MRet a /\ f a = Prog.MRet r.
Proof. intros A B m f r E. destruct m; cbn in E; try discriminate E. exists a. split; [reflexivity| exact E]. Qed.
Lemma copy_sp3 : forall {G} (hk : zhooks G) s g a g' dd, Api14.deflateCopy14_m hk s g = Prog.MRet (a, g') -> fst a = Some dd ->
  sp3 dd = sp3 s.
Proof.
  intros G hk s g a g' dd E Hs. unfold Api14.deflateCopy14_m in E. destruct (deflateStateCheck s).
  { cbn in E. injection E as <- _. discriminate Hs. }
  unfold sbind in E. apply prog_bind_ret in E as ([r0 g1] & _ & E). cbn [fst snd] in E.
  destruct r0 as [[b0 x0]|]; [| cbn in E; injection E as <- _; discriminate Hs].
  apply prog_bind_ret in E as ([rw g2] & _ & E). cbn [fst snd] in E.
  apply prog_bind_ret in E as ([rp g3] & _ & E). cbn [fst snd] in E.
  apply prog_bind_ret in E as ([rh g4] & _ & E). cbn [fst snd] in E.
  apply prog_bind_ret in E as ([rb g5] & _ & E). cbn [fst snd] in E.
  destruct rw as [[bw ?]|], rp as [[bp ?]|], rh as [[bh ?]|], rb as [[bb ?]|];
    try (cbn in E; injection E as <- _; injection Hs as <-; reflexivity);
    unfold sbind in E;
    repeat (apply prog_bind_ret in E as ([? ?] & _ & E); cbn [fst snd] in E);
    cbn in E; injection E as <- _; discriminate Hs.
Qed.
