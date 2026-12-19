(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad MSafe MSafeR Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness ZTarget ZApiD ZHarnessD ZOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInstD ZInstOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Target.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Section Leak.
Context {St ptr : Type}.
Variable own : list ptr -> assn St.
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.

Definition lown (X : list ptr) : assn St := fun s mo => exists Y, own (Y ++ X) s mo.

Lemma lown_of_own : forall X s mo, own X s mo -> lown X s mo.
Proof. intros X s mo H. exists []. exact H. Qed.

Lemma lown_perm : forall X Y s mo, Permutation X Y -> lown X s mo -> lown Y s mo.
Proof. intros X Y s mo HP [L H]. exists L. eapply Hperm; [|exact H]. apply Permutation_app_head. exact HP. Qed.

Lemma lown_leak : forall L X s mo, lown (L ++ X) s mo -> lown X s mo.
Proof. intros L X s mo [Y H]. exists (Y ++ L). rewrite <- app_assoc. exact H. Qed.
Lemma lown_leak1 : forall p X s mo, lown (p :: X) s mo -> lown X s mo.
Proof. intros p X. apply (lown_leak [p]). Qed.

Lemma lown_frameR {A} (m : Monad.M St A) :
  (forall X, mspecR (own X) m (fun _ => own X)) -> forall X, mspecR (lown X) m (fun _ => lown X).
Proof.
  intros H X. unfold lown. apply mspecR_exI. intros Y. eapply mspecR_post; [apply H|].
  intros a s mo Ho. exists Y. exact Ho.
Qed.

Lemma lown_mallocR (raw_malloc : Z -> Monad.M St (option ptr)) (NMAX : Z) :
  (forall X n, 0 <= n -> mspecR (own X) (raw_malloc n)
     (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end)) ->
  forall X n, 0 <= n -> mspecR (lown X) (raw_malloc n)
     (fun r s mo => match r with Some p => lown (p :: X) s mo | None => NMAX <= n /\ lown X s mo end).
Proof.
  intros H X n Hn. unfold lown. apply mspecR_exI. intros Y. eapply mspecR_post; [apply (H (Y ++ X) n Hn)|].
  intros [p|] s mo Ho.
  - exists Y. eapply Hperm; [|exact Ho]. apply Permutation_middle.
  - destruct Ho as [Hge Ho]. split; [exact Hge|]. exists Y. exact Ho.
Qed.

Lemma lown_freeR (raw_free : ptr -> Monad.M St unit) :
  (forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X)) ->
  forall X p, mspecR (lown (p :: X)) (raw_free p) (fun _ => lown X).
Proof.
  intros H X p. unfold lown. apply mspecR_exI. intros Y.
  eapply mspecR_conseq; [apply (H (Y ++ X) p)| |].
  - intros s mo Ho. eapply Hperm; [|exact Ho]. apply Permutation_sym, Permutation_middle.
  - intros a s mo Ho. exists Y. exact Ho.
Qed.
End Leak.

Section TargetSafe.
Context {St ptr : Type}.
Variable za : zapiD.
Hypothesis ZOK : zapiD_ok za.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.

Variable own : list ptr -> assn St.

Definition NMAX : Z := 2 ^ 62.

Hypothesis HdmR : forall X n, 0 <= n ->
  mspecR (own X) (raw_malloc n)
         (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end).
Hypothesis Hdf : forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hleak : forall p X s mo, own (p :: X) s mo -> own X s mo.
Hypothesis Herr : forall X bs, zlength bs <= INTERNAL_BUFSIZ ->
  mspecR (own X) (stderr_fprintf (St:=St) [bs]) (fun _ => own X).
Hypothesis Hfw : forall X bs, zlength bs <= INTERNAL_BUFSIZ ->
  mspecR (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X).
Hypothesis Hout : forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X).

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.

Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].

Definition optl (p : option ptr) : list ptr := match p with Some q => [q] | None => [] end.

Lemma mspecR_ret_ops {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecR P (ret ops a) Q.
Proof. intros H. red_ops. apply mspecR_ret. exact H. Qed.

Lemma mspecR_bind_ops {A B} (m : Monad.M St A) (f : A -> Monad.M St B) P Q1 Q :
  mspecR P m Q1 -> (forall a, mspecR (Q1 a) (f a) Q) -> mspecR P (bind ops m f) Q.
Proof. intros H1 H2. red_ops. eapply mspecR_bind; eauto. Qed.

Lemma mspecR_unr_ops {A} (Q : A -> assn St) : mspecR (fun _ _ => False) (unreachable ops) Q.
Proof. red_ops. apply mspecR_munr. Qed.

Lemma malloc_ops : forall X n, 0 <= n < NMAX ->
  mspecR (own X) (lib_malloc ops n) (fun r s mo => match r with Some _ => own (optl r ++ X) s mo | None => False end).
Proof.
  intros X n Hn. red_ops. eapply mspecR_post; [apply (HdmR X n (proj1 Hn))|].
  intros [p|] s mo H; cbn [optl app]; [exact H | destruct H as [H _]; lia].
Qed.

Lemma must_malloc_ops : forall X n, 0 <= n < NMAX ->
  mspecR (own X) (must_malloc ops n) (fun p => own (p :: X)).
Proof.
  intros X n Hn. unfold must_malloc. eapply mspecR_bind_ops; [apply malloc_ops; exact Hn|].
  intros [p|]; cbn [optl app]; [apply mspecR_ret_ops; intros s mo H; exact H | apply mspecR_unr_ops].
Qed.

Lemma free_ops : forall X p, mspecR (own (optl p ++ X)) (lib_free ops p) (fun _ => own X).
Proof. intros X [p|]; red_ops; cbn [optl app]; [apply Hdf| apply mspecR_ret; auto]. Qed.

Lemma own_leak_list : forall L X s mo, own (L ++ X) s mo -> own X s mo.
Proof. induction L as [|p L IH]; intros X s mo H; [exact H|]. apply IH. eapply Hleak. exact H. Qed.

Lemma own_leak_mid : forall p L X s mo, own (p :: L ++ X) s mo -> own (p :: X) s mo.
Proof.
  intros p L X s mo H. apply (own_leak_list L). eapply Hperm; [| exact H]. apply Permutation_middle.
Qed.

Lemma dwbits_range : forall p, 9 <= dwbits p <= 15.
Proof. intros p. unfold dwbits. pose proof (Z.mod_pos_bound p 8 ltac:(lia)). destruct (Z.eqb_spec (8 + p mod 8) 8); lia. Qed.

Lemma dmem_range : forall p, 1 <= dmem p <= 9.
Proof. intros p. unfold dmem. pose proof (Z.mod_pos_bound p 9 ltac:(lia)). lia. Qed.

Lemma zd_sizes : forall p,
  0 <= zd_dstate < NMAX /\ 0 <= zd_dwin p < NMAX /\ 0 <= zd_dprev p < NMAX /\ 0 <= zd_dhead p < NMAX /\ 0 <= zd_dpend p < NMAX
  /\ 0 <= zd_isize < NMAX /\ 0 <= zd_wsize < NMAX.
Proof.
  intros p. pose proof (dwbits_range p) as Hw. pose proof (dmem_range p) as Hm.
  assert (A : 0 < 2 ^ dwbits p <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (B : 0 < 2 ^ (dmem p + 7) <= 2 ^ 16) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (C : 0 < 2 ^ (dmem p + 6) <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  unfold zd_dstate, zd_dwin, zd_dprev, zd_dhead, zd_dpend, zd_isize, zd_wsize, NMAX.
  change (2 ^ 15) with 32768 in *. change (2 ^ 16) with 65536 in *. change (2 ^ 62) with 4611686018427387904. lia.
Qed.

Lemma zlength_app' {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.

Lemma dec_digits_n_len : forall fuel n acc, 0 <= n < 10 ^ Z.of_nat fuel -> (0 < fuel)%nat ->
  zlength (dec_digits_n fuel n acc) <= Z.of_nat fuel + zlength acc.
Proof.
  induction fuel as [|f IH]; intros n acc Hn Hf; [lia|].
  cbn [dec_digits_n]. destruct (Z.ltb_spec n 10).
  - unfold zlength. cbn [length]. lia.
  - destruct f as [|f']; [cbn in Hn; lia|].
    etransitivity; [apply IH; [|lia]|].
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hn by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
    + unfold zlength. cbn [length]. lia.
Qed.

Lemma Zsdecimal_len : forall rc, - 2^31 <= rc < 2^31 -> zlength (Zsdecimal rc) <= 11.
Proof.
  intros rc Hrc. unfold Zsdecimal, Zdecimal.
  assert (H10 : forall n, 0 <= n <= 2^31 -> zlength (dec_digits_n 64 n []) <= 10).
  { intros n Hn.
    assert (E : dec_digits_n 64 n [] = dec_digits_n 10 n []).
    { clear - Hn. assert (G : forall f1 f2 m acc, 0 <= m < 10 ^ Z.of_nat f1 -> (f1 <= f2)%nat -> (0 < f1)%nat -> dec_digits_n f2 m acc = dec_digits_n f1 m acc).
      { induction f1 as [|f1 IH]; intros f2 m acc Hm Hle Hpos; [lia|]. destruct f2 as [|f2]; [lia|]. cbn [dec_digits_n].
        destruct (Z.ltb_spec m 10); [reflexivity|]. destruct f1 as [|f1']; [cbn in Hm; lia|].
        apply IH; [|lia|lia]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hm by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
      apply G; [|lia|lia]. change (10 ^ Z.of_nat 10) with 10000000000. lia. }
    rewrite E. pose proof (dec_digits_n_len 10 n [] ltac:(change (10 ^ Z.of_nat 10) with 10000000000; lia) ltac:(lia)) as L.
    unfold zlength in *. cbn [length] in L. lia. }
  destruct (Z.ltb_spec rc 0).
  - pose proof (H10 (- rc) ltac:(lia)) as L. unfold zlength in *. cbn [length]. lia.
  - pose proof (H10 rc ltac:(lia)). lia.
Qed.

Lemma msg_err_len : forall what rc, zlength what <= 20 -> - 2^31 <= rc < 2^31 -> zlength (msg_err what rc) <= INTERNAL_BUFSIZ.
Proof.
  intros what rc Hw Hrc. unfold msg_err. rewrite !zlength_app'. pose proof (Zsdecimal_len rc Hrc).
  change (zlength (str " error: "%string)) with 8. change (zlength [10]) with 1. unfold INTERNAL_BUFSIZ. lia.
Qed.

Lemma err_ops : forall X what rc, zlength what <= 20 -> - 2^31 <= rc < 2^31 ->
  mspecR (own X) (out_stderr ops (msg_err what rc)) (fun _ => own X).
Proof. intros X what rc Hw Hrc. red_ops. apply Herr. apply msg_err_len; assumption. Qed.

Lemma fw_ops : forall X bs, zlength bs <= INTERNAL_BUFSIZ -> mspecR (own X) (out_stderr_fw ops bs) (fun _ => own X).
Proof. intros X bs Hb. red_ops. apply Hfw. exact Hb. Qed.

Definition blk5 (b : ptr * ptr * ptr * ptr * ptr) : list ptr :=
  let '(sp, wp, pp, hp, bp) := b in [bp; hp; pp; wp; sp].

Lemma deflate_init2D_mspec : forall X p,
  mspecR (own X) (deflate_init2D ops p) (fun b => own (blk5 b ++ X)).
Proof.
  intros X p. destruct (zd_sizes p) as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_init2D.
  eapply mspecR_bind_ops; [apply must_malloc_ops; exact H1|]. intros sp.
  eapply mspecR_bind_ops; [apply must_malloc_ops; exact H2|]. intros wp.
  eapply mspecR_bind_ops; [apply must_malloc_ops; exact H3|]. intros pp.
  eapply mspecR_bind_ops; [apply must_malloc_ops; exact H4|]. intros hp.
  eapply mspecR_bind_ops; [apply must_malloc_ops; exact H5|]. intros bp.
  apply mspecR_ret_ops. intros s mo H. exact H.
Qed.

Lemma deflate_endD_mspec : forall X b, mspecR (own (blk5 b ++ X)) (deflate_endD ops b) (fun _ => own X).
Proof.
  intros X [[[[sp wp] pp] hp] bp]. unfold deflate_endD, blk5.
  eapply mspecR_bind_ops; [apply (free_ops _ (Some bp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_ops _ (Some hp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_ops _ (Some pp))|]. intro.
  eapply mspecR_bind_ops; [apply (free_ops _ (Some wp))|]. intro.
  apply (free_ops X (Some sp)).
Qed.

Definition d8_okD (d8 : list Z) : Prop := 1 <= zlength d8 <= ZD_MAX /\ bytesD d8.

Lemma pbyte_range : forall d8, d8_okD d8 -> 0 <= pbyte d8 < 256.
Proof.
  intros [|b d8] [Hl Hb]; [unfold zlength in Hl; cbn in Hl; lia|]. cbn [pbyte]. exact (Forall_inv Hb).
Qed.

Lemma dictD_ok : forall d8, d8_okD d8 -> bytesD (dictD d8) /\ zlength (dictD d8) < 256.
Proof.
  intros d8 Hd. pose proof (pbyte_range d8 Hd) as Hp. destruct Hd as [Hl Hb]. unfold dictD, dictlen.
  set (k := if zlength d8 <? pbyte d8 then zlength d8 else pbyte d8).
  assert (Hk : 0 <= k <= zlength d8 /\ k < 256) by (subst k; destruct (Z.ltb_spec (zlength d8) (pbyte d8)); lia). clearbody k.
  split.
  - unfold bytesD, ztake in *. rewrite <- (firstn_skipn (Z.to_nat k) d8) in Hb. exact (proj1 (proj1 (Forall_app _ _ _) Hb)).
  - rewrite zlength_ztake by lia. lia.
Qed.

Definition tdd_ok (t : @tdd_out ptr) : Prop := zlength (tdd_comprc t) < 2 ^ 32.

Lemma test_dict_deflateD_mspec : forall X d8, d8_okD d8 ->
  mspecR (own X) (test_dict_deflateD ops za d8) (fun t s mo => own (tdd_cp t :: X) s mo /\ tdd_ok t).
Proof.
  intros X d8 Hd. pose proof (pbyte_range d8 Hd) as Hp. pose proof (dictD_ok d8 Hd) as [Hdb Hdl]. destruct Hd as [Hlen Hb].
  unfold test_dict_deflateD.
  eapply mspecR_bind_ops; [apply deflate_init2D_mspec|]. intros b.

  pose proof (zo_setdictD ZOK (pbyte d8) (dictD d8) Hp) as RC.
  destruct (dd_setdict za (dd_init za (pbyte d8)) (dictD d8)) as [ds1 rc1] eqn:ESD. cbn [snd] in RC. subst rc1.
  rewrite Z.eqb_refl. cbn [negb].

  pose proof (zo_boundD ZOK ds1 (zlength d8) ltac:(lia)) as HB.
  destruct (Z.leb_spec 0 (dd_bound za ds1 (zlength d8))) as [HB0|HB0]; [| exfalso; lia].
  destruct (Z.leb_spec (dd_bound za ds1 (zlength d8)) ZDB_MAX) as [HB1|HB1]; [| exfalso; lia]. cbn [andb negb].
  set (cl := 100 + 2 * dd_bound za ds1 (zlength d8)).
  assert (Hcl : 100 <= cl <= 100 + 2 * ZDB_MAX) by (subst cl; lia). clearbody cl. unfold ZDB_MAX in Hcl.
  eapply mspecR_bind_ops; [apply must_malloc_ops; unfold NMAX; lia|]. intros cp.

  pose proof (zo_deflateD ZOK (pbyte d8) (dictD d8) d8 cl Z_FINISH Hp Hdb Hdl Hb ltac:(unfold ZD_MAX in Hlen; lia) ltac:(lia) ltac:(unfold Z_FINISH; lia)) as DF.
  cbv zeta in DF. rewrite ESD in DF. cbn [fst] in DF.
  destruct (dd_deflate za d8 ds1 cl Z_FINISH) as [[[ds2 consumed] bs] rc]. destruct DF as [DF1 DF2].
  destruct (Z.leb_spec 0 consumed) as [HC0|HC0]; [| exfalso; lia]. destruct (Z.leb_spec consumed (zlength d8)) as [HC1|HC1]; [| exfalso; lia].
  destruct (Z.leb_spec (zlength bs) cl) as [HC2|HC2]; [| exfalso; lia]. cbn [andb negb].
  assert (LC : zlength (bs ++ zrepeat 0 (cl - zlength bs)) = cl) by (rewrite zlength_app', zlength_zrepeat; lia).
  destruct (rc =? Z_STREAM_END).
  -
    eapply mspecR_bind_ops.
    { eapply mspecR_pre; [apply (deflate_endD_mspec (cp :: X) b)|]. intros s mo H. eapply Hperm; [| exact H]. apply Permutation_middle. }
    intro. eapply mspecR_bind_ops.
    { instantiate (1 := fun _ => own (cp :: X)). destruct (dd_end za ds2 =? Z_OK); [apply mspecR_ret_ops; auto|].
      apply err_ops; [vm_compute; discriminate | apply (zo_dendD ZOK)]. }
    intro. apply mspecR_ret_ops. intros s mo H. split; [exact H|]. unfold tdd_ok. cbn [tdd_comprc]. rewrite LC. lia.
  -
    eapply mspecR_bind_ops; [apply fw_ops; vm_compute; discriminate|]. intro.
    apply mspecR_ret_ops. intros s mo H. split; [| unfold tdd_ok; cbn [tdd_comprc]; rewrite LC; lia].
    cbn [tdd_cp]. exact (own_leak_mid cp (blk5 b) X s mo H).
Qed.

Lemma iloopD_mspec : forall fuel dict dictId k x w X,
  zo_JD ZOK k x -> (k < fuel)%nat ->
  mspecR (own (optl w ++ X)) (iloopD ops za fuel dict dictId x w)
         (fun r s mo => match r with
                        | ILDdone x' w' => own (optl w' ++ X) s mo /\ id_end za (ids_is x') = Z_OK
                        | ILDbaddict w' => own (optl w' ++ X) s mo
                        | ILDerr rc w' => own (optl w' ++ X) s mo /\ - 2 ^ 31 <= rc < 2 ^ 31
                        end).
Proof.
  destruct (zd_sizes 0) as (_ & _ & _ & _ & _ & _ & HW).
  induction fuel as [|f IH]; intros dict dictId k x w X HJ Hk; [lia|].
  cbn [iloopD].

  eapply mspecR_bind_ops with
    (Q1 := fun r1 s mo => let w1 := if id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match w with Some _ => false | None => true end then r1 else w in
                          own (optl w1 ++ X) s mo
                          /\ (if id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match w with Some _ => false | None => true end
                              then match r1 with Some _ => true | None => false end else true) = true).
  { destruct (id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match w with Some _ => false | None => true end) eqn:EW.
    - apply andb_true_iff in EW. destruct EW as [_ Ew]. destruct w as [q|]; [discriminate|]. cbn [optl app].
      eapply mspecR_post; [apply malloc_ops; exact HW|]. intros [p|] s mo H; [| exact (False_ind _ H)]. cbv zeta. split; [exact H | reflexivity].
    - apply mspecR_ret_ops. intros s mo H. cbv zeta. split; [exact H | reflexivity]. }
  intros r1. cbv beta. apply mspecR_pure. intros OKW.
  set (w1 := if id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && match w with Some _ => false | None => true end then r1 else w) in *.
  rewrite OKW.
  destruct (id_inflate za (ids_inp x) (ids_is x) (ids_ao x) true) as [[[is' consumed] bs] rc] eqn:EI.

  match goal with |- mspecR _ (bind ops (if ?c then _ else _) _) _ => set (wants2 := c) end.
  eapply mspecR_bind_ops with
    (Q1 := fun r2 s mo => own (optl (if wants2 then r2 else w1) ++ X) s mo
                          /\ (if wants2 then match r2 with Some _ => true | None => false end else true) = true).
  { destruct wants2 eqn:EW2.
    - subst wants2. apply andb_true_iff in EW2. destruct EW2 as [_ Ew1]. clearbody w1. destruct w1 as [q|]; [discriminate|]. cbn [optl app].
      eapply mspecR_post; [apply malloc_ops; exact HW|]. intros [p|] s mo H; [| exact (False_ind _ H)]. split; [exact H | reflexivity].
    - apply mspecR_ret_ops. intros s mo H. split; [exact H | reflexivity]. }
  intros r2. cbv beta. apply mspecR_pure. intros OKS. rewrite OKS.
  set (w2 := if wants2 then r2 else w1) in *. clearbody w2.

  pose proof (zo_JD_step ZOK k x dict dictId true true HJ) as ST.
  destruct (idl_step za dict dictId true true x) as [x'|[x'|x'|rc' x'|]].
  - destruct ST as (k' & -> & HJ'). apply (IH dict dictId k' x' w2 X HJ'). lia.
  - apply mspecR_ret_ops. intros s mo H. split; [exact H | exact ST].
  - apply mspecR_ret_ops. intros s mo H. exact H.
  - apply mspecR_ret_ops. intros s mo H. split; [exact H | exact ST].
  - exact (False_ind _ ST).
Qed.

Lemma test_dict_inflateD_mspec : forall X d8 t, d8_okD d8 -> tdd_ok t ->
  mspecR (own X) (test_dict_inflateD ops za d8 t) (fun _ => own X).
Proof.
  intros X d8 t [Hlen Hb] Ht. destruct (zd_sizes 0) as (_ & _ & _ & _ & _ & HI & _). unfold test_dict_inflateD.
  eapply mspecR_bind_ops; [apply must_malloc_ops; exact HI|]. intros sp.
  eapply mspecR_bind_ops; [apply must_malloc_ops; unfold NMAX, ZD_MAX in *; lia|]. intros up.
  pose proof (zo_JD_init ZOK (norm8 (tdd_comprc t)) (zlength d8) (norm8_bytes _) ltac:(rewrite norm8_length; exact Ht) ltac:(unfold ZD_MAX in Hlen; lia)) as J0.
  eapply mspecR_bind_ops.
  { apply (iloopD_mspec ZDI_FUEL (dictD d8) (tdd_dictId t) 2%nat _ None (up :: sp :: X) J0). unfold ZDI_FUEL. lia. }
  intros [x w|w|rc w]; cbn [optl app].
  - apply mspecR_pure. intros E. rewrite E, Z.eqb_refl.
    eapply mspecR_bind_ops; [apply free_ops|]. intro.
    eapply mspecR_bind_ops.
    { eapply mspecR_pre; [apply (free_ops (up :: X) (Some sp))|]. intros s mo H. cbn [optl app]. eapply Hperm; [apply perm_swap | exact H]. }
    intro. destruct (zlist_eqb (norm8 (uncomprD za (zlength d8) x)) d8).
    + apply (free_ops X (Some up)).
    + eapply mspecR_pre; [apply fw_ops; vm_compute; discriminate|]. intros s mo H. eapply Hleak. exact H.
  -
    eapply mspecR_pre; [apply fw_ops; vm_compute; discriminate|]. intros s mo H.
    apply (own_leak_list (optl w ++ [up; sp])). rewrite <- app_assoc. exact H.
  -
    apply mspecR_pure. intros Hrc. eapply mspecR_pre; [apply err_ops; [vm_compute; discriminate | exact Hrc]|]. intros s mo H.
    apply (own_leak_list (optl w ++ [up; sp])). rewrite <- app_assoc. exact H.
Qed.

Lemma fuzz_oneD_mspec : forall d X,
  mspecR (own X) (fuzz_oneD ops za d) (fun rc s mo => own X s mo /\ rc = 0).
Proof.
  intros d X. unfold fuzz_oneD.
  destruct ((zlength d <? 1) || (ZD_MAX <? zlength d)) eqn:ER; [apply mspecR_ret_ops; auto|].
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  assert (DOK : d8_okD (norm8 d)).
  { unfold d8_okD. rewrite norm8_length. split; [lia|]. apply norm8_bytes. }
  eapply mspecR_bind_ops; [apply (test_dict_deflateD_mspec X _ DOK)|]. intros t. apply mspecR_pure. intros Ht.
  eapply mspecR_bind_ops; [apply (test_dict_inflateD_mspec (tdd_cp t :: X) _ t DOK Ht)|]. intro.
  eapply mspecR_bind_ops; [apply (free_ops X (Some (tdd_cp t)))|]. intro.
  apply mspecR_ret_ops. auto.
Qed.

Lemma run_callsD_mspec : forall d X n rc, rc = 0 ->
  mspecR (own X) (run_callsD ops za d n rc) (fun rc' s mo => own X s mo /\ rc' = 0).
Proof.
  intros d X n. induction n as [|n IH]; intros rc Hrc; cbn [run_callsD].
  - apply mspecR_ret_ops. intros s mo H. auto.
  - apply (mspecR_bind_ops _ _ _ (fun rc' s mo => own X s mo /\ rc' = 0)); [apply fuzz_oneD_mspec|].
    intros rc'. apply mspecR_pure. intros ->.
    apply (mspecR_bind_ops _ _ _ (fun _ => own X)).
    + red_ops. change (pieces_emit_of (Zdecimal 0 ++ [10])) with pieces_emit_0. apply Hout.
    + intro. apply IH. reflexivity.
Qed.

End TargetSafe.

Theorem target_run_mspecR {St ptr : Type}
  (raw_malloc : Z -> Monad.M St (option ptr)) (raw_free : ptr -> Monad.M St unit)
  (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) (own : list ptr -> assn St) :
  (forall X n, 0 <= n -> mspecR (own X) (raw_malloc n)
     (fun r s mo => match r with Some p => own (p :: X) s mo | None => NMAX <= n /\ own X s mo end)) ->
  (forall X p, mspecR (own (p :: X)) (raw_free p) (fun _ => own X)) ->
  (forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo) ->
  (forall p X s mo, own (p :: X) s mo -> own X s mo) ->
  (forall X bs, zlength bs <= INTERNAL_BUFSIZ -> mspecR (own X) (stderr_fprintf (St:=St) [bs]) (fun _ => own X)) ->
  (forall X bs, zlength bs <= INTERNAL_BUFSIZ -> mspecR (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X)) ->
  (forall X, mspecR (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X)) ->
  forall X cfg payload,
  mspecR (own X) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ => own X).
Proof.
  intros Hdm Hdf Hperm Hleak Herr Hfw Hout X cfg payload. unfold Target.target_run, ZTargetD.target_runD.
  set (ops := Target.ops raw_malloc raw_free get_so set_so).
  pose proof (@run_callsD_mspec St ptr the_zapiD the_zapiD_ok raw_malloc raw_free get_so set_so own Hdm Hdf Hperm Hleak Herr Hfw Hout) as RC.
  assert (zlen0 : 0 <= zlength payload) by (unfold zlength; lia).
  eapply mspecR_bind with (Q1 := fun a s mo => match a with
                                                | None => own X s mo
                                                | Some None => own X s mo
                                                | Some (Some p) => own (p :: X) s mo
                                                end).
  - destruct (zlength payload =? 0).
    + cbn. apply mspecR_ret. auto.
    + cbn. eapply mspecR_bind; [apply (Hdm X _ zlen0)|].
      intros [p|]; apply mspecR_ret; intros s mo H; [exact H| exact (proj2 H)].
  - intros [[p|]|]; [| |cbn; apply mspecR_ret; auto].
    + cbn -[run_callsD]. eapply mspecR_bind; [apply (RC payload (p :: X)); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [eapply mspecR_pre; [apply Hdf|]; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
    + cbn -[run_callsD]. eapply mspecR_bind; [apply (RC payload X); reflexivity|].
      intros rc. apply (mspecR_bind _ _ _ (fun _ => own X)); [apply mspecR_ret; intros s mo H; exact (proj1 H)|].
      intros u. apply mspecR_ret. auto.
Qed.
