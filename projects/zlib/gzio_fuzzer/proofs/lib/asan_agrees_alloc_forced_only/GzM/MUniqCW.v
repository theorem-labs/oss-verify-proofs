(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHandle MOkP MOkPP MUniqA MUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWarm.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section CloseW.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_close gi_end gd_end gstrerror] in *.

(** A free of a live block, then a continuation from the heap less it. *)
Lemma free_step : forall (S : list Malloc.cptr) s0 (p : gptr) {B} (k : Monad.M GSt B),
  warm S (Prog.ps_m (gs_p s0)) -> In (fst (fst p)) S ->
  (forall s1, warm (remove cptr_eq_dec (fst (fst p)) S) (Prog.ps_m (gs_p s1)) -> prog ns (fun s _ => s = s1) k) ->
  prog ns (fun s _ => s = s0) (mbind (g_free (Some p)) (fun _ => k)).
Proof.
  intros S s0 p B k W Hin Hk. apply (ospecP_prog ns _ _ (fun _ _ _ => True)).
  eapply ospecP_bind; [exact (ok_free_w ns S s0 p W Hin)|]. intros u.
  apply ospecP_pointwise. intros s1 mo1 (W1 & _ & _).
  apply ospecP_of; [apply ospec_true| intros s mo [-> _]; exact (Hk s1 W1 s1 mo eq_refl)].
Qed.

(** The same as a characterization step. *)
Lemma free_bindP : forall (S : list Malloc.cptr) s0 (p : gptr) {B} (k : Monad.M GSt B) (Q : B -> GSt -> Model -> Prop),
  warm S (Prog.ps_m (gs_p s0)) -> In (fst (fst p)) S ->
  (forall s1, warm (remove cptr_eq_dec (fst (fst p)) S) (Prog.ps_m (gs_p s1)) -> ospecP ns (fun s _ => s = s1) k Q) ->
  ospecP ns (fun s _ => s = s0) (mbind (g_free (Some p)) (fun _ => k)) Q.
Proof.
  intros S s0 p B k Q W Hin Hk. eapply ospecP_bind; [exact (ok_free_w ns S s0 p W Hin)|]. intros u.
  apply ospecP_pointwise. intros s1 mo1 (W1 & _ & _). eapply ospecP_pre; [exact (Hk s1 W1)| intros s mo [-> _]; reflexivity].
Qed.

(** ... of an optional block: NULL frees nothing. *)
Lemma free_opt_step : forall (S : list Malloc.cptr) s0 (o : option gptr) {B} (k : Monad.M GSt B),
  warm S (Prog.ps_m (gs_p s0)) -> (forall p, o = Some p -> In (fst (fst p)) S) ->
  (forall s1, warm (match o with Some p => remove cptr_eq_dec (fst (fst p)) S | None => S end) (Prog.ps_m (gs_p s1)) ->
     prog ns (fun s _ => s = s1) k) ->
  prog ns (fun s _ => s = s0) (mbind (g_free o) (fun _ => k)).
Proof.
  intros S s0 [p|] B k W Hin Hk; [exact (free_step S s0 p k W (Hin p eq_refl) Hk)|].
  intros s mo ->. unfold g_free, mbind, mret, ebind. cbn [bind]. exact (Hk s0 W s0 mo eq_refl).
Qed.

(** gz_error with no new message: the old one freed when live, nothing allocated; the slots other than the old
    message's stay live. *)
Lemma ok_error_none_wS : forall (S : list Malloc.cptr) s0 (g : G) e,
  warm S (Prog.ps_m (gs_p s0)) -> (forall p bs, g_msg g = Some (p, bs) -> In (fst (fst p)) S) ->
  ospecP ns (fun s _ => s = s0) (gz_error gops g e None)
    (fun g1 s _ => exists S1, warm S1 (Prog.ps_m (gs_p s)) /\ g_path g1 = g_path g /\ g_self g1 = g_self g
                              /\ g_fd g1 = g_fd g
                              /\ forall x, In x S -> (forall p bs, g_msg g = Some (p, bs) -> x <> fst (fst p)) -> In x S1).
Proof.
  intros S s0 g e W Hm. unfold gz_error. gzr.
  eapply ospecP_bind with
    (Q1 := fun g1 s _ => exists S1, warm S1 (Prog.ps_m (gs_p s)) /\ g_path g1 = g_path g /\ g_self g1 = g_self g
                                    /\ g_fd g1 = g_fd g
                                    /\ forall x, In x S -> (forall p bs, g_msg g = Some (p, bs) -> x <> fst (fst p)) ->
                                                 In x S1).
  - destruct (g_msg g) as [[p bs]|] eqn:Em.
    + destruct (g_err g =? Z_MEM_ERROR); cbn [negb].
      * apply ospecP_ret. intros s mo ->. exists S. split; [exact W|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. intros x Hx _. exact Hx.
      * eapply ospecP_bind; [exact (ok_free_w ns S s0 p W (Hm p bs eq_refl))|]. intros u.
        apply ospecP_pointwise. intros s1 mo1 (W1 & _ & _). apply ospecP_ret. intros s mo [-> ->].
        exists (remove cptr_eq_dec (fst (fst p)) S). split; [exact W1|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. intros x Hx Hne. apply in_in_remove; [exact (Hne p bs eq_refl)| exact Hx].
    + apply ospecP_ret. intros s mo ->. exists S. split; [exact W|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. intros x Hx _. exact Hx.
  - intros g1. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & P1 & F1 & D1 & I1). cbv zeta.
    apply ospecP_ret. intros s mo [-> ->]. exists S1. split; [exact W1|].
    destruct ((e =? Z_OK) || (e =? Z_BUF_ERROR)); cbn;
      (split; [exact P1|]); (split; [exact F1|]); (split; [exact D1| exact I1]).
Qed.

(** Two parts of a list with no repetition share no element. *)
Lemma nodup_app_disj : forall (l1 l2 : list Malloc.cptr) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x N H; [destruct H|].
  cbn [app] in N. apply NoDup_cons_iff in N as [Na N]. destruct H as [<-|H].
  - intros H2. apply Na. apply in_or_app. right. exact H2.
  - exact (IH l2 x N H).
Qed.

(** inflateEnd from the warm heap: it frees the stream's blocks and keeps every other live one.  zlib 1.4: the stream's blocks are distinct, as [u_dend_w]'s (1.4's inflate state, IRealS, holds two: the state
    and its window, freed one after the other). *)
Definition u_iend_w : Prop :=
  forall (i : IS) (S : list Malloc.cptr) s0, warm S (Prog.ps_m (gs_p s0)) ->
    (forall x, In x (map fst (iblk iblocks i)) -> In x S) -> List.NoDup (map fst (iblk iblocks i)) ->
    ospecP ns (fun s _ => s = s0) (i_end i)
      (fun _ s _ => exists S1, warm S1 (Prog.ps_m (gs_p s))
                               /\ forall x, In x S -> ~ In x (map fst (iblk iblocks i)) -> In x S1).
Hypothesis U_IEND_W : u_iend_w.

(** close leaves [gs_p] alone and reaches only its guarded node. *)
Lemma close_pP : forall fd, pspecP ns (c_close gops fd) (fun _ => True).
Proof.
  intros fd. unfold c_close. cbn [gbind gret gzops gsys_close].
  eapply pspecP_bind; [| intros r _; apply pspecP_ret; exact I].
  unfold g_sys_close. cbv zeta. destruct ((fd =? -1) || fd_rangeb fd) eqn:Eg; [| apply pspecP_unr].
  eapply pspecP_bind;
    [apply (pspecP_sys ns _ _ (fun _ => True));
       [destruct (fd =? -1); [reflexivity| cbn [orb] in Eg; gnode_tac]| intros; exact I]|].
  intros v _. destruct (v =? 0); [| apply pspecP_ret; exact I].
  eapply pspecP_bind; [apply (pspecP_upd ns _ (fun _ => True)); [intros s'; reflexivity| exact I]|]. intros u _.
  apply pspecP_ret. exact I.
Qed.

(** The tail both sides share: gz_error with no message, the path freed, close, the state freed. *)
Lemma prog_close_tail : forall (S : list Malloc.cptr) s0 (g : G) {B} (k : G -> Z + Z -> Monad.M GSt B),
  warm S (Prog.ps_m (gs_p s0)) ->
  In (fst (fst (fst (g_path g)))) S -> In (fst (fst (g_self g))) S ->
  fst (fst (fst (g_path g))) <> fst (fst (g_self g)) ->
  (forall p bs, g_msg g = Some (p, bs) ->
     In (fst (fst p)) S /\ fst (fst (fst (g_path g))) <> fst (fst p) /\ fst (fst (g_self g)) <> fst (fst p)) ->
  (forall g1 rc, prog ns (fun _ _ => True) (k g1 rc)) ->
  prog ns (fun s _ => s = s0)
    (mbind (gz_error gops g Z_OK None) (fun g1 =>
       mbind (g_free (Some (fst (g_path g1)))) (fun _ =>
       mbind (c_close gops (g_fd g1)) (fun rc =>
       mbind (g_free (Some (g_self g1))) (fun _ => k g1 rc))))).
Proof.
  intros S s0 g B k W Hp Hs Dps Hm Hk. apply (ospecP_prog ns _ _ (fun _ _ _ => True)).
  eapply ospecP_bind;
    [exact (ok_error_none_wS S s0 g Z_OK W (fun p bs E => proj1 (Hm p bs E)))|].
  intros g1. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & P1 & F1 & D1 & I1).
  assert (Hp1 : In (fst (fst (fst (g_path g1)))) S1).
  { rewrite P1. apply I1; [exact Hp|]. intros p bs E. exact (proj1 (proj2 (Hm p bs E))). }
  assert (Hs1 : In (fst (fst (g_self g1))) S1).
  { rewrite F1. apply I1; [exact Hs|]. intros p bs E. exact (proj2 (proj2 (Hm p bs E))). }
  apply ospecP_of; [apply ospec_true|]. intros s mo [-> _].
  refine (free_step S1 s1 (fst (g_path g1)) _ W1 Hp1 _ s1 mo eq_refl). intros s2 W2.
  apply (ospecP_prog ns _ _ (fun _ _ _ => True)).
  eapply ospecP_bind; [eapply ospecP_pre; [exact (close_pP (g_fd g1) (gs_p s2))| intros s' mo' ->; reflexivity]|].
  intros rc. apply ospecP_pointwise. intros s3 mo3 [_ E3].
  apply ospecP_of; [apply ospec_true|]. intros s' mo' [-> _].
  assert (W3 : warm (remove cptr_eq_dec (fst (fst (fst (g_path g1)))) S1) (Prog.ps_m (gs_p s3))) by (rewrite E3; exact W2).
  refine (free_step _ s3 (g_self g1) _ W3 _ _ s3 mo' eq_refl).
  - apply in_in_remove; [rewrite P1, F1; intros E; apply Dps; symmetry; exact E| exact Hs1].
  - intros s4 _ s5 mo5 _. exact (Hk g1 rc s5 mo5 I).
Qed.

(** The slots of a warm handle, and which are distinct ([MUniqW.wslots_eq] with no repetition). *)
Lemma ws_split : forall g : G, List.NoDup (wslots dblocks iblocks (Some g)) ->
  let sf := fst (fst (g_self g)) in let sp := fst (fst (fst (g_path g))) in
  let Bf := map fst (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g))) in
  let Mg := map fst (oblk (option_map fst (g_msg g))) in
  let Zs := map fst (zblk dblocks iblocks (s_z (g_strm g))) in
  ~ In sf (Bf ++ sp :: Mg ++ Zs) /\ (forall x, In x Bf -> ~ In x (sp :: Mg ++ Zs)) /\ ~ In sp (Mg ++ Zs)
  /\ (forall x, In x Mg -> ~ In x Zs) /\ List.NoDup Bf.
Proof.
  intros g N sf sp Bf Mg Zs. rewrite (wslots_eq dblocks iblocks g) in N. fold sf sp Bf Mg Zs in N.
  apply NoDup_cons_iff in N as [N0 N1]. split; [exact N0|].
  split; [intros x Hx; exact (nodup_app_disj _ _ x N1 Hx)|].
  pose proof (NoDup_app_remove_l _ _ N1) as N2. apply NoDup_cons_iff in N2 as [N3 N4].
  split; [exact N3|]. split; [intros x Hx; exact (nodup_app_disj _ _ x N4 Hx)|].
  exact (NoDup_app_remove_r _ _ N1).
Qed.

(** A free of an optional live block, as a characterization: the heap less it. *)
Definition rm_opt (o : option gptr) (S : list Malloc.cptr) : list Malloc.cptr :=
  match o with Some p => remove cptr_eq_dec (fst (fst p)) S | None => S end.

Lemma ok_free_opt_w : forall (S : list Malloc.cptr) s0 (o : option gptr),
  warm S (Prog.ps_m (gs_p s0)) -> (forall p, o = Some p -> In (fst (fst p)) S) ->
  ospecP ns (fun s _ => s = s0) (g_free o) (fun _ s _ => warm (rm_opt o S) (Prog.ps_m (gs_p s))).
Proof.
  intros S s0 [p|] W Hin.
  - eapply ospecP_post; [exact (ok_free_w ns S s0 p W (Hin p eq_refl))| intros u s mo (W1 & _ & _); exact W1].
  - apply ospecP_ret. intros s mo ->. exact W.
Qed.

Lemma in_rm_opt : forall o (S : list Malloc.cptr) x, In x S -> (forall p, o = Some p -> x <> fst (fst p)) ->
  In x (rm_opt o S).
Proof. intros [p|] S x H Hn; [apply in_in_remove; [exact (Hn p eq_refl)| exact H]| exact H]. Qed.

(** gzclose_r from the warm heap at a read handle. *)
Lemma prog_gzclose_r_w : forall (g : G) s0, g_mode g = GZ_READ -> wh dblocks iblocks (Some g) s0 ->
  prog ns (fun s _ => s = s0) (gzclose_r gops (Some g)).
Proof.
  intros g s0 Hm [W N].
  destruct (ws_split g N) as (Nsf & NB & Nsp & NM & NBd).
  set (sf := fst (fst (g_self g))) in *. set (sp := fst (fst (fst (g_path g)))) in *.
  set (Bf := map fst (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g)))) in *.
  set (Mg := map fst (oblk (option_map fst (g_msg g)))) in *.
  set (Zs := map fst (zblk dblocks iblocks (s_z (g_strm g)))) in *.
  assert (EL : wslots dblocks iblocks (Some g) = sf :: Bf ++ sp :: Mg ++ Zs) by exact (wslots_eq dblocks iblocks g).
  assert (Hmg : forall p bs, g_msg g = Some (p, bs) -> In (fst (fst p)) Mg)
    by (intros p bs E; unfold Mg; rewrite E; left; reflexivity).
  unfold gzclose_r. gzr. rewrite Hm, Z.eqb_refl. cbn [negb].
  apply (ospecP_prog ns _ _ (fun _ _ _ => True)).
  eapply ospecP_bind with
    (Q1 := fun _ s _ => exists S1, warm S1 (Prog.ps_m (gs_p s)) /\ forall x, In x (sp :: sf :: Mg) -> In x S1).
  - destruct (g_size g =? 0) eqn:Esz; cbn [negb].
    + apply ospecP_ret. intros s mo ->. exists (wslots dblocks iblocks (Some g)). split; [exact W|].
      intros x Hx. rewrite EL. destruct Hx as [<-|[<-|Hx]]; [right; apply in_or_app; right; left; reflexivity| left; reflexivity|].
      right. apply in_or_app. right. right. apply in_or_app. left. exact Hx.
    + destruct (s_z (g_strm g)) as [| |i] eqn:Ez; [apply ospecP_unr| apply ospecP_unr|].
      eapply ospecP_bind with
        (Q1 := fun _ s _ => exists S1, warm S1 (Prog.ps_m (gs_p s))
                                       /\ forall x, In x (wslots dblocks iblocks (Some g)) -> ~ In x Zs -> In x S1).
      { eapply ospecP_bind;
          [refine (U_IEND_W i (wslots dblocks iblocks (Some g)) s0 W _ _)|].
        - intros x Hx. rewrite EL. right. apply in_or_app. right. right. apply in_or_app. right.
          unfold Zs. exact Hx.
        - (* the stream's blocks are distinct, a part of the handle's *)
          rewrite EL in N. apply NoDup_cons_iff in N as [_ N]. apply NoDup_app_remove_l in N.
          apply NoDup_cons_iff in N as [_ N]. apply NoDup_app_remove_l in N. unfold Zs in N. exact N.
        - intros r. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & I1). apply ospecP_ret. intros s mo [-> ->].
          exists S1. split; [exact W1|]. intros x Hx Hz. apply I1; [exact Hx|]. unfold Zs in Hz. exact Hz. }
      intros u. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & I1).
      assert (KB : forall x, In x (sp :: sf :: Mg ++ Bf) -> In x S1).
      { intros x Hx. apply I1.
        - rewrite EL. destruct Hx as [<-|[<-|Hx]]; [right; apply in_or_app; right; left; reflexivity| left; reflexivity|].
          apply in_app_or in Hx as [Hx|Hx]; right; apply in_or_app; [right; right; apply in_or_app; left; exact Hx| left; exact Hx].
        - destruct Hx as [<-|[<-|Hx]].
          + intros Hz. apply Nsp. apply in_or_app. right. exact Hz.
          + intros Hz. apply Nsf. apply in_or_app. right. right. apply in_or_app. right. exact Hz.
          + apply in_app_or in Hx as [Hx|Hx]; [exact (NM x Hx)|].
            intros Hz. apply (NB x Hx). right. apply in_or_app. right. exact Hz. }
      unfold Bf in NB, NBd, KB. cbv beta iota in NB, NBd, KB. rewrite map_app in NB, NBd, KB.
      eapply ospecP_bind; [eapply ospecP_pre; [refine (ok_free_opt_w S1 s1 (b_ptr (g_out g)) W1 _)| intros s' mo' [-> _]; reflexivity]|].
      { intros p E. apply KB. right. right. apply in_or_app. right. apply in_or_app. right. rewrite E. left. reflexivity. }
      intros u'. apply ospecP_pointwise. intros s2 mo2 W2.
      eapply ospecP_post; [eapply ospecP_pre; [refine (ok_free_opt_w _ s2 (b_ptr (g_in g)) W2 _)| intros s' mo' [-> _]; reflexivity]|].
      { intros p E. apply in_rm_opt.
        - apply KB. right. right. apply in_or_app. right. apply in_or_app. left. rewrite E. left. reflexivity.
        - intros q Eq Heq. destruct (b_ptr (g_in g)) as [pi|]; [| discriminate E]. injection E as <-.
          rewrite Eq in NBd. cbn in NBd. apply NoDup_cons_iff in NBd as [NBd _]. apply NBd. left. symmetry. exact Heq. }
      intros u'' s mo W3. exists (rm_opt (b_ptr (g_in g)) (rm_opt (b_ptr (g_out g)) S1)). split; [exact W3|].
      intros x Hx. apply in_rm_opt; [apply in_rm_opt; [apply KB; destruct Hx as [<-|[<-|Hx]];
                                      [left; reflexivity| right; left; reflexivity| right; right; apply in_or_app; left; exact Hx]|]|].
      * intros q Eq Heq. subst x. apply (NB (fst (fst q))); [apply in_or_app; right; rewrite Eq; left; reflexivity|].
        destruct Hx as [Hx|[Hx|Hx]]; [left; exact Hx| exfalso; apply Nsf; rewrite Hx; apply in_or_app; left; unfold Bf; rewrite map_app; apply in_or_app; right; rewrite Eq; left; reflexivity| right; apply in_or_app; left; exact Hx].
      * intros q Eq Heq. subst x. apply (NB (fst (fst q))); [apply in_or_app; left; rewrite Eq; left; reflexivity|].
        destruct Hx as [Hx|[Hx|Hx]]; [left; exact Hx| exfalso; apply Nsf; rewrite Hx; apply in_or_app; left; unfold Bf; rewrite map_app; apply in_or_app; left; rewrite Eq; left; reflexivity| right; apply in_or_app; left; exact Hx].
  - intros u. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & K1).
    apply ospecP_of; [apply ospec_true|]. intros s mo [-> _].
    refine (prog_close_tail S1 s1 g _ W1 (K1 sp (or_introl eq_refl)) (K1 sf (or_intror (or_introl eq_refl))) _ _ _ s1 mo eq_refl).
    + intros E. apply Nsf. apply in_or_app. right. left. exact E.
    + intros p bs E. split; [apply K1; right; right; exact (Hmg p bs E)|]. split.
      * intros Hq. apply Nsp. apply in_or_app. left. unfold sp. rewrite Hq. exact (Hmg p bs E).
      * intros Hq. apply Nsf. unfold sf. rewrite Hq. apply in_or_app. right. right. apply in_or_app. left. exact (Hmg p bs E).
    + intros g1 rc s' mo' _. exact I.
Qed.

(** deflateEnd from the warm heap: it frees the stream's blocks and keeps every other live one. *)
Definition u_dend_w : Prop :=
  forall (d : DS) (S : list Malloc.cptr) s0, warm S (Prog.ps_m (gs_p s0)) ->
    (forall x, In x (map fst (dblk dblocks d)) -> In x S) -> List.NoDup (map fst (dblk dblocks d)) ->
    ospecP ns (fun s _ => s = s0) (d_end d)
      (fun _ s _ => exists S1, warm S1 (Prog.ps_m (gs_p s))
                               /\ forall x, In x S -> ~ In x (map fst (dblk dblocks d)) -> In x S1).

(** gzclose_w after its flush: deflateEnd and the buffers (from a warm heap at the handle), then the tail. *)
Lemma prog_wbuf_tail : u_dend_w -> forall (g : G) s0 {B} (k : G -> Z + Z -> Monad.M GSt B),
  wh dblocks iblocks (Some g) s0 -> (forall g1 rc, prog ns (fun _ _ => True) (k g1 rc)) ->
  prog ns (fun s _ => s = s0)
    (mbind (if negb (g_size g =? 0) then
              mbind (if g_direct g =? 0 then
                       mbind (match s_z (g_strm g) with
                              | ZDef d => mbind (d_end d) (fun _ => mret tt)
                              | _ => munr
                              end) (fun _ => g_free (b_ptr (g_out g)))
                     else mret tt) (fun _ => g_free (b_ptr (g_in g)))
            else mret tt)
       (fun _ => mbind (gz_error gops g Z_OK None) (fun g1 =>
                 mbind (g_free (Some (fst (g_path g1)))) (fun _ =>
                 mbind (c_close gops (g_fd g1)) (fun rc =>
                 mbind (g_free (Some (g_self g1))) (fun _ => k g1 rc)))))).
Proof.
  intros UD g s0 B k [W N] Hk.
  destruct (ws_split g N) as (Nsf & NB & Nsp & NM & NBd).
  assert (NZ : List.NoDup (map fst (zblk dblocks iblocks (s_z (g_strm g))))).
  { rewrite (wslots_eq dblocks iblocks g) in N. apply NoDup_cons_iff in N as [_ N]. apply NoDup_app_remove_l in N.
    apply NoDup_cons_iff in N as [_ N]. exact (NoDup_app_remove_l _ _ N). }
  set (sf := fst (fst (g_self g))) in *. set (sp := fst (fst (fst (g_path g)))) in *.
  set (Bf := map fst (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g)))) in *.
  set (Mg := map fst (oblk (option_map fst (g_msg g)))) in *.
  set (Zs := map fst (zblk dblocks iblocks (s_z (g_strm g)))) in *.
  assert (EL : wslots dblocks iblocks (Some g) = sf :: Bf ++ sp :: Mg ++ Zs) by exact (wslots_eq dblocks iblocks g).
  assert (Hmg : forall p bs, g_msg g = Some (p, bs) -> In (fst (fst p)) Mg)
    by (intros p bs E; unfold Mg; rewrite E; left; reflexivity).
  apply (ospecP_prog ns _ _ (fun _ _ _ => True)).
  eapply ospecP_bind with
    (Q1 := fun _ s _ => exists S1, warm S1 (Prog.ps_m (gs_p s)) /\ forall x, In x (sp :: sf :: Mg) -> In x S1).
  - destruct (g_size g =? 0) eqn:Esz; cbn [negb].
    + apply ospecP_ret. intros s mo ->. exists (wslots dblocks iblocks (Some g)). split; [exact W|].
      intros x Hx. rewrite EL. destruct Hx as [<-|[<-|Hx]]; [right; apply in_or_app; right; left; reflexivity| left; reflexivity|].
      right. apply in_or_app. right. right. apply in_or_app. left. exact Hx.
    + (* the slots to keep, other than the stream's *)
      assert (KS : forall x, In x (sp :: sf :: Mg ++ Bf) -> In x (wslots dblocks iblocks (Some g)) /\ ~ In x Zs).
      { intros x Hx. split.
        - rewrite EL. destruct Hx as [<-|[<-|Hx]]; [right; apply in_or_app; right; left; reflexivity| left; reflexivity|].
          apply in_app_or in Hx as [Hx|Hx]; right; apply in_or_app; [right; right; apply in_or_app; left; exact Hx| left; exact Hx].
        - destruct Hx as [<-|[<-|Hx]].
          + intros Hz. apply Nsp. apply in_or_app. right. exact Hz.
          + intros Hz. apply Nsf. apply in_or_app. right. right. apply in_or_app. right. exact Hz.
          + apply in_app_or in Hx as [Hx|Hx]; [exact (NM x Hx)|].
            intros Hz. apply (NB x Hx). right. apply in_or_app. right. exact Hz. }
      unfold Bf in NB, NBd, KS, Nsf. cbv beta iota in NB, NBd, KS, Nsf. rewrite map_app in NB, NBd, KS, Nsf.
      assert (Hin_out : forall p, b_ptr (g_out g) = Some p -> forall q, b_ptr (g_in g) = Some q -> fst (fst q) <> fst (fst p)).
      { intros p Ep q Eq Heq. rewrite Ep, Eq in NBd. cbn in NBd. apply NoDup_cons_iff in NBd as [NBd _]. apply NBd.
        left. symmetry. exact Heq. }
      (* the stream part and the out buffer: a heap holding every kept slot *)
      eapply ospecP_bind with
        (Q1 := fun _ s _ => exists S1, warm S1 (Prog.ps_m (gs_p s))
                                       /\ (forall x, In x (sp :: sf :: Mg) -> In x S1)
                                       /\ (forall q, b_ptr (g_in g) = Some q -> In (fst (fst q)) S1)).
      * destruct (g_direct g =? 0).
        -- destruct (s_z (g_strm g)) as [| d |] eqn:Ez; [apply ospecP_unr| | apply ospecP_unr].
           eapply ospecP_bind with
             (Q1 := fun _ s _ => exists S1, warm S1 (Prog.ps_m (gs_p s))
                                            /\ forall x, In x (sp :: sf :: Mg ++ map fst (oblk (b_ptr (g_in g)))
                                                                          ++ map fst (oblk (b_ptr (g_out g)))) -> In x S1).
           { eapply ospecP_bind; [refine (UD d (wslots dblocks iblocks (Some g)) s0 W _ _)|].
             - intros x Hx. rewrite EL. right. apply in_or_app. right. right. apply in_or_app. right.
               unfold Zs. exact Hx.
             - unfold Zs in NZ. exact NZ.
             - intros r. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & I1). apply ospecP_ret. intros s mo [-> ->].
               exists S1. split; [exact W1|]. intros x Hx. destruct (KS x Hx) as [H1 H2]. apply I1; [exact H1|].
               unfold Zs in H2. exact H2. }
           intros u. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & K1).
           eapply ospecP_post;
             [eapply ospecP_pre; [refine (ok_free_opt_w S1 s1 (b_ptr (g_out g)) W1 _)| intros s' mo' [-> _]; reflexivity]|].
           { intros p E. apply K1. right. right. apply in_or_app. right. apply in_or_app. right. rewrite E. left. reflexivity. }
           intros u' s mo W2. exists (rm_opt (b_ptr (g_out g)) S1). split; [exact W2|]. split.
           ++ intros x Hx. apply in_rm_opt; [apply K1; destruct Hx as [<-|[<-|Hx]];
                                               [left; reflexivity| right; left; reflexivity| right; right; apply in_or_app; left; exact Hx]|].
              intros q Eq Heq. subst x. apply (NB (fst (fst q))); [apply in_or_app; right; rewrite Eq; left; reflexivity|].
              destruct Hx as [Hx|[Hx|Hx]]; [left; exact Hx| exfalso; apply Nsf; rewrite Hx; apply in_or_app; left; apply in_or_app; right; rewrite Eq; left; reflexivity| right; apply in_or_app; left; exact Hx].
           ++ intros q Eq. apply in_rm_opt.
              ** apply K1. right. right. apply in_or_app. right. apply in_or_app. left. rewrite Eq. left. reflexivity.
              ** intros p Ep. exact (Hin_out p Ep q Eq).
        -- apply ospecP_ret. intros s mo ->. exists (wslots dblocks iblocks (Some g)). split; [exact W|]. split.
           ++ intros x Hx. apply (KS x). destruct Hx as [<-|[<-|Hx]]; [left; reflexivity| right; left; reflexivity|].
              right. right. apply in_or_app. left. exact Hx.
           ++ intros q Eq. apply (KS (fst (fst q))). right. right. apply in_or_app. right. apply in_or_app. left.
              rewrite Eq. left. reflexivity.
      * intros u. apply ospecP_pointwise. intros s2 mo2 (S2 & W2 & K2 & Q2).
        eapply ospecP_post;
          [eapply ospecP_pre; [refine (ok_free_opt_w S2 s2 (b_ptr (g_in g)) W2 Q2)| intros s' mo' [-> _]; reflexivity]|].
        intros u' s mo W3. exists (rm_opt (b_ptr (g_in g)) S2). split; [exact W3|].
        intros x Hx. apply in_rm_opt; [exact (K2 x Hx)|].
        intros q Eq Heq. subst x. apply (NB (fst (fst q))); [apply in_or_app; left; rewrite Eq; left; reflexivity|].
        destruct Hx as [Hx|[Hx|Hx]]; [left; exact Hx| exfalso; apply Nsf; rewrite Hx; apply in_or_app; left; apply in_or_app; left; rewrite Eq; left; reflexivity| right; apply in_or_app; left; exact Hx].
  - intros u. apply ospecP_pointwise. intros s1 mo1 (S1 & W1 & K1).
    apply ospecP_of; [apply ospec_true|]. intros s mo [-> _].
    refine (prog_close_tail S1 s1 g _ W1 (K1 sp (or_introl eq_refl)) (K1 sf (or_intror (or_introl eq_refl))) _ _ Hk s1 mo eq_refl).
    + intros E. apply Nsf. apply in_or_app. right. left. exact E.
    + intros p bs E. split; [apply K1; right; right; exact (Hmg p bs E)|]. split.
      * intros Hq. apply Nsp. apply in_or_app. left. unfold sp. rewrite Hq. exact (Hmg p bs E).
      * intros Hq. apply Nsf. unfold sf. rewrite Hq. apply in_or_app. right. right. apply in_or_app. left. exact (Hmg p bs E).
Qed.

End CloseW.
