(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqSegW2 — gzopen from the warm heap at lps's may-fail relation

    GzM/MUniqOW's [ok_gzopen_aw] at any node relation within [nstep] ([NS_SUB]), in place of forced-only.  The one
    trap inside gzopen is gz_open's open: at may-fail it can be refused even where the ghost says it succeeds, and
    then gz_open frees its two blocks and returns NULL.  So the post becomes "NULL, or [gzopen_abs]'s result"
    ([ok_gzopen_aw_mf]).
    - [ok_malloc_kw_mf]: MUniqOW's [ok_malloc_kw] at [NS_SUB] (it only needs the relation within [nstep]);
    - [ok_c_open_mf]: MUniqO's [ok_c_open] without its forced-only half ([ok_c_open_neg]): the open answers the fd
      the ghost predicts, or fails with the ghost unchanged (GzM/MOpen's [mo_c_open], over [nstep]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Lib.ITree Lib.Nodes Lib.Ceiling Lib.Decode Lib.RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Spec.Monad Spec.MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzContracts Gz.GzLib Gz.GzRead Gz.GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioDecode GzH.GzioNodes GzH.GzioNodesFO GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzInst.GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MOwn GzM.MHandle GzM.MDriver GzM.MFile GzM.MApi GzM.MApiS GzM.MLib GzM.MOpen GzM.MHarness GzM.MOkP GzM.MOkPP GzM.MUniqA GzM.MUniqR GzM.MUniqO GzM.MUniqOW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzMW.MWarm.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** Closed boolean tests: computed (MUniqOW's). *)
Local Ltac zc :=
  repeat match goal with
  | |- context [?a =? ?b] =>
      let v := eval vm_compute in (a =? b) in
      lazymatch v with
      | true => change (a =? b) with true
      | false => change (a =? b) with false
      end
  | |- context [?a >? ?b] =>
      let v := eval vm_compute in (a >? b) in
      lazymatch v with
      | true => change (a >? b) with true
      | false => change (a >? b) with false
      end
  end.
Local Ltac zr := zc; cbn [andb negb orb]; cbv beta iota zeta.

Section OpenWMF.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic, as GzM/MLib *)
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).

Hypothesis NS_SUB : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Hypothesis U_MALLOC_W : u_malloc_w ns.

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_read gsys_lseek gsys_open gsys_fcntl gi_init2
                        gi_end gstrerror] in *.

Lemma ok_malloc_kw_mf : forall Y n F FS (S : list Malloc.cptr) s0, 1 <= n <= WARM_N -> Z.of_nat (length S) < WARM_L ->
  warm S (Prog.ps_m (gs_p s0)) ->
  ospec ns (fun s mo => s = s0 /\ own_k Y F FS s mo) (g_malloc n)
    (fun r s mo => exists p, r = Some p /\ own_k (fst p :: Y) F FS s mo /\ ~ In (fst (fst p)) S
                             /\ warm (fst (fst p) :: S) (Prog.ps_m (gs_p s))).
Proof.
  intros Y n F FS S s0 Hn HL W. eapply ospec_post.
  - apply ospec_conj.
    + eapply ospec_pre; [apply (ospec_of_mspec ns); [exact NS_SUB| apply g_malloc_spec_k; unfold WARM_N in Hn; lia]|].
      intros s mo [_ H]. exact H.
    + eapply ospec_pre; [exact (ospecP_ospec ns _ _ _ (U_MALLOC_W S s0 n W HL Hn))| intros s mo [E _]; exact E].
  - intros r s mo [H1 (p & -> & Ni & Wp)]. exists p. split; [reflexivity|]. split; [exact H1|]. split; [exact Ni| exact Wp].
Qed.

Lemma ok_c_open_mf : forall X md ce ex nb s1,
  md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND -> gs_fds s1 = md_fds0 ->
  (forall d, fs_lookup (gs_fs s1) GZP = Some d -> d = []) ->
  ospec ns (fun s mo => s = s1 /\ own_g X s mo) (c_open gops GZIO_NAME (gz_oflag md ce ex nb) 438)
    (fun r s _ => (r = inl 3 /\ open_okb s1 GZP (gz_oflag md ce ex nb) = true
                   /\ s = open_ghost GZP (gz_oflag md ce ex nb) 3 s1)
                  \/ ((exists e, r = inr e) /\ s = s1)).
Proof.
  intros X md ce ex nb s1 Hmd Hfds Hemp.
  assert (Hg : open_guard s1 GZP (gz_oflag md ce ex nb) = false)
    by (apply mo_guard; [rewrite Hfds; apply h_names0| exact Hemp]).
  assert (Ha : 3 <= bv_unsigned (alloc_fd (gs_fds s1)) <= 4096)
    by (rewrite Hfds, h_alloc0; change (bv_unsigned (wz 3)) with 3; lia).
  eapply ospec_post.
  - apply (ospec_of_mspec ns); [exact NS_SUB|].
    exact (mo_c_open strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
             X GZIO_NAME md ce ex nb s1 Hmd h_gzp_ok Hg Ha).
  - intros r s mo (_ & [(Er & Hok & _ & Es) | (He & Es)]).
    + left. rewrite Hfds, h_alloc0 in Er, Es. split; [exact Er|]. split; [exact Hok| exact Es].
    + right. split; [exact He| exact Es].
Qed.

(* GzM/MUniqO's local live_tac, copied (mo_live: read with direct -1 / 0, write / append 0 / 1) *)
Local Ltac live_tac_w2 :=
  first [ left; split; [reflexivity| first [left; reflexivity| right; reflexivity]]
        | right; left; split; [reflexivity| first [left; reflexivity| right; reflexivity]]
        | right; right; split; [reflexivity| first [left; reflexivity| right; reflexivity]] ].

Theorem ok_gzopen_aw_mf : forall X mode s0,
  gs_fds s0 = md_fds0 ->
  (fs_under (gs_fs s0) GZP = true -> fs_lookup (gs_fs s0) GZP = None) ->
  (fs_under (gs_fs s0) GZP = false -> fs_lookup (gs_fs s0) GZP = Some []) ->
  warm [] (Prog.ps_m (gs_p s0)) ->
  ospec ns (fun s mo => s = s0 /\ own_g X s mo) (gzopen gops GZIO_NAME mode)
    (fun r _ _ => (r = None \/ option_map alpha r = gzopen_abs (fs_under (gs_fs s0) GZP) mode)
                  /\ (forall g, r = Some g -> g_again g = 0)).   (* 1.4: and [again] 0, as GzM/MUniqOW.ok_gzopen_aw *)
Proof.
  intros X mode s0 Hfds Hu1 Hu0 W0.
  assert (Hemp : forall d, fs_lookup (gs_fs s0) GZP = Some d -> d = []).
  { intros d. destruct (fs_under (gs_fs s0) GZP) eqn:U; [rewrite (Hu1 eq_refl)| rewrite (Hu0 eq_refl)];
      intros E; [discriminate E| injection E as <-; reflexivity]. }
  unfold gzopen, gz_open. gzr.
  (* the state *)
  eapply ospec_bind with (Q1 := fun sp s mo => exists p, sp = Some p /\ own_k (fst p :: X) (gs_fds s0) (gs_fs s0) s mo
                                                         /\ warm [fst (fst p)] (Prog.ps_m (gs_p s))).
  { eapply ospec_post.
    - eapply ospec_pre;
        [apply (ok_malloc_kw_mf X GZ_STATE_SIZE (gs_fds s0) (gs_fs s0) [] s0);
           [unfold GZ_STATE_SIZE, WARM_N; lia| cbn; unfold WARM_L; lia| exact W0]|].
      intros s mo [-> Ho]. split; [reflexivity| exact (own_k_intro _ _ _ Ho)].
    - intros r s mo (p & -> & Hk & _ & Wp). exists p. split; [reflexivity|]. split; [exact Hk| exact Wp]. }
  intros sp. apply ospec_pointwise. intros s1 mo1 (p & -> & Hk1 & W1). cbv beta iota.
  (* the mode *)
  destruct (parse_mode mode mode0) as [pm|] eqn:Epm.
  2:{ apply ok_then_none. intros s mo. cbv beta. split; [left; reflexivity| intros g E; discriminate E]. }
  pose proof (mo_parse mode mode0 pm mo_mode0 Epm) as Hpm.
  destruct pm as [md lv st dr ce ex nb]. destruct Hpm as (Hm & Hl & Hs & Hd).
  cbn [pm_mode pm_level pm_strategy pm_direct pm_cloexec pm_excl pm_nonblock] in *.
  (* direct is -1, 0 or 1; NULL for no mode, reading with 'T', writing or
     appending with 'G' *)
  destruct Hm as [-> | [-> | [-> | ->]]]; destruct Hd as [-> | [-> | ->]]; zr.
  1-3, 6, 7, 10: apply ok_then_none; intros s mo; cbv beta; (split; [left; reflexivity| intros g E; discriminate E]).
  (* READ (direct 0), WRITE, APPEND: the path, the open *)
  all: eapply ospec_bind;
         [eapply ospec_pre;
            [apply (ok_malloc_kw_mf (fst p :: X) _ (gs_fds s0) (gs_fs s0) [fst (fst p)] s1);
               [pose proof h_gzn_len as Hz; unfold zlen in *; unfold WARM_N; lia| cbn; unfold WARM_L; lia| exact W1]
            | intros s mo [-> ->]; split; [reflexivity| exact Hk1]]|].
  all: intros sq; apply ospec_pointwise; intros s2 mo2 (q & -> & (Ho2 & Ef2 & Efs2) & _ & _); cbv beta iota.
  all: assert (Hu1' : fs_under (gs_fs s2) GZP = true -> fs_lookup (gs_fs s2) GZP = None) by (rewrite Efs2; exact Hu1).
  all: assert (Hu0' : fs_under (gs_fs s2) GZP = false -> fs_lookup (gs_fs s2) GZP = Some []) by (rewrite Efs2; exact Hu0).
  all: eapply ospec_bind;
         [eapply ospec_pre;
            [apply (ok_c_open_mf (fst q :: fst p :: X) _ ce ex nb s2);
               [ first [left; reflexivity| right; left; reflexivity| right; right; reflexivity]
               | rewrite Ef2; exact Hfds
               | rewrite Efs2; exact Hemp ]
            | intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  all: intros rfd; apply ospec_pointwise; intros s3 mo3 [(-> & Hok & Es3) | ((e & ->) & _)]; cbv beta iota zeta.
  (* the open failed (refused or not): both blocks freed, NULL *)
  2, 4, 6, 8, 10, 12: eapply ospec_bind; [apply ospec_true|]; intros u; apply ok_then_none; intros s mo; cbv beta;
           (split; [left; reflexivity| intros g E; discriminate E]).
  (* the six live branches, in order: read -1 / 0, write 0 / 1, append 0 / 1 (1.4) *)
  - (* READ: the start offset, 0 *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb GZP (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    assert (Hfs2 : fs_lookup (gs_fs s2) GZP = Some []).
    { rewrite Hokb in Hok. destruct (fs_lookup (gs_fs s2) GZP) as [d|] eqn:El; [|discriminate Hok].
      rewrite Efs2 in El. rewrite (Hemp d El). reflexivity. }
    subst s3.
    assert (HgE : gfd (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2) 3 = Some (FdFile GZP (wz 0))).
    { unfold gfd, open_ghost. cbn [gs_fds set_ghost]. rewrite GzInst.GzGhost.fd_lookup_insert, GzInst.GzGhost.bv_eqb_refl64, Hent.
      reflexivity. }
    assert (Hfs3 : fs_lookup (gs_fs (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2)) GZP = Some []).
    { unfold open_ghost. cbn [gs_fs set_ghost]. rewrite Hofs. exact Hfs2. }
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g2 _ _ => alpha g2 = cs_junk 0 (a_fresh pm0)) end.
    { eapply ospec_bind;
        [eapply ospec_pre; [exact (ok_lseek_cur0 strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                      i_inflate i_reset i_end ns _ 3 GZP eq_refl HgE Hfs3)| intros s mo [E _]; exact E]|].
      intros r. apply ospec_pointwise. intros s mo Er. cbv beta in Er. subst r. cbv beta iota.
      apply ospec_ret. intros s' mo' _. reflexivity. }
    intros g2. apply ospec_pointwise. intros s mo A2. cbv beta in A2.
    eapply ospec_post; [apply (ok_reset_ret_nm strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                 i_inflate i_reset i_end ns g2 _ _ A2)|].
    intros r s' mo' [Hr Ha]. cbv beta in Hr |- *. split; [| exact Ha]. right. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_READ lv st _ ce ex nb Epm ltac:(live_tac_w2) Hu1' Hu0' Hok).
  - (* READ: the start offset, 0 *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb GZP (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    assert (Hfs2 : fs_lookup (gs_fs s2) GZP = Some []).
    { rewrite Hokb in Hok. destruct (fs_lookup (gs_fs s2) GZP) as [d|] eqn:El; [|discriminate Hok].
      rewrite Efs2 in El. rewrite (Hemp d El). reflexivity. }
    subst s3.
    assert (HgE : gfd (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2) 3 = Some (FdFile GZP (wz 0))).
    { unfold gfd, open_ghost. cbn [gs_fds set_ghost]. rewrite GzInst.GzGhost.fd_lookup_insert, GzInst.GzGhost.bv_eqb_refl64, Hent.
      reflexivity. }
    assert (Hfs3 : fs_lookup (gs_fs (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2)) GZP = Some []).
    { unfold open_ghost. cbn [gs_fs set_ghost]. rewrite Hofs. exact Hfs2. }
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g2 _ _ => alpha g2 = cs_junk 0 (a_fresh pm0)) end.
    { eapply ospec_bind;
        [eapply ospec_pre; [exact (ok_lseek_cur0 strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                      i_inflate i_reset i_end ns _ 3 GZP eq_refl HgE Hfs3)| intros s mo [E _]; exact E]|].
      intros r. apply ospec_pointwise. intros s mo Er. cbv beta in Er. subst r. cbv beta iota.
      apply ospec_ret. intros s' mo' _. reflexivity. }
    intros g2. apply ospec_pointwise. intros s mo A2. cbv beta in A2.
    eapply ospec_post; [apply (ok_reset_ret_nm strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                 i_inflate i_reset i_end ns g2 _ _ A2)|].
    intros r s' mo' [Hr Ha]. cbv beta in Hr |- *. split; [| exact Ha]. right. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_READ lv st _ ce ex nb Epm ltac:(live_tac_w2) Hu1' Hu0' Hok).
  - (* WRITE *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr. apply ok_bind_ret. cbv beta.
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_post; [apply (ok_reset_ret_nm strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                   i_inflate i_reset i_end ns _ pm0); reflexivity|] end.
    intros r s' mo' [Hr Ha]. cbv beta in Hr |- *. split; [| exact Ha]. right. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_WRITE lv st _ ce ex nb Epm ltac:(live_tac_w2) Hu1' Hu0' Hok).
  - (* WRITE *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr. apply ok_bind_ret. cbv beta.
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_post; [apply (ok_reset_ret_nm strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                   i_inflate i_reset i_end ns _ pm0); reflexivity|] end.
    intros r s' mo' [Hr Ha]. cbv beta in Hr |- *. split; [| exact Ha]. right. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_WRITE lv st _ ce ex nb Epm ltac:(live_tac_w2) Hu1' Hu0' Hok).
  - (* APPEND: lseek(fd, 0, SEEK_END), then the handle writes *)
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g1 _ _ => alpha g1 = cs_junk 0 (a_fresh pm0) /\ g_mode g1 = GZ_WRITE) end.
    { eapply ospec_bind; [apply ospec_true|]. intros u. apply ospec_ret. intros s mo _. split; reflexivity. }
    intros g1. apply ospec_pointwise. intros s mo [A1 M1]. cbv beta. rewrite M1. zr. apply ok_bind_ret. cbv beta.
    eapply ospec_post; [apply (ok_reset_ret_nm strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                 i_inflate i_reset i_end ns g1 _ _ A1)|].
    intros r s' mo' [Hr Ha]. cbv beta in Hr |- *. split; [| exact Ha]. right. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_APPEND lv st _ ce ex nb Epm ltac:(live_tac_w2) Hu1' Hu0' Hok).
  - (* APPEND: lseek(fd, 0, SEEK_END), then the handle writes *)
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g1 _ _ => alpha g1 = cs_junk 0 (a_fresh pm0) /\ g_mode g1 = GZ_WRITE) end.
    { eapply ospec_bind; [apply ospec_true|]. intros u. apply ospec_ret. intros s mo _. split; reflexivity. }
    intros g1. apply ospec_pointwise. intros s mo [A1 M1]. cbv beta. rewrite M1. zr. apply ok_bind_ret. cbv beta.
    eapply ospec_post; [apply (ok_reset_ret_nm strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                                 i_inflate i_reset i_end ns g1 _ _ A1)|].
    intros r s' mo' [Hr Ha]. cbv beta in Hr |- *. split; [| exact Ha]. right. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_APPEND lv st _ ce ex nb Epm ltac:(live_tac_w2) Hu1' Hu0' Hok).
Qed.

End OpenWMF.
