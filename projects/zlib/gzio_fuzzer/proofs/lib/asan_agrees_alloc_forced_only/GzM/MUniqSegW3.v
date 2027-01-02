(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Lib.ITree Lib.Nodes Lib.Ceiling Lib.Decode Lib.RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Spec.Monad Spec.MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzContracts Gz.GzLib Gz.GzRead Gz.GzWrite Gz.GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioDecode GzH.GzioNodes GzH.GzioNodesFO GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MOwn GzM.MHandle GzM.MDriver GzM.MFile GzM.MApiS GzM.MSafeFO GzM.MHarnessP GzM.MHarness GzM.MOkP GzM.MOkPP GzM.MUniqA GzM.MUniqR GzM.MUniqO GzM.MUniqH GzM.MUniqW GzM.MUniqRW GzM.MUniqHW GzM.MHarnessMF GzM.MUniqSegW2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzMW.MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsA GzAInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.NoOUG GzADrv.NoOUR GzADrv.NoOUP GzADrv.NoOUI.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma gnstepAW_sub : forall n mo rsp mo' evs, gnstepAW n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs (_ & H & _). exact H. Qed.

Lemma gnstepA_fo' : forall n mo rsp mo' evs, gnstepA n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs (_ & H & _). exact H. Qed.

Section HarnWMF.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.  (* 1.4: GzM/MApiS' api_rows takes the inflate-state invariant *)
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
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
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).

Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Local Notation R f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ROWS).
Hypothesis PF80 : pf80 vsnprintf.
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.
Local Notation hci := (GzM.MHarness.hci dblocks iblocks dsinv obound OB WMAX).
Local Notation owh := (GzM.MUniqHW.owh dblocks iblocks).

(** (A1)'s premises at forced-only, as D_modelG takes them. *)
Hypothesis U_IINIT_W : u_iinit_w iblocks i_init2 gnstepA.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.
(* 1.4: inflateReset keeps the stream's blocks (GzM/MUniqHW's and MUniqRW's [IRES_BLK]) *)
Hypothesis IRES_BLK : forall is, iblk iblocks (i_reset is) = iblk iblocks is.
Local Notation UW f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel gnstepA dvalid).
Hypothesis UW_PUTC_W : UW uw_putc_w.
Hypothesis UW_PUTS_W : UW uw_puts_w.
Hypothesis UW_FWRITE_W : UW uw_fwrite_w.
Hypothesis UW_FLUSH_W : UW uw_flush_w.
Hypothesis UW_SETPARAMS_W : UW uw_setparams_w.
Hypothesis UW_PRINTF_W : UW uw_printf_w.
Hypothesis UC_CLOSE_W : uc_close_w dblocks iblocks dsinv obound strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel gnstepA OB WMAX.

(** The zlib models' init / end issue no open / unlinkat (GzADrv/NoOUI's premises). *)
Hypothesis N_DINIT : forall lv sg, noOUM (d_init2 lv sg).
Hypothesis N_DEND : forall d, noOUM (d_end d).
Hypothesis N_IINIT : noOUM i_init2.
Hypothesis N_IEND : forall i, noOUM (i_end i).
(* 1.4: inflate is monadic (GzM/MLib), so NoOUI's run_ops_p / gzclose ask its noOUM too (NoOUI's Ni_inflate) *)
Hypothesis N_IINFL : forall i inb ao, noOUM (i_inflate i inb ao).

Local Ltac gzr := cbn [gbind gret gunr gzops] in *.

(** MUniqH's [ok_open] at the may-fail relation (it only needs the relation within [nstep]). *)
(* premise [gz_fs_ok] -> "the name no directory", as MUniqH's [ok_open] *)
Lemma ok_open_mf : forall Y mode s2, gs_fds s2 = md_fds0 -> fs_under (gs_fs s2) GZP = false ->
  (forall dd, fs_lookup (gs_fs s2) GZP = Some dd -> dd = []) ->
  ospec gnstepAW (fun s mo => s = s2 /\ own_g Y s mo) (gzopen gops GZIO_NAME mode)
    (fun f s mo => hci Y 0 f s mo
                   /\ (gs_fs s = gs_fs s2 \/ (fs_under (gs_fs s2) GZP = false /\ gs_fs s = fs_set (gs_fs s2) GZP []))).
Proof.
  intros Y mode s2 Hfds2 Hfs2 Hemp2.
  assert (Ha : 3 <= bv_unsigned (alloc_fd (gs_fds s2)) <= 4096).
  { rewrite Hfds2, h_alloc0. change (bv_unsigned (wz 3)) with 3. lia. }
  assert (Hob : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= CAPV OB WMAX).
  { intros g Hs Hn Hk. pose proof (OB0 g Hs Hn Hk). unfold CAPV. lia. }
  pose proof (R r_open Y (CAPV OB WMAX) GZIO_NAME mode s2 h_gzp_ok h_gzn_bytes h_gzn_len Ha
                ltac:(rewrite Hfds2; reflexivity) Hemp2 (proj1 (fsok_of_notunder _ Hfs2)) Hob CAP) as Hopen.
  eapply ospec_post; [apply (ospec_of_mspec gnstepAW); [exact gnstepAW_sub| exact Hopen]|].
  intros f s3 mo3 (Ho3 & Hok & Hfs3 & Hsome & Hnone). fold GZP in Hfs3, Hsome.
  split; [|exact Hfs3].
  split; [exact Ho3|]. destruct f as [g|].
  - destruct (Hsome g eq_refl) as (Hfd & Hon & (e & Ef) & Hu & Hsz & Hsk & Hfl).
    rewrite Hfds2, h_alloc0 in Hfd, Ef. change (bv_unsigned (wz 3)) with 3 in Hfd.
    destruct Hok as [_ Hok]. destruct (Hok g eq_refl) as [Hused Hx].
    split; [exact Hfd|]. split; [rewrite <- Hfd; exact Hon|]. split; [exists e; exact Ef|].
    split; [destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hu| rewrite h_under_set; exact Hu]|].
    split; [lia|]. split; [lia|].
    intros Hw. pose proof (proj2 Ho3) as Hh. apply h_ok_Some in Hh as (_ & Hwr & _).
    destruct (Hwr Hw) as [[Hfresh _] _]. destruct (Hfresh Hsz) as [Hain _].
    pose proof (OB0 g Hsz Hain Hsk). rewrite Hfd in Hfl. lia.
  - split; [rewrite (Hnone eq_refl); exact Hfds2|].
    destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hfs2| rewrite h_under_set; exact U].
Qed.

Local Notation fuzz_rest :=
  (fuzz_rest_p strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel out).

(** gzopen from lps's starting table, a warm heap with no block live and an empty temp file or none: [ok_open_mf],
    [ok_gzopen_aw_mf] and MUniqRW's [ok_gzopen_w] together (MUniqHW's [ok_gzopen_all] at may-fail). *)
(* premise [gz_fs_ok] -> "the name no directory", as MUniqHW's [ok_gzopen_all] *)
Lemma ok_gzopen_all_mf : forall Y mode s2, gs_fds s2 = md_fds0 -> fs_under (gs_fs s2) GZP = false ->
  (fs_under (gs_fs s2) GZP = true -> fs_lookup (gs_fs s2) GZP = None) ->
  (fs_under (gs_fs s2) GZP = false -> fs_lookup (gs_fs s2) GZP = Some []) ->
  warm [] (Prog.ps_m (gs_p s2)) ->
  ospecP gnstepAW (fun s mo => s = s2 /\ own_g Y s mo) (gzopen gops GZIO_NAME mode)
    (fun f s mo => (hci Y 0 f s mo
                    /\ (gs_fs s = gs_fs s2 \/ (fs_under (gs_fs s2) GZP = false /\ gs_fs s = fs_set (gs_fs s2) GZP [])))
                   /\ (f = None \/ option_map alpha f = gzopen_abs (fs_under (gs_fs s2) GZP) mode) /\ owh f s).
Proof.
  intros Y mode s2 Hfds2 Hfs2 Hu1 Hu0 W2.
  assert (Hemp2 : forall dd, fs_lookup (gs_fs s2) GZP = Some dd -> dd = []).
  { intros dd. destruct (fs_under (gs_fs s2) GZP) eqn:U; [rewrite (Hu1 eq_refl)| rewrite (Hu0 eq_refl)];
      intros E; [discriminate E| injection E as <-; reflexivity]. }
  (* 1.4: [owh] adds [g_again g = 0], which MUniqSegW2's ok_gzopen_aw_mf now gives (as GzM/MUniqHW.ok_gzopen_all) *)
  eapply ospecP_post.
  { apply ospecP_conj_r; [exact (ok_open_mf Y mode s2 Hfds2 Hfs2 Hemp2)|].
    apply ospecP_conj_r.
    - exact (ok_gzopen_aw_mf strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
               gnstepAW gnstepAW_sub (u_malloc_w_all gnstepAW) Y mode s2 Hfds2 Hu1 Hu0 W2).
    - eapply ospecP_pre;
        [eapply ospecP_post;
           [exact (ok_gzopen_w dblocks iblocks obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                     i_init2 i_inflate i_reset i_end gnstepAW (u_malloc_w_all gnstepAW) DB_LEN IB_LEN GZIO_NAME mode s2
                     ltac:(pose proof h_gzn_len as Hz; unfold zlen in *; unfold WARM_N; lia) W2)|]|].
      + intros f s mo H. exact H.
      + intros s mo [-> _]. reflexivity. }
  intros f s mo (Hh & (Ha & Hg) & Hw). split; [exact Hh|]. split; [exact Ha|].
  destruct f as [g|]; [split; [exact Hw| exact (Hg g eq_refl)]| exact I].
Qed.

(** musl's remove of the temp file: [hinv] after it ([h_remove_mf]), and only guarded nodes. *)
(* premise [gz_fs_ok] -> "the name no directory", as MHarnessMF's [h_remove_mf] *)
Lemma ok_remove_mf : forall Y s5, gs_fds s5 = md_fds0 -> fs_under (gs_fs s5) GZP = false ->
  ospecP gnstepAW (fun s mo => s = s5 /\ own_g Y s mo) (remove_path gops hops GZIO_NAME) (fun _ => hinv Y).
Proof.
  intros Y s5 Hfds5 Hok5. apply ospecP_of.
  - apply (ospec_of_mspec gnstepAW); [exact gnstepAW_sub|].
    exact (h_remove_mf strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end out
             Y s5 Hfds5 Hok5).
  - apply (pspecP_prog gnstepAW _ (fun _ => True)). unfold remove_path. cbn [h_unlinkat hzops]. gzr.
    eapply pspecP_bind; [apply ok_unlinkat_P|]. intros r _.
    destruct (r =? - EISDIR_N); [apply ok_unlinkat_P| apply pspecP_ret; exact I].
Qed.

(** One patched call from [hinv] and a warm heap with no block live reaches only guarded nodes at [gnstepAW]. *)
Theorem ok_fuzz_one_w_mf : forall Y d s0, Forall (fun b => 0 <= b < 256) d -> warm [] (Prog.ps_m (gs_p s0)) ->
  ospecP gnstepAW (fun s mo => s = s0 /\ hinv Y s mo) (fuzz_one_p gops hops gfuel d) (fun _ _ _ => True).
Proof.
  intros Y d s0 Hd W0. destruct (dec_plan_ok d Hd) as [Hops Hlen].
  apply ospecP_pointwise. intros s mo [<- Hinv]. pose proof Hinv as (Ho & Hfds & Hfs).
  rewrite (fuzz_one_p_split strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
             i_end gfuel out d).
  gzr.
  set (mode := upto_nul (vla_bytes (p_mode (dec_plan d)) [])).
  (* the sealed mkstemp *)
  eapply ospecP_bind;
    [eapply ospecP_pre;
       [apply ospecP_of;
          [ apply (ospec_of_mspec gnstepAW); [exact gnstepAW_sub|];
            exact (h_c_mkstemp_mf strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                     i_end Y s Hfds)
          | apply prog_mkstemp ]
       | intros s' mo' [-> ->]; split; [reflexivity| exact Ho]]|].
  intros rfd. apply ospecP_pointwise. intros s1 mo1 (Ho1 & [(U & -> & Es1) | ((e & ->) & Es1)]); cbv beta iota.
  - (* the temp file created; its fd closed *)
    subst s1.
    assert (Hl3 : fd_lookup (gs_fds (open_ghost GZP MKF 3 s)) (wz 3) = Some (open_entry GZP MKF))
      by (unfold open_ghost; cbn [gs_fds set_ghost]; rewrite Hfds; reflexivity).
    eapply ospecP_bind;
      [eapply ospecP_pre;
         [apply ospecP_of;
            [ apply (ospec_of_mspec gnstepAW); [exact gnstepAW_sub|];
              exact (h_c_close3_mf strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                       i_reset i_end Y (open_entry GZP MKF) (open_ghost GZP MKF 3 s) Hl3)
            | apply prog_close ]
         | intros s' mo' [-> ->]; split; [reflexivity| exact Ho1]]|].
    intros u. apply ospecP_pointwise. intros s2 mo2 [Ho2 Es2].
    unfold fuzz_rest_p. gzr. cbv zeta. fold mode.
    assert (Hfds2 : gs_fds s2 = md_fds0).
    { rewrite Es2. unfold close_ghost, open_ghost. cbn [gs_fds set_ghost]. rewrite Hfds.
      apply md_remove_insert. exact h_lookup0. }
    assert (Hfs2 : gs_fs s2 = fs_set (gs_fs s) GZP []) by (rewrite Es2; reflexivity).
    assert (Hu2 : fs_under (gs_fs s2) GZP = false) by (rewrite Hfs2, h_under_set; exact U).
    assert (Hl2 : fs_lookup (gs_fs s2) GZP = Some []) by (rewrite Hfs2; apply h_lookup_set_self).
    assert (Hok2 : gz_fs_ok (gs_fs s2)) by (apply fsok_of_notunder; exact Hu2).
    assert (W2 : warm [] (Prog.ps_m (gs_p s2))) by (rewrite Es2; exact W0).
    (* the mode cell, gzopen *)
    eapply ospecP_bind; [apply ok_cell_zeroP|]. intros m. cbv beta. apply ospecP_pure. intros Em. fold mode in Em.
    subst m.
    eapply ospecP_bind.
    { eapply ospecP_pre;
        [exact (ok_gzopen_all_mf Y mode s2 Hfds2 Hu2 (fun E => ltac:(rewrite Hu2 in E; discriminate E)) (fun _ => Hl2)
                  W2)|].
      intros s' mo' [-> ->]. split; [reflexivity| exact Ho2]. }
    intros f. apply ospecP_pointwise. intros s3 mo3 [[Hc3 _] [Habs W3]].
    assert (Hfr : forall g, f = Some g -> cj (alpha g) /\ c_have (alpha g) = 0).
    { intros g Eg. subst f. destruct Habs as [E|E]; [discriminate E| exact (gzopen_abs_fresh _ _ _ (eq_sym E))]. }
    (* the operations: (A1)'s row at gnstepA, moved to gnstepAW *)
    eapply ospecP_bind;
      [eapply ospecP_pre;
         [apply (ospecP_agree gnstepA gnstepAW);
            [ exact gnstepA_AW_agree
            | eapply noOUI_run_ops_p; assumption
            | exact (ok_ops_w dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                       d_end i_init2 i_inflate i_reset i_end gfuel out gnstepA dvalid ROWS PF80 OB WMAX WC WMAX_nn
                       gnstepA_fo' (u_malloc_w_all gnstepA) U_IINIT_W DB_LEN IB_LEN IRES_BLK UW_PUTC_W UW_PUTS_W UW_FWRITE_W
                       UW_FLUSH_W UW_SETPARAMS_W UW_PRINTF_W UC_CLOSE_W Y (p_ops (dec_plan d)) f s3 Hops Hlen Hfr W3) ]
         | intros s' mo' [-> ->]; split; [reflexivity| exact Hc3]]|].
    intros [f' stop]. apply ospecP_pointwise. intros s4 mo4 (Hc4 & _ & _ & _ & W4). cbn [fst snd] in Hc4, W4.
    cbv beta iota.
    (* gzclose *)
    eapply ospecP_bind;
      [eapply ospecP_pre;
         [apply (ospecP_agree gnstepA gnstepAW);
            [ exact gnstepA_AW_agree
            | eapply noOUI_gzclose; assumption
            | exact (ok_gzcloseP dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                       d_end i_init2 i_inflate i_reset i_end gfuel gnstepA ROWS OB WMAX WC WMAX_nn gnstepA_fo' UC_CLOSE_W
                       Y f' s4 (fun g E => ltac:(rewrite E in W4; exact (proj1 W4)))) ]   (* 1.4: owh = wh /\ again 0 *)
         | intros s' mo' [-> ->]; split; [reflexivity| exact Hc4]]|].
    intros r. apply ospecP_pointwise. intros s5 mo5 (Hinv5 & Hmv5 & _). pose proof Hinv5 as (Ho5 & Hfds5 & Hok5).
    (* the remove needs no key under the name (model ): [hci] gives it at [s4] in both
       cases, and gzclose moves the file system only at the name ([fs_mv]) *)
    assert (Hu4 : fs_under (gs_fs s4) GZP = false).
    { destruct Hc4 as [_ Hc4']. destruct f' as [g|];
        [exact (proj1 (proj2 (proj2 (proj2 Hc4'))))| exact (proj2 Hc4')]. }
    assert (Hu5 : fs_under (gs_fs s5) GZP = false).
    { destruct Hmv5 as [E|(d5 & E)]; rewrite E; [exact Hu4| rewrite h_under_set; exact Hu4]. }
    (* the remove, the cell's close *)
    eapply ospecP_bind;
      [eapply ospecP_pre; [exact (ok_remove_mf Y s5 Hfds5 Hu5)| intros s' mo' [-> ->]; split; [reflexivity| exact Ho5]]|].
    intros r2. eapply ospecP_bind; [apply ok_vcloseP|]. intros u2. apply ospecP_ret. intros s' mo' _. exact I.
  - (* the create failed (a forced EISDIR, or a refusal): the call returns 0 at once (patch 05) *)
    apply ospecP_ret. intros s' mo' _. exact I.
Qed.

End HarnWMF.
