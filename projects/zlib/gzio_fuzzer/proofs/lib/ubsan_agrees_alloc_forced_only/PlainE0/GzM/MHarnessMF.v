(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MFile MDriver MSafeFO MApiS MHarnessP MHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma openat_err_dec : forall ok e, In e openat_errnos -> dec_rz ok (efferr e) = Some (- e) /\ -4095 <= - e < 0.
Proof.
  intros ok e He. pose proof (openat_errnos_range e He) as R. split; [|lia].
  unfold efferr, eff0. apply h_dec_err. exact R.
Qed.

Lemma unlinkat_err_dec : forall ok e, In e unlinkat_errnos ->
  dec_rz ok (efferr e) = Some (- e) /\ - e <> 0 /\ - e <> - EISDIR_N.
Proof.
  intros ok e He. pose proof (unlinkat_errnos_range e He) as R.
  split; [unfold efferr, eff0; apply h_dec_err; exact R|]. split; [lia|].
  cbv [unlinkat_errnos In] in He.
  (* unlinkat_errnos has six errnos (EOVERFLOW added) *)
  repeat (destruct He as [<- | He]; [vm_compute; discriminate|]). destruct He.
Qed.

(** the refusals before the type test lie in [unlinkat_errnos]. *)
Lemma mf_before_type_In : forall e, In e unlink_before_type_errnos -> In e unlinkat_errnos.
Proof.
  intros e He. unfold unlink_before_type_errnos in He. unfold unlinkat_errnos. cbn in He |- *. intuition.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The sealed mkstemp's open, unlinkat: at the may-fail configuration        *)
(* ------------------------------------------------------------------------- *)

(** The open: fd 3 on the created (or truncated) file, or an errno (a forced EISDIR, or a refusal) and the ghost
    as it was. *)
Lemma h_sys_mkstemp_mf : forall X s0 mode, gs_fds s0 = md_fds0 ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_open GZIO_NAME MKSTEMP_FLAGS mode)
    (fun v s mo => own_g X s mo /\
       ((fs_under (gs_fs s0) GZP = false /\ v = 3 /\ s = open_ghost GZP MKF 3 s0)
        \/ (-4095 <= v < 0 /\ s = s0))).
Proof.
  intros X s0 mode Hfds. unfold g_sys_open.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP. fold MKF. rewrite (h_mkf_guard s0 Hfds), h_mkf_node.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
      ((fs_under (gs_fs s0) GZP = false /\ v = 3
        /\ OWN X (Gg (fd_insert md_fds0 (wz 3) (open_entry GZP MKF)) (open_fs (gs_fs s0) GZP MKF)) (gs_p s0) mo)
       \/ (-4095 <= v < 0 /\ own_g X s mo))).
  - apply mspec_sys. intros s mo [-> ->].
    assert (Hsafe : nsafe (NOpenF GZP MKF) mo2).
    { destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
      cbn [nsafe]. split; [rewrite h_mkf; lia|]. split; [reflexivity|].
      split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|]. split; [exact Hl2|]. split; assumption. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst. pose proof Hst as Hst0.
    apply nstep_mf_iff in Hst as [Hst | (_ & e & He & -> & -> & ->)].
    + apply nstep_fo_openf in Hst. unfold wcreate_res_fo in Hst. cbv beta zeta in Hst.
      change (Z.ldiff MKF open_ignored_flags) with wr_create_flags in Hst.
      rewrite wcf_wr_ea, wcf_wr_a, wcf_xc_wr in Hst. cbv iota in Hst. rewrite EFS in Hst.
      destruct (fs_under (gs_fs s0) GZP) eqn:U; cbv iota in Hst.
      * injection Hst as E1 E2 E3. subst rsp mo' evs. exists (- EISDIR). split.
        -- unfold dec_open_g. rewrite h_dec_err by (unfold EISDIR; lia). reflexivity.
        -- split; [reflexivity|]. right. split; [unfold EISDIR; lia| exact Ho].
      * unfold create_res_fo in Hst. cbv zeta in Hst. rewrite EF, Hfds, h_alloc0, h_lookup0 in Hst. cbv iota in Hst.
        injection Hst as E1 E2 E3. subst rsp mo' evs. exists 3. split.
        -- unfold dec_open_g. rewrite h_dec_val3. rewrite Hfds, h_alloc0, h_lookup0, h_mkf_okb, U. reflexivity.
        -- split; [reflexivity|]. left. split; [reflexivity| split; [reflexivity|]].
           eapply own_g_node; [exact Ho| exact Hst0| exact Hsafe| reflexivity| reflexivity| reflexivity].
    + cbn [fs_errs fs_node_errnos] in He. destruct (openat_err_dec fd_ok e He) as [Hd Hn].
      exists (- e). split.
      * unfold dec_open_g. rewrite Hd. replace (- e <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
        reflexivity.
      * split; [reflexivity|]. right. split; [exact Hn| exact Ho].
  - intros v. apply mspec_pointwise. intros s mo [Es H].
    destruct H as [(U & -> & H) | (Hn & H)].
    + replace (0 <=? 3) with true by reflexivity.
      eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = open_ghost GZP MKF 3 s0).
      * apply mspec_upd'. intros s' mo' [-> ->]. rewrite Es. split; [| reflexivity].
        unfold own_g, open_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. rewrite Hfds. exact H.
      * intros u. apply mspec_ret. intros s' mo' [H' E']. split; [exact H'| left; auto].
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia).
      apply mspec_ret. intros s' mo' [-> ->]. split; [exact H| right; split; [exact Hn| exact Es]].
Qed.

(** unlinkat(name, 0) with no fd on the name and no key under it: the file removed, -ENOENT, or a refusal (the file
    stays). *)
Lemma h_unlink0_mf : forall X s0, fd_names_path (gs_fds s0) GZP = false -> fs_under (gs_fs s0) GZP = false ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat GZIO_NAME 0)
    (fun v s mo => own_g X s mo
       /\ ((fs_under (gs_fs s0) GZP = true /\ v = - EISDIR_N /\ s = s0)
           \/ (fs_under (gs_fs s0) GZP = false /\ v <> - EISDIR_N
               /\ (s = s0 \/ s = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0)))).
Proof.
  intros X s0 Hn Hu. unfold g_unlinkat.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP.
  replace (0 =? AT_REMOVEDIR) with false by reflexivity.
  replace (unlink_guard s0 GZP false) with false by (unfold unlink_guard; rewrite Hu, Hn; reflexivity).
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
      ((fs_under (gs_fs s0) GZP = true /\ v = - EISDIR_N /\ own_g X s mo)
       \/ (fs_under (gs_fs s0) GZP = false /\ v <> - EISDIR_N
           /\ ((v <> 0 /\ own_g X s mo)
               \/ (v = 0 /\ OWN X (Gg (gs_fds s0) (fs_remove (gs_fs s0) GZP)) (gs_p s0) mo))))).
  - apply mspec_sys. intros s mo [-> ->].
    destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
    assert (Hsafe : nsafe (NUnlinkat GZP false) mo2).
    { cbn [nsafe]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
      split; [exact Hl2|]. split; [exact Hsl|]. split; [exact Hdr|].
      split; [rewrite EFS; exact Hu|]. rewrite EF. exact Hn. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst. pose proof Hst as Hst0.
    apply nstep_mf_iff in Hst as [Hst | (Hr & e & He & -> & -> & ->)].
    + apply nstep_fo_unlinkat in Hst. unfold unlink_res_fo in Hst. cbv beta zeta in Hst. rewrite EFS, Hu in Hst.
      cbv iota in Hst.
      destruct (fs_lookup (gs_fs s0) GZP) as [d|] eqn:L; cbv iota in Hst.
      * rewrite EF, Hn in Hst. cbv iota in Hst. injection Hst as E1 E2 E3. subst rsp mo' evs.
        exists 0. split; [exact h_dec_val0|]. split; [reflexivity|]. right. split; [exact Hu|].
        split; [unfold EISDIR_N; lia|]. right. split; [reflexivity|].
        eapply own_g_node; [exact Ho| exact Hst0| exact Hsafe| reflexivity| |].
        -- cbn [m_fds with_fs]. exact EF.
        -- cbn [m_fs with_fs]. reflexivity.
      * injection Hst as E1 E2 E3. subst rsp mo' evs. exists (- ENOENT).
        split; [apply h_dec_err; unfold ENOENT; lia|]. split; [reflexivity|]. right. split; [exact Hu|].
        split; [unfold ENOENT, EISDIR_N; lia|]. left. split; [unfold ENOENT; lia| exact Ho].
    + cbn [fs_refusable] in Hr. rewrite EFS in Hr.
      destruct (fs_under (gs_fs s0) GZP) eqn:U; [cbn in Hr; discriminate Hr|].
      cbn [fs_errs fs_node_errnos] in He. destruct (unlinkat_err_dec zero_ok e He) as (Hd & H0 & HI).
      exists (- e). split; [exact Hd|]. split; [reflexivity|]. right. split; [reflexivity|].
      split; [exact HI|]. left. split; [exact H0| exact Ho].
  - intros v. apply mspec_pointwise. intros s mo [Es H].
    destruct H as [(U & -> & H) | (U & Hv & [(Hv0 & H) | (-> & H)])].
    + replace (- EISDIR_N =? 0) with false by reflexivity. apply mspec_ret. intros s' mo' [-> ->].
      split; [exact H|]. left. split; [exact U|]. split; [reflexivity| exact Es].
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv0). apply mspec_ret.
      intros s' mo' [-> ->]. split; [exact H|]. right. split; [exact U|]. split; [exact Hv| left; exact Es].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_bind with
        (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0).
      * apply mspec_upd'. intros s' mo' [-> ->]. rewrite Es. split; [|reflexivity].
        unfold own_g, set_ghost. cbn [gs_p gs_fds gs_fs]. exact H.
      * intros u. apply mspec_ret. intros s' mo' [H' E']. split; [exact H'|]. right.
        split; [exact U|]. split; [exact Hv| right; exact E'].
Qed.

Lemma h_rmdir_mf : forall X s0, gs_fds s0 = md_fds0 ->
  fs_under (gs_fs s0) GZP = false ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat GZIO_NAME AT_REMOVEDIR)
        (fun _ s mo => own_g X s mo /\ s = s0).
Proof.
  intros X s0 Hfds Hu. unfold g_unlinkat.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP.
  replace (AT_REMOVEDIR =? AT_REMOVEDIR) with true by reflexivity.
  replace (unlink_guard s0 GZP true) with false
    by (unfold unlink_guard; rewrite Hfds, Hu, h_hasfile0; reflexivity).
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v <> 0 /\ own_g X s mo).
  - apply mspec_sys. intros s mo [-> ->].
    destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
    assert (Hsafe : nsafe (NUnlinkat GZP true) mo2).
    { cbn [nsafe]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
      split; [exact Hl2|]. split; [exact Hsl|]. split; [exact Hdr|].
      split; [rewrite EFS; exact Hu| exact I]. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    apply nstep_mf_iff in Hst as [Hst | (Hr & e & He & -> & -> & ->)].
    + apply nstep_fo_unlinkat in Hst. unfold unlink_res_fo in Hst. cbv beta zeta in Hst. rewrite EFS, Hu in Hst.
      cbv iota in Hst.
      destruct (fs_lookup (gs_fs s0) GZP) as [d|]; cbv iota in Hst; injection Hst as E1 E2 E3; subst rsp mo' evs.
      * exists (- ENOTDIR). split; [apply h_dec_err; unfold ENOTDIR; lia|].
        split; [reflexivity|]. split; [unfold ENOTDIR; lia| exact Ho].
      * exists (- ENOENT). split; [apply h_dec_err; unfold ENOENT; lia|].
        split; [reflexivity|]. split; [unfold ENOENT; lia| exact Ho].
    + (* a refusal before the type test (GzH/GzioNodesMF): an errno, nothing
         changes *)
      cbn [fs_errs] in He. destruct (unlinkat_err_dec zero_ok e (mf_before_type_In e He)) as (Hd & H0 & _).
      exists (- e). split; [exact Hd|]. split; [reflexivity|]. split; [exact H0| exact Ho].
  - intros v. apply mspec_pointwise. intros s mo (Es & Hv & H).
    replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv).
    apply mspec_ret. intros s' mo' [-> ->]. split; [exact H| exact Es].
Qed.

End WithCeiling.

(* ------------------------------------------------------------------------- *)
(* The patched harness at the may-fail configuration                         *)
(* ------------------------------------------------------------------------- *)

Section HarnMF.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : MHandle.ISInv IS}.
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
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).

Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Local Notation R f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ROWS).
Hypothesis PF80 : pf80 vsnprintf.
(** The adapter's line, over [nstep] ([MHarnessInst.emit_out_ok] proves it before lifting it to forced_only). *)
Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec (own_k X F FS) (out l) (fun _ => own_k X F FS).
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.
Local Notation CAPV := (MHarness.CAPV OB WMAX).
Local Notation hci := (MHarness.hci dblocks iblocks dsinv obound OB WMAX).

(** The rest of one patched call, after the sealed mkstemp and its close: [MHarnessP.fuzz_rest_p] at the
    instance, written out ([fuzz_rest_p_eq]). *)
Definition fuzz_rest_p (d : list Z) : Monad.M GSt Z :=
  let pl := dec_plan d in
  gbind gops (h_vla_open hops (VZero (p_mode pl))) (fun m =>
  gbind gops (gzopen gops GZIO_NAME (upto_nul m)) (fun file =>
  gbind gops (run_ops_p gops hops gfuel file (p_ops pl)) (fun x => match x with (file', stop) =>
  gbind gops (gzclose gops gfuel file') (fun _ =>
  gbind gops (remove_path gops hops GZIO_NAME) (fun _ =>
  gbind gops (h_vla_close hops) (fun _ =>
  gret gops (if stop then -1 else 0)))) end))).


(** Patch 05's call: a refused mkstemp returns 0; a created file is closed, then the rest. *)
Lemma fuzz_one_p_split : forall d,
  fuzz_one_p gops hops gfuel d =
  gbind gops (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    (fun rfd => match rfd with
                | inl fd => gbind gops (c_close gops fd) (fun _ => fuzz_rest_p d)
                | inr _ => gret gops 0
                end).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The steps on gzops / hzops                                                *)
(* ------------------------------------------------------------------------- *)

Lemma mf_gbind : forall {A B} (m : Monad.M GSt A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q1 Q,
  mspec P m Q1 -> (forall a, mspec (Q1 a) (f a) Q) -> mspec P (gbind gops m f) Q.
Proof. intros A B m f P Q1 Q H1 H2. exact (mspec_bind m f P Q1 Q H1 H2). Qed.

Lemma mf_gret : forall {A} (a : A) (P : @assn GSt) (Q : A -> @assn GSt),
  (forall s mo, P s mo -> Q a s mo) -> mspec P (gret gops a) Q.
Proof. intros A a P Q H. exact (mspec_ret a P Q H). Qed.

Lemma mf_cell : forall (P : @assn GSt) i, mspec P (h_vla_open hops i) (fun _ => P).
Proof.
  intros P i. change (h_vla_open hops i) with (g_vla_open i). unfold g_vla_open.
  destruct i as [v|v|sz].
  - eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H _]. exact H.
  - apply mspec_ret. auto.
  - eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H _]. exact H.
Qed.

Lemma mf_cell_copy : forall (P : @assn GSt) v,
  mspec P (h_vla_open hops (VCopy v)) (fun J s mo => P s mo /\ length J = length (vla_bytes v [])).
Proof.
  intros P v. change (h_vla_open hops (VCopy v)) with (g_vla_open (VCopy v)).
  unfold g_vla_open.
  eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H HL].
  split; [exact H|]. rewrite Nat2Z.id in HL. destruct (cell_okb v J); [exact HL| reflexivity].
Qed.

Lemma mf_cell_zero : forall (P : @assn GSt) v,
  mspec P (h_vla_open hops (VZero v)) (fun J s mo => P s mo /\ J = vla_bytes v []).
Proof.
  intros P v. change (h_vla_open hops (VZero v)) with (g_vla_open (VZero v)).
  unfold g_vla_open. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
Qed.

Lemma mf_close : forall (P : @assn GSt), mspec P (h_vla_close hops) (fun _ => P).
Proof. intros P. exact (mspec_ret tt P (fun _ => P) (fun s mo H => H)). Qed.

(** The sealed mkstemp through musl's open: fd 3 on the created file, or an error with the ghost as it was. *)
Lemma h_c_mkstemp_mf : forall X s0, gs_fds s0 = md_fds0 ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    (fun r s mo => own_g X s mo /\
       ((fs_under (gs_fs s0) GZP = false /\ r = inl 3 /\ s = open_ghost GZP MKF 3 s0)
        \/ ((exists e, r = inr e) /\ s = s0))).
Proof.
  intros X s0 Hfds. unfold c_open.
  eapply mf_gbind; [exact (h_sys_mkstemp_mf X s0 _ Hfds)|]. intros v. cbv beta.
  apply mspec_pointwise. intros s mo (Ho & H).
  replace ((0 <=? v) && negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false
    by (destruct (0 <=? v); reflexivity).
  eapply mf_gbind with (Q1 := fun _ s' mo' => s' = s /\ mo' = mo); [apply mf_gret; intros s1 mo1 H1; exact H1|].
  intros u.
  apply mf_gret. intros s' mo' [-> ->]. split; [exact Ho|].
  destruct H as [(U & -> & ->)|(Hn & ->)].
  - left. split; [exact U| split; reflexivity].
  - right. split; [| reflexivity].
    replace (sys_failed v) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    eexists; reflexivity.
Qed.

Lemma h_c_close3_mf : forall X e s0, fd_lookup (gs_fds s0) (wz 3) = Some e ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (c_close gops 3) (fun _ s mo => own_g X s mo /\ s = close_ghost 3 s0).
Proof.
  intros X e s0 Hl. unfold c_close.
  eapply mf_gbind; [exact (h_close_in X 3 e s0 eq_refl Hl)|].
  intros r. cbv beta zeta. apply mspec_pointwise. intros s mo (Ho & -> & ->).
  apply mf_gret. intros s' mo' [-> ->]. split; [exact Ho| reflexivity].
Qed.


Lemma h_remove_mf : forall X s0, gs_fds s0 = md_fds0 -> fs_under (gs_fs s0) GZP = false ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (remove_path gops hops GZIO_NAME) (fun _ => hinv X).
Proof.
  intros X s0 Hfds Hu. unfold remove_path.
  eapply mf_gbind; [exact (h_unlink0_mf X s0 ltac:(rewrite Hfds; reflexivity) Hu)|]. intros r. cbv beta.
  apply mspec_pointwise. intros s mo (Ho & [(U & -> & ->)|(U & Hr & Es)]).
  - rewrite Hu in U. discriminate U.
  - replace (r =? - EISDIR_N) with false by (symmetry; apply Z.eqb_neq; exact Hr).
    apply mf_gret. intros s' mo' [-> ->]. split; [exact Ho|].
    destruct Es as [->| ->]; cbn [gs_fds gs_fs set_ghost].
    + split; [exact Hfds| apply fsok_of_notunder; exact Hu].
    + split; [exact Hfds|]. apply fsok_of_notunder. rewrite h_under_remove. exact U.
Qed.

(* ------------------------------------------------------------------------- *)
(* Within a call                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma hci_api_mf : forall {A} k (hd : option G -> A -> option G) m Y i f,
  api_s dblocks iblocks dsinv obound wcost k hd m -> 0 <= k <= KMAX -> 0 <= i <= 1 ->
  mspec (hci Y i f) (m f) (fun r => hci Y (i + 1) (hd f r)).
Proof.
  intros A k hd m Y i f Hrow Hk Hi.
  apply mspec_pointwise. intros s0 mo0 [Ho Hc].
  assert (Hiw : i * WMAX <= WMAX) by nia.
  eapply mspec_conseq.
  - apply (Hrow Y CAPV f GZP s0).
    + intros g ->. destruct Hc as (_ & _ & _ & _ & Hu & _). unfold gz_used in Hu. unfold POS_MAX, KMAX in *. lia.
    + intros g ->. destruct Hc as (_ & _ & _ & _ & _ & Hx & _). unfold POS_MAX. lia.
    + intros g ->. destruct Hc as (Hfd & Hon & _). rewrite Hfd. exact Hon.
    + intros g -> Hw. destruct Hc as (Hfd & _ & _ & _ & _ & _ & Hfl). rewrite Hfd. specialize (Hfl Hw).
      pose proof (WC k Hk). unfold MHarness.CAPV. lia.
  - intros s mo [-> ->]. split; [reflexivity| exact Ho].
  - intros r s mo (Ho' & Hstep & Hgrow & Hmove & Hnull). split; [exact Ho'|].
    destruct f as [g|].
    + destruct Hc as (Hfd & Hon & (e0 & Ef0) & Hu0 & Hused & Hx & Hfl).
      destruct (hd (Some g) r) as [g'|] eqn:Ehd.
      * destruct (proj2 Hstep g g' eq_refl ltac:(first [exact Ehd | reflexivity])) as (Hm & Hfd' & Hused' & Hx').
        destruct (Hmove g eq_refl) as [HF HS]. rewrite Hfd in HF.
        split; [rewrite Hfd', Hfd; reflexivity|].
        assert (Htab : (exists e, gs_fds s = fd_insert md_fds0 (wz 3) e) /\ fd_on s 3 GZP).
        { destruct HF as [(e & He & EF)|EF].
          - split; [exists e; rewrite EF, Ef0; apply md_insert_insert|].
            exists e. split; [unfold gfd; rewrite EF; apply md_lookup_insert_same| exact He].
          - split; [exists e0; rewrite EF; exact Ef0|]. unfold fd_on, gfd in *. rewrite EF. exact Hon. }
        destruct Htab as [Htab Hon']. split; [exact Hon'|]. split; [exact Htab|].
        split; [destruct HS as [ES|(d & ES)]; rewrite ES; [exact Hu0| rewrite h_under_set; exact Hu0]|].
        split; [unfold KMAX in *; lia|]. split; [lia|].
        intros Hw. rewrite Hm in Hw.
        pose proof (Hgrow g g' eq_refl ltac:(first [exact Ehd | reflexivity]) Hw) as Hg.
        rewrite Hfd', Hfd in Hg. specialize (Hfl Hw). pose proof (WC k Hk). lia.
      * exfalso. pose proof (proj1 Hstep ltac:(first [exact Ehd | reflexivity])) as E. discriminate E.
    + destruct (Hnull eq_refl) as (Ehd & EF & ES). rewrite Ehd. destruct Hc as [Hf0 Hfs0].
      split; [rewrite EF; exact Hf0| rewrite ES; exact Hfs0].
Qed.

(* the post says the name is no implied directory, which
   musl's remove next needs on model (it was [hinv]) *)
Lemma hci_close_mf : forall Y i f, 0 <= i <= 2 ->
  mspec (hci Y i f) (gzclose gops gfuel f)
        (fun _ s mo => own_g Y s mo /\ gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false).
Proof.
  intros Y i f Hi. apply mspec_pointwise. intros s0 mo0 [Ho Hc].
  assert (Hiw : i * WMAX <= 2 * WMAX) by nia.
  eapply mspec_conseq.
  - apply (R r_close Y CAPV f GZP s0).
    + intros g ->. destruct Hc as (_ & _ & _ & _ & Hu & _). unfold gz_used in Hu. unfold POS_MAX, KMAX in *. lia.
    + intros g ->. destruct Hc as (Hfd & Hon & _). rewrite Hfd. exact Hon.
    + intros g -> Hw. destruct Hc as (Hfd & _ & _ & _ & _ & _ & Hfl). rewrite Hfd. specialize (Hfl Hw).
      pose proof (WC 0 ltac:(unfold KMAX; lia)). unfold MHarness.CAPV. lia.
  - intros s mo [-> ->]. split; [reflexivity| exact Ho].
  - intros r s mo (Ho' & Hsome & Hnone). split; [exact Ho'|].
    destruct f as [g|].
    + destruct Hc as (Hfd & _ & (e0 & Ef0) & Hu0 & _). destruct (Hsome g eq_refl) as [EF ES].
      rewrite Hfd, Ef0 in EF. rewrite md_remove_insert in EF by exact h_lookup0. split; [exact EF|].
      destruct ES as [ES|(d & ES)]; rewrite ES; [exact Hu0| rewrite h_under_set; exact Hu0].
    + destruct Hc as [Hf0 Hfs0]. destruct (Hnone eq_refl) as [EF ES]. rewrite EF, ES. split; assumption.
Qed.

(** One decoded operation (the issued [run_op]; the patched one defers to it for the cases the patches leave). *)
Lemma h_run_op_mf : forall Y i f o, op_ok o -> 0 <= i <= 1 ->
  mspec (hci Y i f) (run_op gops hops gfuel f o) (fun r => hci Y (i + 1) (fst r)).
Proof.
  intros Y i f o Ho Hi. unfold run_op. cbv beta zeta.
  pose proof PF80 as (PFD & PFF & PFC & PFS & PFT).
  destruct o; cbn [op_ok] in Ho.
  - (* GPutc *)
    eapply mf_gbind; [apply (hci_api_mf 1 hd1 _ Y i f (R r_putc _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GPuts *)
    eapply mf_gbind; [apply mf_cell_copy|]. intros J. cbn beta. apply mspec_pure. intros HJ.
    eapply mf_gbind; [apply (hci_api_mf _ hd1 _ Y i f (R r_puts _)); [| exact Hi]|].
    { unfold zlen, KMAX. pose proof (upto_nul_len J).
      match goal with H : v_size ?v <= 16 |- _ => pose proof (vla_len v) end. lia. }
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GFwrite *)
    eapply mf_gbind; [apply mf_cell_copy|]. intros J. cbn beta. apply mspec_pure. intros HJ.
    destruct Ho as (Hsz & Hn & Hv).
    assert (Hb : sz * nitems <= zlen J) by (unfold zlen; rewrite HJ, vla_len_eq by nia; lia).
    eapply mf_gbind; [apply (hci_api_mf _ hd1 _ Y i f (R r_fwrite J sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GRead *)
    eapply mf_gbind; [apply mf_cell|]. intros J. cbn beta.
    eapply mf_gbind; [apply (hci_api_mf _ hd2 _ Y i f (R r_read sz ltac:(lia))); [unfold KMAX; lia| exact Hi]|].
    intros [[f' r'] x]. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GSeek *)
    assert (Hp : forall x, x <= 256 -> x <= POS_MAX) by (intros x Hx; unfold POS_MAX; lia).
    eapply mf_gbind; [apply (hci_api_mf _ hd1 _ Y i f (R r_seek _ _ (Hp _ Ho))); [unfold KMAX; lia| exact Hi]|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GTell *)
    apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
  - (* GGetc *)
    eapply mf_gbind; [apply (hci_api_mf 1 hd1 _ Y i f (R r_getc)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GUngetc *)
    eapply mf_gbind; [apply (hci_api_mf 1 hd1 _ Y i f (R r_ungetc _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GGets *)
    eapply mf_gbind; [apply mf_cell|]. intros J. cbn beta.
    eapply mf_gbind; [apply (hci_api_mf _ hd1 _ Y i f (R r_gets sz ltac:(lia))); [unfold KMAX; lia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GSetparams *)
    eapply mf_gbind; [apply (hci_api_mf 0 hd1 _ Y i f (R r_setparams _ _ (proj1 Ho) (proj2 Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GFlush *)
    eapply mf_gbind; [apply (hci_api_mf 0 hd1 _ Y i f (R r_flush _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GPrintfD *)
    eapply mf_gbind; [apply (hci_api_mf 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFD value o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GPrintfF *)
    eapply mf_gbind; [apply (hci_api_mf 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFF bits o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GPrintfC *)
    eapply mf_gbind; [apply (hci_api_mf 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFC c o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GPrintfS *)
    eapply mf_gbind; [apply mf_cell_copy|]. intros J. cbn beta. apply mspec_pure. intros HJ.
    assert (HJ16 : zlen (upto_nul J) <= 16) by (unfold zlen; pose proof (upto_nul_len J); pose proof (vla_len v); lia).
    eapply mf_gbind; [apply (hci_api_mf 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFS _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GPrintfFmt *)
    eapply mf_gbind; [apply mf_cell_zero|]. intros J. cbn beta. apply mspec_pure. intros HJ.
    assert (HJ16 : zlen J <= 16) by (subst J; unfold zlen; pose proof (vla_len v); lia).
    eapply mf_gbind; [apply (hci_api_mf 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFT _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GOffset *)
    eapply mf_gbind; [apply (hci_api_mf 0 hd0 _ Y i f (R r_offset)); unfold KMAX; lia|].
    intros x. cbn beta. apply mf_gret. intros s mo H. exact H.
  - (* GRewind *)
    eapply mf_gbind; [apply (hci_api_mf 0 hd1 _ Y i f (R r_rewind)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GEof *)
    apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
  - (* GDirect *)
    eapply mf_gbind; [apply (hci_api_mf 0 hd1 _ Y i f (R r_direct)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GBuffer *)
    eapply mf_gbind; [apply (hci_api_mf 0 hd1 _ Y i f (R r_buffer _ Ho)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GError *)
    apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
  - (* GClearerr *)
    eapply mf_gbind; [apply (hci_api_mf 0 hdi _ Y i f (R r_clearerr)); unfold KMAX; lia|].
    intros f'. cbn beta. apply mf_gret. intros s mo H. exact H.
  - (* GFread *)
    eapply mf_gbind; [apply mf_cell|]. intros J. cbn beta.
    eapply mf_gbind; [apply (hci_api_mf _ hd2 _ Y i f (R r_fread sz nitems ltac:(lia) ltac:(lia) ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [[f' r'] x]. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GGetc_ *)
    eapply mf_gbind; [apply (hci_api_mf 1 hd1 _ Y i f (R r_getc)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply mf_gret. intros s mo H. exact H.
  - (* GClose *)
    eapply mf_gbind; [apply (hci_close_mf Y i f); lia|]. intros [r1 r2]. cbn beta iota.
    apply mf_gret. intros s mo (Ho' & Hf & Hfs). split; [apply h_own_None; exact Ho'| split; assumption].
  - (* GVersion *)
    apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
  - (* GCompileFlags *)
    apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
  - (* GCrcTable *)
    apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
  - (* GZError *)
    apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
Qed.

(** One patched operation: patch 03's zero-filled cells (cases 1, 2, 11/3); every other case is [h_run_op_mf]'s. *)
Lemma h_run_op_p_mf : forall Y i f o, op_ok o -> 0 <= i <= 1 ->
  mspec (hci Y i f) (run_op_p gops hops gfuel f o) (fun r => hci Y (i + 1) (fst r)).
Proof.
  intros Y i f o Ho Hi.
  destruct o; cbn [run_op_p]; try exact (h_run_op_mf Y i f _ Ho Hi); cbv beta zeta; cbn [op_ok] in Ho.
  - (* GPuts *)
    eapply mf_gbind; [apply mf_cell_zero|]. intros J. cbn beta. apply mspec_pure. intros HJ. subst J.
    eapply mf_gbind; [apply (hci_api_mf _ hd1 _ Y i f (R r_puts _)); [| exact Hi]|].
    { unfold zlen, KMAX. pose proof (upto_nul_len (vla_bytes v [])). pose proof (vla_len v). lia. }
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GFwrite *)
    eapply mf_gbind; [apply mf_cell_zero|]. intros J. cbn beta. apply mspec_pure. intros HJ. subst J.
    destruct Ho as (Hsz & Hn & Hv).
    assert (Hb : sz * nitems <= zlen (vla_bytes v [])) by (unfold zlen; rewrite vla_len_eq by nia; lia).
    eapply mf_gbind; [apply (hci_api_mf _ hd1 _ Y i f (R r_fwrite _ sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
  - (* GPrintfS *)
    pose proof PF80 as (_ & _ & _ & PFS & _).
    eapply mf_gbind; [apply mf_cell_zero|]. intros J. cbn beta. apply mspec_pure. intros HJ. subst J.
    assert (HJ16 : zlen (upto_nul (vla_bytes v [])) <= 16)
      by (unfold zlen; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply mf_gbind; [apply (hci_api_mf 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFS _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply mf_gbind; [apply mf_close|]. intros u. apply mf_gret. intros s mo H. exact H.
Qed.

Lemma h_run_ops_p_mf : forall Y os i f, Forall op_ok os -> 0 <= i -> i + Z.of_nat (length os) <= 2 ->
  mspec (hci Y i f) (run_ops_p gops hops gfuel f os) (fun r => hci Y 2 (fst r)).
Proof.
  intros Y os. induction os as [|o os IH]; intros i f Hok Hi Hl; cbn [run_ops_p].
  - apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. cbn [length Z.of_nat] in Hl. lia.
  - inversion Hok as [|? ? Ho Hos]; subst. cbn [length] in Hl. rewrite Nat2Z.inj_succ in Hl.
    eapply mf_gbind; [apply h_run_op_p_mf; [exact Ho| lia]|]. intros [f' stop]. cbn beta iota.
    destruct stop.
    + apply mf_gret. intros s mo H. eapply hci_mono; [exact WMAX_nn| | exact H]. lia.
    + apply (IH (i + 1) f' Hos); lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* One call, the calls, the adapter                                          *)
(* ------------------------------------------------------------------------- *)

(** The rest of a call when the temp file is empty or absent: [MHarness.h_fuzz_one_p]'s tail, over [nstep]. *)
(* the start state's third fact is "the name no
   directory" (it was [gz_fs_ok]), which the remove at the end needs on model *)
Lemma h_rest_empty_mf : forall Y d s2 mo2, Forall (fun b => 0 <= b < 256) d ->
  (own_g Y s2 mo2 /\ gs_fds s2 = md_fds0 /\ fs_under (gs_fs s2) GZP = false) ->
  (forall dd, fs_lookup (gs_fs s2) GZP = Some dd -> dd = []) ->
  mspec (fun s mo => s = s2 /\ mo = mo2) (fuzz_rest_p d) (fun rc s mo => hinv Y s mo /\ (rc = 0 \/ rc = -1)).
Proof.
  intros Y d s2 mo2 Hd (Ho2 & Hfds2 & Hfs2) Hemp2. destruct (dec_plan_ok d Hd) as [Hops Hlen].
  unfold fuzz_rest_p. cbv zeta.
  eapply mf_gbind; [apply mf_cell_zero|]. intros m. cbv beta.
  apply mspec_pointwise. intros s2' mo2' ((-> & ->) & _).
  assert (Ha : 3 <= bv_unsigned (alloc_fd (gs_fds s2)) <= 4096).
  { rewrite Hfds2, h_alloc0. change (bv_unsigned (wz 3)) with 3. lia. }
  assert (Hob : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= CAPV).
  { intros g Hs Hn Hk. pose proof (OB0 g Hs Hn Hk). unfold MHarness.CAPV. lia. }
  pose proof (R r_open Y CAPV GZIO_NAME (upto_nul m) s2 h_gzp_ok h_gzn_bytes h_gzn_len Ha
                ltac:(rewrite Hfds2; reflexivity) Hemp2
                (proj1 (fsok_of_notunder _ Hfs2)) Hob CAP) as Hopen.
  eapply mf_gbind;
    [eapply mspec_pre; [exact Hopen| intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  intros f. cbv beta. apply mspec_pointwise. intros s3 mo3 (Ho3 & Hok & Hfs3 & Hsome & Hnone).
  fold GZP in Hfs3, Hsome.
  assert (Hci : hci Y 0 f s3 mo3).
  { split; [exact Ho3|]. destruct f as [g|].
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
      destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hfs2| rewrite h_under_set; exact U]. }
  eapply mf_gbind;
    [eapply mspec_pre; [apply (h_run_ops_p_mf Y (p_ops (dec_plan d)) 0 f Hops); lia| intros s mo [-> ->]; exact Hci]|].
  intros [f' stop]. cbv beta iota.
  eapply mf_gbind; [apply (hci_close_mf Y 2 f'); lia|]. intros r. cbv beta.
  apply mspec_pointwise. intros s4 mo4 (Ho4 & Hfds4 & Hfs4).
  eapply mf_gbind;
    [eapply mspec_pre; [exact (h_remove_mf Y s4 Hfds4 Hfs4)| intros s mo [-> ->]; split; [reflexivity| exact Ho4]]|].
  intros r2. cbv beta.
  eapply mf_gbind; [apply mf_close|]. intros u2.
  apply mf_gret. intros s mo H. split; [exact H|]. destruct stop; [right| left]; reflexivity.
Qed.

(** One patched call over [nstep]: mkstemp (created, a forced EISDIR, or refused). A failure returns 0 at once
    (patch 05); a created file is closed, then the rest runs from the empty file ([h_rest_empty_mf]). *)
Lemma h_fuzz_one_p_mf : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec (hinv Y) (fuzz_one_p gops hops gfuel d) (fun rc s mo => hinv Y s mo /\ (rc = 0 \/ rc = -1)).
Proof.
  intros Y d Hd. rewrite fuzz_one_p_split.
  apply mspec_pointwise. intros s0 mo0 (Ho & Hfds & Hfs).
  eapply mf_gbind;
    [eapply mspec_pre; [exact (h_c_mkstemp_mf Y s0 Hfds)| intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
  intros rfd. apply mspec_pointwise. intros s1 mo1 (Ho1 & [(U & -> & ->)|((e & ->) & ->)]); cbv beta iota.
  2: { apply mf_gret. intros s mo [-> ->]. split; [split; [exact Ho1| split; assumption]| left; reflexivity]. }
  (* the call carries "the name no directory" (U), which
     the remove needs on model *)
  eapply mf_gbind with (Q1 := fun _ s mo => (own_g Y s mo /\ gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false)
                                           /\ fs_lookup (gs_fs s) GZP = Some []).
  { eapply mspec_conseq;
      [apply (h_c_close3_mf Y (open_entry GZP MKF) (open_ghost GZP MKF 3 s0));
       unfold open_ghost; cbn [gs_fds set_ghost]; rewrite Hfds; reflexivity
      | intros s mo [-> ->]; split; [reflexivity| exact Ho1]|].
    intros _ s mo [Ho2 ->]. split; [split; [exact Ho2| split]|].
    - unfold close_ghost, open_ghost. cbn [gs_fds set_ghost]. rewrite Hfds. apply md_remove_insert.
      exact h_lookup0.
    - unfold close_ghost, open_ghost. cbn [gs_fs set_ghost].
      change (open_fs (gs_fs s0) GZP MKF) with (fs_set (gs_fs s0) GZP []). rewrite h_under_set. exact U.
    - unfold close_ghost, open_ghost. cbn [gs_fs set_ghost].
      change (open_fs (gs_fs s0) GZP MKF) with (fs_set (gs_fs s0) GZP []). apply h_lookup_set_self. }
  intros u. cbv beta.
  apply mspec_pointwise. intros s2 mo2 [Hinv2 L].
  apply (h_rest_empty_mf Y d s2 mo2 Hd Hinv2). intros dd E. rewrite L in E. injection E as <-. reflexivity.
Qed.

Lemma h_out_mf : forall Y rc, rc = 0 \/ rc = -1 -> mspec (hinv Y) (h_stdout hops (dec_line rc)) (fun _ => hinv Y).
Proof.
  intros Y rc Hrc. apply mspec_pointwise. intros s mo (Ho & Hf & Hfs).
  eapply mspec_conseq;
    [apply (OUT Y (gs_fds s) (gs_fs s) (dec_line rc)); destruct Hrc as [->| ->]; [left| right]; reflexivity| |].
  - intros s' mo' [-> ->]. split; [exact Ho| split; reflexivity].
  - intros _ s' mo' [Ho' [E1 E2]]. split; [exact Ho'|]. rewrite E1, E2. split; assumption.
Qed.

Lemma h_run_calls_p_mf : forall Y d n bad, Forall (fun b => 0 <= b < 256) d ->
  mspec (hinv Y) (run_calls_p gops hops gfuel d n bad) (fun _ => hinv Y).
Proof.
  intros Y d n. induction n as [|n IH]; intros bad Hd; cbn [run_calls_p].
  - apply mf_gret. auto.
  - eapply mf_gbind; [apply h_fuzz_one_p_mf; exact Hd|]. intros rc. cbv beta.
    apply mspec_pure. intros Hrc.
    eapply mf_gbind; [apply h_out_mf; exact Hrc|]. intros u. apply IH. exact Hd.
Qed.

(** The patched adapter's [target_run] over [nstep], from the driver's ghost. *)
Theorem h_target_run_p_mf : forall X d cfg FS, gz_fs_ok FS -> Forall (fun b => 0 <= b < 256) d ->
  mspec (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (target_run_p gops hops gfuel d cfg)
        (fun _ => lownA own_w X).
Proof.
  intros X d cfg FS Hfs Hd. unfold target_run_p. cbv zeta.
  apply mspec_pointwise. intros s0 mo0 [(Y & Ho) [Ef Efs]].
  eapply mf_gbind with (Q1 := fun a s mo => match a with
                                            | None => own_g (Y ++ X) s mo
                                            | Some None => hinv (Y ++ X) s mo
                                            | Some (Some q) => hinv (fst q :: Y ++ X) s mo
                                            end).
  - destruct (zlen d =? 0); cbv iota.
    + apply mf_gret. intros s mo [-> ->]. split; [exact Ho| split; [exact Ef| rewrite Efs; exact Hfs]].
    + eapply mf_gbind.
      { eapply mspec_pre; [apply (h_malloc_k (Y ++ X) (zlen d) md_fds0 FS); unfold zlen; lia|].
        intros s mo [-> ->]. split; [exact Ho| split; assumption]. }
      intros [q|]; cbv beta iota; apply mf_gret; intros s mo [H [E1 E2]].
      * split; [exact H| split; [exact E1| rewrite E2; exact Hfs]].
      * exact H.
  - intros [[q|]|]; cbv beta iota.
    + eapply mf_gbind; [apply h_run_calls_p_mf; exact Hd|]. intros bad.
      eapply mf_gbind; [eapply mspec_pre; [apply (g_free_spec (Y ++ X) q)| intros s mo [H _]; exact H]|].
      intros u. apply mf_gret. intros s mo H. exists Y. apply own_g_w. exact H.
    + eapply mf_gbind; [apply h_run_calls_p_mf; exact Hd|]. intros bad.
      eapply mf_gbind; [apply g_free_none_spec|]. intros u.
      apply mf_gret. intros s mo (H & _). exists Y. apply own_g_w. exact H.
    + apply mf_gret. intros s mo H. exists Y. apply own_g_w. exact H.
Qed.

End HarnMF.
