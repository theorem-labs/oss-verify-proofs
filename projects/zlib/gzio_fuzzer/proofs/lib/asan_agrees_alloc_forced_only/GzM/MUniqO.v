(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqO — gzopen's characterization for (A1)'s uniqueness lemma

    The harness opens its temp file right after the sealed mkstemp: the file exists and is empty unless its name is
    an implied directory, where it is absent (GzSt's [gzio_name_ok]).  Every NULL-free Ok path of gzopen at a node
    relation inside nstep_fo then ends with what [gzopen_abs] says: NULL exactly when the mode does not parse, is
    no mode, is read with 'T', asks for an exclusive create (the file exists), or the name is an implied directory;
    otherwise a fresh handle whose control fields [a_fresh] reads off the mode.
    - [fo_open_ans]: at nstep_fo, with a free descriptor and the ghost equal to lps's, the open answers that
      descriptor exactly when the ghost says the open can succeed ([open_okb]), else an errno (no injected one);
    - [ok_c_open_neg]: so musl's open fails only where [open_okb] is false; with MOpen's [mo_c_open], [ok_c_open]:
      fd 3 and [open_ghost] where [open_okb] holds, an errno where it does not;
    - [ok_lseek_cur0]: gz_open's lseek(fd, 0, SEEK_CUR) on the fresh read fd answers 0;
    - [ok_abs_ok] / [ok_abs_fail]: the open's success test is [gzopen_abs]'s, on the harness's file system;
    - [ok_gzopen]: the characterization, from [own_g] (MOpen's D steps carry it).
    zlib 1.4: NULL also for "rT", "wG" and "aG"; a 'G' read handle opens with direct -1; gz_reset
    takes gz_open's junk 0 to -1 on a read handle ([u_reset_fresh] from [cs_junk 0 (a_fresh pm)]); the returned
    handle's [again] is 0, which (A1)'s rows (MUniqA's [urow]) take. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling Decode RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioNodesFO GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MDriver MFile MApi MApiS MLib MOpen MHarness
  MOkP MUniqA MUniqR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The abstract result                                                       *)
(* ------------------------------------------------------------------------- *)

(** The fresh handle gz_open returns, after gz_reset, on the harness's name.  1.4: a read handle's direct is 1
    (auto-detect) or -1 ('G'); gz_reset sets a read handle's junk to -1 (a write handle keeps gz_open's 0). *)
Definition a_fresh (pm : gzmode) : ctl :=
  mkCtl (if pm_mode pm =? GZ_APPEND then GZ_WRITE else pm_mode pm) Z_OK
        (if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm)
        0 GZBUFSIZE 0 0 0 0 LOOK 0 0 0 (pm_level pm) (pm_strategy pm) (zlen GZIO_NAME)
        (if pm_mode pm =? GZ_READ then -1 else 0).

(** gzopen(name, mode) right after the sealed mkstemp, [under] when the name is an implied directory.  1.4 (O4):
    reading with 'T' and writing or appending with 'G' return NULL. *)
Definition gzopen_abs (under : bool) (mode : list Z) : option ctl :=
  if under then None
  else match parse_mode mode mode0 with
       | None => None
       | Some pm =>
           if pm_mode pm =? GZ_NONE then None
           else if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 1) then None
           else if negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1) then None
           else if negb (pm_mode pm =? GZ_READ) && pm_excl pm then None
           else Some (a_fresh pm)
       end.

(** The modes gz_open goes on with (1.4). *)
Definition mo_live (md dr : Z) : Prop :=
  md = GZ_READ /\ (dr = -1 \/ dr = 0) \/ md = GZ_WRITE /\ (dr = 0 \/ dr = 1) \/ md = GZ_APPEND /\ (dr = 0 \/ dr = 1).

Local Ltac live_tac :=
  first [ left; split; [reflexivity| first [left; reflexivity| right; reflexivity]]
        | right; left; split; [reflexivity| first [left; reflexivity| right; reflexivity]]
        | right; right; split; [reflexivity| first [left; reflexivity| right; reflexivity]] ].

(** The open's success test at gz_open's words, on the harness's name (1.4: 'N' changes no word lps reads). *)
Lemma ok_oflag : forall {CE__ : Ceiling} (s : GSt) md ce ex nb, md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  open_okb s GZP (gz_oflag md ce ex nb)
  = if md =? GZ_READ then match fs_lookup (gs_fs s) GZP with Some _ => true | None => false end
    else negb (fs_under (gs_fs s) GZP) && (if ex then match fs_lookup (gs_fs s) GZP with Some _ => false | None => true end
                                           else true).
Proof. intros CE__ s md ce ex nb [-> | [-> | ->]]; destruct ce, ex, nb; reflexivity. Qed.

(** The open succeeds where [gzopen_abs] gives a handle, on a name that is an empty file or an implied directory. *)
Lemma ok_abs_ok : forall {CE__ : Ceiling} (s : GSt) mode md lv st dr ce ex nb,
  parse_mode mode mode0 = Some (mkMode md lv st dr ce ex nb) -> mo_live md dr ->
  (fs_under (gs_fs s) GZP = true -> fs_lookup (gs_fs s) GZP = None) ->
  (fs_under (gs_fs s) GZP = false -> fs_lookup (gs_fs s) GZP = Some []) ->
  open_okb s GZP (gz_oflag md ce ex nb) = true ->
  gzopen_abs (fs_under (gs_fs s) GZP) mode = Some (a_fresh (mkMode md lv st dr ce ex nb)).
Proof.
  intros CE__ s mode md lv st dr ce ex nb Ep Hmd Hu1 Hu0 Hok. unfold gzopen_abs. rewrite Ep.
  cbn [pm_mode pm_direct pm_excl].
  assert (Hmd' : md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND)
    by (destruct Hmd as [[-> _]|[[-> _]|[-> _]]]; auto).
  rewrite (ok_oflag s md ce ex nb Hmd') in Hok. revert Hok.
  destruct (fs_under (gs_fs s) GZP) eqn:U; intros Hok.
  - rewrite (Hu1 eq_refl) in Hok.
    destruct Hmd as [[-> [-> | ->]]|[[-> [-> | ->]]|[-> [-> | ->]]]]; vm_compute in Hok; discriminate Hok.
  - rewrite (Hu0 eq_refl) in Hok.
    destruct Hmd as [[-> [-> | ->]]|[[-> [-> | ->]]|[-> [-> | ->]]]];
      first [reflexivity| destruct ex; vm_compute in Hok; first [discriminate Hok | reflexivity]].
Qed.

Lemma ok_abs_fail : forall {CE__ : Ceiling} (s : GSt) mode md lv st dr ce ex nb,
  parse_mode mode mode0 = Some (mkMode md lv st dr ce ex nb) -> mo_live md dr ->
  (fs_under (gs_fs s) GZP = false -> fs_lookup (gs_fs s) GZP = Some []) ->
  open_okb s GZP (gz_oflag md ce ex nb) = false -> gzopen_abs (fs_under (gs_fs s) GZP) mode = None.
Proof.
  intros CE__ s mode md lv st dr ce ex nb Ep Hmd Hu0 Hok. unfold gzopen_abs. rewrite Ep.
  cbn [pm_mode pm_direct pm_excl].
  assert (Hmd' : md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND)
    by (destruct Hmd as [[-> _]|[[-> _]|[-> _]]]; auto).
  rewrite (ok_oflag s md ce ex nb Hmd') in Hok. revert Hok.
  destruct (fs_under (gs_fs s) GZP) eqn:U; intros Hok; [reflexivity|].
  rewrite (Hu0 eq_refl) in Hok.
  destruct Hmd as [[-> [-> | ->]]|[[-> [-> | ->]]|[-> [-> | ->]]]];
    first [vm_compute in Hok; discriminate Hok| destruct ex; vm_compute in Hok; first [discriminate Hok | reflexivity]].
Qed.

(** gz_reset takes gz_open's handle (junk 0) to the fresh one: 1.4 sets a read handle's junk to -1. *)
Lemma u_reset_fresh : forall pm, u_reset (cs_junk 0 (a_fresh pm)) = a_fresh pm.
Proof.
  intros [md lv st dr ce ex nb]. unfold u_reset, u_error, cs_skip14, a_fresh. cbn [pm_mode pm_level pm_strategy pm_direct].
  cbv zeta. cbn [c_mode cs_have cs_past cs_junk].
  destruct (Z.eqb_spec md GZ_APPEND) as [->|Ha]; [reflexivity|].
  destruct (Z.eqb_spec md GZ_READ) as [->|Hr]; reflexivity.
Qed.

(** Closed boolean tests: computed (MOpen's). *)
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

Section Open.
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
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).

Hypothesis NS_FO : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs.
Hypothesis U_MALLOC : u_malloc ns.

Local Ltac gzr := cbn [gbind gret gunr gzops gmalloc gfree gfresh gsys_read gsys_lseek gsys_open gsys_fcntl gi_init2
                        gi_end gstrerror] in *.

Lemma ns_sub : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs H. exact (nstep_fo_sub _ _ _ _ _ (NS_FO _ _ _ _ _ H)). Qed.

(* ------------------------------------------------------------------------- *)
(* The open's answer at nstep_fo                                             *)
(* ------------------------------------------------------------------------- *)

Ltac wcf :=
  rewrite ?Z.eqb_refl, ?wcf_ea0, ?wcf_ea_ec, ?wcf_ea_a, ?wcf_a0, ?wcf_a_ec, ?wcf_a_ea, ?wcf_ec0, ?wcf_ec_ea,
    ?wcf_ec_a, ?wcf_wr0, ?wcf_wr_ec, ?wcf_wr_ea, ?wcf_wr_a, ?wcf_xc_ea, ?wcf_xc_a, ?wcf_xc_wr in *;
  cbn [orb andb negb] in *.

(** With a free descriptor, the open at nstep_fo answers the descriptor exactly when [open_okb] holds. *)
Lemma fo_open_ans : forall (s : GSt) mo p fl rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> name_okb p = true -> oflags_okb fl = true ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  nstep_fo (open_node p fl) mo rsp mo' evs ->
  if open_okb s p fl then rsp = eff0 (alloc_fd (m_fds mo)) else exists e, 1 <= e <= 4095 /\ rsp = efferr e.
Proof.
  intros s mo p fl rsp mo' evs EF EFS Hn Hf Hfree Hst.
  destruct (name_okb_spec p Hn) as (Hsl & Hdr & Hl1 & Hl2). destruct (oflags_okb_spec fl Hf) as [Hfr Hw].
  unfold open_okb, open_appendb. unfold open_word in *. rewrite <- EFS.
  revert Hst. unfold open_node.
  set (w := Z.ldiff fl open_ignored_flags) in *.
  assert (Ew : Z.ldiff fl open_ignored_flags = w) by reflexivity. clearbody w.
  destruct (Z.eqb_spec w 0) as [E0|E0]; intros Hst.
  - apply nstep_fo_open in Hst. destruct Hst as [_ Hst].
    assert (Hpm : (path_max <=? length p)%nat = false) by (apply Nat.leb_gt; unfold path_max, NAME_MAX in *; lia).
    rewrite Hpm in Hst. cbv iota in Hst.
    destruct p as [|c p']; [cbn [length] in Hl1; lia|]. cbv iota in Hst.
    unfold path_is_dirref in Hdr. apply orb_false_iff in Hdr as [Ed _]. rewrite Ed in Hst. cbv iota in Hst.
    destruct (fs_lookup (m_fs mo) (c :: p')) as [d|] eqn:El; cbv iota in Hst |- *.
    + unfold open_result_fo in Hst. cbv zeta in Hst. rewrite Hfree in Hst. destruct Hst as [-> _]. reflexivity.
    + destruct Hst as [-> _]. exists ENOENT. split; [unfold ENOENT; lia| reflexivity].
  - destruct Hw as [Hw|Hw]; [contradiction|].
    apply nstep_fo_openf in Hst. rewrite Ew in Hst. clear Ew. unfold wcreate_res_fo in Hst. cbv zeta in Hst.
    revert Hst.
    destruct (Z.eqb_spec w excl_append_create_flags) as [Ea|Ea];
      [| destruct (Z.eqb_spec w append_create_flags) as [Eb|Eb];
         [| destruct (is_excl_create w) eqn:Ec]]; intros Hst.
    4: (unfold wcreate_word in Hw; apply orb_true_iff in Hw as [Hw|Hw]; [| apply Z.eqb_eq in Hw; contradiction];
        apply orb_true_iff in Hw as [Hw|Hw]; [| apply Z.eqb_eq in Hw; contradiction];
        apply orb_true_iff in Hw as [Hw|Hw]; [| rewrite Ec in Hw; discriminate Hw];
        apply Z.eqb_eq in Hw; subst w).
    all: try subst w; wcf.
    all: destruct (fs_under (m_fs mo) p) eqn:Fu; cbn [negb andb] in *;
      [ injection Hst as -> _ _; eexists; split; [| reflexivity]; unfold EEXIST, EISDIR; lia |].
    1, 3: destruct (fs_lookup (m_fs mo) p) as [d|] eqn:Fl; cbv iota in Hst |- *;
      [ injection Hst as -> _ _; eexists; split; [| reflexivity]; unfold EEXIST; lia |].
    all: unfold create_res_fo in Hst; cbv zeta in Hst; rewrite Hfree in Hst; injection Hst as -> _ _; reflexivity.
Qed.

(** open(2) answers an errno only where [open_okb] is false. *)
Lemma ok_sys_open_neg : forall X path fl mode s1,
  name_okb (bytes_of path) = true -> oflags_okb (Z.lor fl O_LARGEFILE) = true ->
  open_guard s1 (bytes_of path) (Z.lor fl O_LARGEFILE) = false -> gs_fds s1 = md_fds0 ->
  ospec ns (fun s mo => s = s1 /\ own_g X s mo) (g_sys_open path fl mode)
    (fun v _ _ => v < 0 -> open_okb s1 (bytes_of path) (Z.lor fl O_LARGEFILE) = false).
Proof.
  intros X path fl mode s1 Hn Hf Hg Hfds. unfold g_sys_open.
  eapply ospec_bind; [apply ospec_get|]. intros s2. apply ospec_pointwise. intros s mo [E1 [E2 Ho]].
  subst s. subst s2. cbv zeta. rewrite Hg.
  set (p := bytes_of path) in *. set (fl' := Z.lor fl O_LARGEFILE) in *.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  assert (Hfree : fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None) by (rewrite EF, Hfds, h_alloc0; exact h_lookup0).
  eapply ospec_bind with (Q1 := fun v _ _ => v < 0 -> open_okb s1 p fl' = false).
  - apply ospec_sys. intros s' mo1 rsp mo2 evs v [Es Em] Hst Hd. subst s' mo1.
    destruct (open_okb s1 p fl') eqn:Hok; [|intros _; reflexivity].
    pose proof (fo_open_ans s1 mo p fl' rsp mo2 evs EF EFS Hn Hf Hfree (NS_FO _ _ _ _ _ Hst)) as Ha.
    rewrite Hok in Ha. subst rsp. intros Hv. exfalso.
    rewrite EF, Hfds, h_alloc0 in Hd. unfold dec_open_g in Hd.
    change (eff0 (wz 3)) with (mkEffect (wz 3) [] []) in Hd. rewrite h_dec_val3 in Hd.
    replace (3 <? 0) with false in Hd by reflexivity.
    destruct (_ && _ && _) in Hd; [injection Hd as <-; lia| discriminate Hd].
  - intros v. apply ospec_pointwise. intros s3 mo3 Hv.
    destruct (0 <=? v) eqn:Hp.
    + eapply ospec_bind; [apply ospec_true|]. intros u. apply ospec_ret. intros s' mo' _ Hn'.
      apply Z.leb_le in Hp. lia.
    + apply ospec_ret. intros s' mo' _. exact Hv.
Qed.

(** musl's open at gz_open's flags fails only where [open_okb] is false. *)
Lemma ok_c_open_neg : forall X md ce ex nb s1,
  md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  open_guard s1 GZP (gz_oflag md ce ex nb) = false -> gs_fds s1 = md_fds0 ->
  ospec ns (fun s mo => s = s1 /\ own_g X s mo) (c_open gops GZIO_NAME (gz_oflag md ce ex nb) 438)
    (fun r _ _ => (exists e, r = inr e) -> open_okb s1 GZP (gz_oflag md ce ex nb) = false).
Proof.
  intros X md ce ex nb s1 Hmd Hg Hfds. unfold c_open. gzr.
  pose proof (mo_lor_lf md ce ex nb) as EL.
  eapply ospec_bind with (Q1 := fun v _ _ => v < 0 -> open_okb s1 GZP (gz_oflag md ce ex nb) = false).
  - eapply ospec_post.
    + apply (ok_sys_open_neg X GZIO_NAME (gz_oflag md ce ex nb) _ s1 h_gzp_ok).
      * rewrite EL. apply mo_word_ok. exact Hmd.
      * rewrite EL. exact Hg.
      * exact Hfds.
    + intros v s mo H. rewrite EL in H. exact H.
  - intros v. apply ospec_pointwise. intros s mo Hv. cbv beta in Hv.
    eapply ospec_bind; [apply ospec_true|]. intros u. apply ospec_ret. intros s' mo' _ [e He].
    apply Hv. destruct (sys_failed v) eqn:Hf; [|discriminate He].
    unfold sys_failed in Hf. apply andb_true_iff in Hf as [_ Hf]. apply Z.ltb_lt in Hf. exact Hf.
Qed.

(** gz_open's open on the harness's name, from lps's starting fd table: fd 3 and the ghost [open_ghost] where
    [open_okb] holds, an errno where it does not. *)
Lemma ok_c_open : forall X md ce ex nb s1,
  md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND -> gs_fds s1 = md_fds0 ->
  (forall d, fs_lookup (gs_fs s1) GZP = Some d -> d = []) ->
  ospec ns (fun s mo => s = s1 /\ own_g X s mo) (c_open gops GZIO_NAME (gz_oflag md ce ex nb) 438)
    (fun r s _ => (r = inl 3 /\ open_okb s1 GZP (gz_oflag md ce ex nb) = true
                   /\ s = open_ghost GZP (gz_oflag md ce ex nb) 3 s1)
                  \/ ((exists e, r = inr e) /\ open_okb s1 GZP (gz_oflag md ce ex nb) = false)).
Proof.
  intros X md ce ex nb s1 Hmd Hfds Hemp.
  assert (Hg : open_guard s1 GZP (gz_oflag md ce ex nb) = false)
    by (apply mo_guard; [rewrite Hfds; apply h_names0| exact Hemp]).
  assert (Ha : 3 <= bv_unsigned (alloc_fd (gs_fds s1)) <= 4096)
    by (rewrite Hfds, h_alloc0; change (bv_unsigned (wz 3)) with 3; lia).
  eapply ospec_post.
  - apply ospec_conj.
    + apply (ospec_of_mspec ns); [exact ns_sub|].
      exact (mo_c_open strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
               X GZIO_NAME md ce ex nb s1 Hmd h_gzp_ok Hg Ha).
    + exact (ok_c_open_neg X md ce ex nb s1 Hmd Hg Hfds).
  - intros r s mo [(_ & [(Er & Hok & _ & Es) | (He & _)]) Hneg].
    + left. rewrite Hfds, h_alloc0 in Er, Es. split; [exact Er|]. split; [exact Hok| exact Es].
    + right. split; [exact He| exact (Hneg He)].
Qed.

(** gz_open's lseek(fd, 0, SEEK_CUR) on the fresh read fd of an empty file answers 0 (read off the ghost). *)
Lemma ok_lseek_cur0 : forall s0 fd p, fd_rangeb fd = true -> gfd s0 fd = Some (FdFile p (wz 0)) ->
  fs_lookup (gs_fs s0) p = Some [] ->
  ospec ns (fun s _ => s = s0) (c_lseek gops fd 0 SEEK_CUR) (fun r _ _ => r = inl 0).
Proof.
  intros s0 fd p Hr Hl Hfs. unfold c_lseek. gzr.
  eapply ospec_bind with (Q1 := fun v _ _ => v = 0).
  - unfold g_sys_lseek. eapply ospec_bind; [apply ospec_get|]. intros s1. apply ospec_pointwise.
    intros s mo [E1 E2]. subst s. subst s1. rewrite Hr. cbn [negb].
    rewrite (ml_seek_ghost s0 fd (FdFile p (wz 0)) p (wz 0) [] SEEK_CUR 0 Hl eq_refl Hfs).
    replace (lseek_base (wz SEEK_CUR) (wz 0) (len_word [])) with (Some (wz 0)) by reflexivity.
    replace (lseek_dest (wz 0) (wz 0)) with (Some (wz 0)) by reflexivity.
    cbv beta iota zeta.
    replace (is_wfd s0 fd) with false by (unfold is_wfd; rewrite Hl; reflexivity). cbn [negb orb].
    eapply ospec_bind with (Q1 := fun v _ _ => v = 0).
    + apply ospec_sys. intros s' mo' rsp mo'' evs a _ _ Ha. rewrite (dec_exact_some _ _ _ Ha). reflexivity.
    + intros v. eapply ospec_bind with (Q1 := fun _ _ _ => v = 0); [apply ospec_put; intros s' mo' H; exact H|].
      intros u. apply ospec_ret. intros s' mo' H. exact H.
  - intros v. apply ospec_ret. intros s mo ->. reflexivity.
Qed.

(** The allocator never answers NULL: the new block joins the owned ones. *)
Lemma ok_malloc_k : forall Y n F FS, 0 <= n < 2 ^ 62 ->
  ospec ns (own_k Y F FS) (g_malloc n) (fun r s mo => exists p, r = Some p /\ own_k (fst p :: Y) F FS s mo).
Proof.
  intros Y n F FS Hn. eapply ospec_post.
  - apply ospec_conj; [apply (ospec_of_mspec ns); [exact ns_sub| apply g_malloc_spec_k; lia]|].
    eapply ospec_pre; [exact (U_MALLOC n Hn)| intros s mo _; exact I].
  - intros [p|] s mo [H1 H2]; [| exfalso; apply H2; reflexivity]. exists p. split; [reflexivity| exact H1].
Qed.

Lemma ok_bind_ret : forall {A B} (a : A) (f : A -> Monad.M GSt B) (P : GSt -> Model -> Prop) Q,
  ospec ns P (f a) Q -> ospec ns P (mbind (mret a) f) Q.
Proof.
  intros A B a f P Q H. eapply ospec_bind with (Q1 := fun x s mo => x = a /\ P s mo).
  - apply ospec_ret. intros s mo HP. split; [reflexivity| exact HP].
  - intros x. apply ospec_pointwise. intros s mo [-> HP]. eapply ospec_pre; [exact H|]. intros s' mo' [-> ->]. exact HP.
Qed.

Lemma ok_then_none : forall {A B} (m : Monad.M GSt A) (P : GSt -> Model -> Prop) (Q : option B -> GSt -> Model -> Prop),
  (forall s mo, Q None s mo) -> ospec ns P (mbind m (fun _ => mret None)) Q.
Proof.
  intros A B m P Q H. eapply ospec_bind; [apply ospec_true|]. intros a. apply ospec_ret. intros s mo _. apply H.
Qed.

(** gz_reset and the return, on a handle whose control fields are the fresh ones. *)
Lemma ok_reset_ret : forall (g : G) pm (P : GSt -> Model -> Prop), alpha g = cs_junk 0 (a_fresh pm) ->
  ospec ns P (mbind (gz_reset gops g) (fun g3 => mret (Some g3)))
    (fun r _ _ => option_map alpha r = Some (a_fresh pm) /\ (forall g', r = Some g' -> g_again g' = 0)).
Proof.
  intros g pm P Ag. eapply ospec_bind; [apply pspec_ospec; eapply ok_reset; eassumption|].
  intros g3. apply ospec_ret. intros s mo [A3 G3]. cbv beta. cbn [option_map].
  split; [rewrite A3, Ag, u_reset_fresh; reflexivity| intros g' E; injection E as <-; exact G3].
Qed.

(** gzopen(name, mode) right after the sealed mkstemp: the handle's control fields, or NULL, are [gzopen_abs]'s;
    1.4: the handle's [again] is 0 (gz_reset clears it), which (A1)'s rows take. *)
Theorem ok_gzopen : forall X mode s0,
  gs_fds s0 = md_fds0 ->
  (fs_under (gs_fs s0) GZP = true -> fs_lookup (gs_fs s0) GZP = None) ->
  (fs_under (gs_fs s0) GZP = false -> fs_lookup (gs_fs s0) GZP = Some []) ->
  ospec ns (fun s mo => s = s0 /\ own_g X s mo) (gzopen gops GZIO_NAME mode)
    (fun r _ _ => option_map alpha r = gzopen_abs (fs_under (gs_fs s0) GZP) mode
                  /\ (forall g, r = Some g -> g_again g = 0)).
Proof.
  intros X mode s0 Hfds Hu1 Hu0.
  assert (Hemp : forall d, fs_lookup (gs_fs s0) GZP = Some d -> d = []).
  { intros d. destruct (fs_under (gs_fs s0) GZP) eqn:U; [rewrite (Hu1 eq_refl)| rewrite (Hu0 eq_refl)];
      intros E; [discriminate E| injection E as <-; reflexivity]. }
  unfold gzopen, gz_open. gzr.
  (* the state *)
  eapply ospec_bind with (Q1 := fun sp s mo => exists p, sp = Some p /\ own_k (fst p :: X) (gs_fds s0) (gs_fs s0) s mo).
  { eapply ospec_pre; [apply ok_malloc_k; unfold GZ_STATE_SIZE; lia|].
    intros s mo [-> Ho]. exact (own_k_intro _ _ _ Ho). }
  intros sp. apply ospec_pointwise. intros s1 mo1 (p & -> & Hk1). cbv beta iota.
  (* the mode *)
  destruct (parse_mode mode mode0) as [pm|] eqn:Epm.
  2:{ apply ok_then_none. intros s mo. cbv beta. cbn [option_map]. unfold gzopen_abs. rewrite Epm.
      split; [destruct (fs_under (gs_fs s0) GZP); reflexivity| intros g E; discriminate E]. }
  pose proof (mo_parse mode mode0 pm mo_mode0 Epm) as Hpm.
  destruct pm as [md lv st dr ce ex nb]. destruct Hpm as (Hm & Hl & Hs & Hd).
  cbn [pm_mode pm_level pm_strategy pm_direct pm_cloexec pm_excl pm_nonblock] in *.
  destruct Hm as [-> | [-> | [-> | ->]]]; destruct Hd as [-> | [-> | ->]]; zr.
  (* NULL: no mode; 1.4 (O4): reading with 'T', writing or appending with 'G' *)
  1-3, 6, 7, 10: apply ok_then_none; intros s mo; cbv beta; cbn [option_map]; unfold gzopen_abs; rewrite Epm;
        (split; [destruct (fs_under (gs_fs s0) GZP); reflexivity| intros g E; discriminate E]).
  (* READ (direct -1 or 0), WRITE and APPEND (direct 0 or 1): the path, the open *)
  all: eapply ospec_bind;
         [eapply ospec_pre;
            [apply (ok_malloc_k (fst p :: X) _ (gs_fds s0) (gs_fs s0)); pose proof h_gzn_len as Hz; unfold zlen in *; lia
            | intros s mo [-> ->]; exact Hk1]|].
  all: intros sq; apply ospec_pointwise; intros s2 mo2 (q & -> & Ho2 & Ef2 & Efs2); cbv beta iota.
  all: assert (Hu1' : fs_under (gs_fs s2) GZP = true -> fs_lookup (gs_fs s2) GZP = None) by (rewrite Efs2; exact Hu1).
  all: assert (Hu0' : fs_under (gs_fs s2) GZP = false -> fs_lookup (gs_fs s2) GZP = Some []) by (rewrite Efs2; exact Hu0).
  all: eapply ospec_bind;
         [eapply ospec_pre;
            [apply (ok_c_open (fst q :: fst p :: X) _ ce ex nb s2);
               [ first [left; reflexivity| right; left; reflexivity| right; right; reflexivity]
               | rewrite Ef2; exact Hfds
               | rewrite Efs2; exact Hemp ]
            | intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  all: intros rfd; apply ospec_pointwise; intros s3 mo3 [(-> & Hok & Es3) | ((e & ->) & Hok)]; cbv beta iota zeta.
  (* the open failed: both blocks freed, NULL *)
  2, 4, 6, 8, 10, 12: eapply ospec_bind; [apply ospec_true|]; intros u; apply ok_then_none; intros s mo; cbv beta;
           cbn [option_map]; (split; [| intros g E; discriminate E]); rewrite <- Efs2; symmetry; eapply ok_abs_fail;
           [ exact Epm
           | live_tac
           | exact Hu0'
           | exact Hok ].
  (* the six live branches, in order: read -1 / 0, write 0 / 1, append 0 / 1 *)
  - (* READ: the start offset, 0 *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb GZP (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    assert (Hfs2 : fs_lookup (gs_fs s2) GZP = Some []).
    { rewrite Hokb in Hok. destruct (fs_lookup (gs_fs s2) GZP) as [d|] eqn:El; [|discriminate Hok].
      rewrite Efs2 in El. rewrite (Hemp d El). reflexivity. }
    subst s3.
    assert (HgE : gfd (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2) 3 = Some (FdFile GZP (wz 0))).
    { unfold gfd, open_ghost. cbn [gs_fds set_ghost]. rewrite GzGhost.fd_lookup_insert, GzGhost.bv_eqb_refl64, Hent.
      reflexivity. }
    assert (Hfs3 : fs_lookup (gs_fs (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2)) GZP = Some []).
    { unfold open_ghost. cbn [gs_fs set_ghost]. rewrite Hofs. exact Hfs2. }
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g2 _ _ => alpha g2 = cs_junk 0 (a_fresh pm0)) end.
    { eapply ospec_bind;
        [eapply ospec_pre; [exact (ok_lseek_cur0 _ 3 GZP eq_refl HgE Hfs3)| intros s mo [E _]; exact E]|].
      intros r. apply ospec_pointwise. intros s mo Er. cbv beta in Er. subst r. cbv beta iota.
      apply ospec_ret. intros s' mo' _. reflexivity. }
    intros g2. apply ospec_pointwise. intros s mo A2. cbv beta in A2.
    eapply ospec_post; [apply (ok_reset_ret g2 _ _ A2)|].
    intros r s' mo' [Hr Hg]. cbv beta in Hr |- *. split; [|exact Hg]. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_READ lv st _ ce ex nb Epm ltac:(live_tac) Hu1' Hu0' Hok).
  - (* READ: the start offset, 0 *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb GZP (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    assert (Hfs2 : fs_lookup (gs_fs s2) GZP = Some []).
    { rewrite Hokb in Hok. destruct (fs_lookup (gs_fs s2) GZP) as [d|] eqn:El; [|discriminate Hok].
      rewrite Efs2 in El. rewrite (Hemp d El). reflexivity. }
    subst s3.
    assert (HgE : gfd (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2) 3 = Some (FdFile GZP (wz 0))).
    { unfold gfd, open_ghost. cbn [gs_fds set_ghost]. rewrite GzGhost.fd_lookup_insert, GzGhost.bv_eqb_refl64, Hent.
      reflexivity. }
    assert (Hfs3 : fs_lookup (gs_fs (open_ghost GZP (gz_oflag GZ_READ ce ex nb) 3 s2)) GZP = Some []).
    { unfold open_ghost. cbn [gs_fs set_ghost]. rewrite Hofs. exact Hfs2. }
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g2 _ _ => alpha g2 = cs_junk 0 (a_fresh pm0)) end.
    { eapply ospec_bind;
        [eapply ospec_pre; [exact (ok_lseek_cur0 _ 3 GZP eq_refl HgE Hfs3)| intros s mo [E _]; exact E]|].
      intros r. apply ospec_pointwise. intros s mo Er. cbv beta in Er. subst r. cbv beta iota.
      apply ospec_ret. intros s' mo' _. reflexivity. }
    intros g2. apply ospec_pointwise. intros s mo A2. cbv beta in A2.
    eapply ospec_post; [apply (ok_reset_ret g2 _ _ A2)|].
    intros r s' mo' [Hr Hg]. cbv beta in Hr |- *. split; [|exact Hg]. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_READ lv st _ ce ex nb Epm ltac:(live_tac) Hu1' Hu0' Hok).
  - (* WRITE *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr. apply ok_bind_ret. cbv beta.
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_post; [apply (ok_reset_ret _ pm0); reflexivity|] end.
    intros r s' mo' [Hr Hg]. cbv beta in Hr |- *. split; [|exact Hg]. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_WRITE lv st _ ce ex nb Epm ltac:(live_tac) Hu1' Hu0' Hok).
  - (* WRITE *)
    apply ok_bind_ret. cbv beta. cbn [g_mode]. zr. apply ok_bind_ret. cbv beta.
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_post; [apply (ok_reset_ret _ pm0); reflexivity|] end.
    intros r s' mo' [Hr Hg]. cbv beta in Hr |- *. split; [|exact Hg]. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_WRITE lv st _ ce ex nb Epm ltac:(live_tac) Hu1' Hu0' Hok).
  - (* APPEND: lseek(fd, 0, SEEK_END), then the handle writes *)
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g1 _ _ => alpha g1 = cs_junk 0 (a_fresh pm0) /\ g_mode g1 = GZ_WRITE) end.
    { eapply ospec_bind; [apply ospec_true|]. intros u. apply ospec_ret. intros s mo _. split; reflexivity. }
    intros g1. apply ospec_pointwise. intros s mo [A1 M1]. cbv beta. rewrite M1. zr. apply ok_bind_ret. cbv beta.
    eapply ospec_post; [apply (ok_reset_ret g1 _ _ A1)|].
    intros r s' mo' [Hr Hg]. cbv beta in Hr |- *. split; [|exact Hg]. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_APPEND lv st _ ce ex nb Epm ltac:(live_tac) Hu1' Hu0' Hok).
  - (* APPEND: lseek(fd, 0, SEEK_END), then the handle writes *)
    match type of Epm with _ = Some ?pm0 =>
      eapply ospec_bind with (Q1 := fun g1 _ _ => alpha g1 = cs_junk 0 (a_fresh pm0) /\ g_mode g1 = GZ_WRITE) end.
    { eapply ospec_bind; [apply ospec_true|]. intros u. apply ospec_ret. intros s mo _. split; reflexivity. }
    intros g1. apply ospec_pointwise. intros s mo [A1 M1]. cbv beta. rewrite M1. zr. apply ok_bind_ret. cbv beta.
    eapply ospec_post; [apply (ok_reset_ret g1 _ _ A1)|].
    intros r s' mo' [Hr Hg]. cbv beta in Hr |- *. split; [|exact Hg]. rewrite Hr. symmetry. rewrite <- Efs2.
    exact (ok_abs_ok s2 mode GZ_APPEND lv st _ ce ex nb Epm ltac:(live_tac) Hu1' Hu0' Hok).
Qed.

End Open.
