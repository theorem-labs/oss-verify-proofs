(** * MgH.MgGzopenRd —        's gzopen-at-W fact (GzInst/GzOpenRdW.v, k1b3-twin 09:09Z) at the minigzip ops
      [gzopsMg] (       , 2026-11-03, minigzip S2: file_uncompress's gzopen(OUT_NAME, "rb") feeds gz_uncompress,
      whose contract takes [rd_okG rd_file]).

           's text with [gzopsMg] read as [gzopsMg]: the two records differ only in open, which is
    [g_sys_openW (sealZ path)] here, and [open_rdW] holds for every path.  The names that mention the ops end in Mg.
    New: [tleaves_tleaf] / [mleaves_tleaf] (a leaves' fact at one leaf) and [gzopen_rd_leafMg] (the fact at the
    leaf [implM_reach] gives). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec ITree Nodes Frame Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITreeLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog MLeaves.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnvW GzBridgesOW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* A leaves' fact in a call contract's result relation (generic)             *)
(* ------------------------------------------------------------------------- *)

Section CC.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Lemma gz_post_and : forall {A} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K (O' : A -> list (ptr * Z))
    (R : A -> St -> mem -> word -> Prop) (P : A -> St -> Prop) r s' ms',
  gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' -> P r s' ->
  gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O'
    (fun r0 s0' m0 a0 => R r0 s0' m0 a0 /\ P r0 s0') r s' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R P r s' ms' H HP.
  destruct H as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & H).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  destruct H as (E & H1 & H2 & H3 & H4 & H5).
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5| exact HP].
Qed.

(** A call contract gains a fact of every leaf of its action in its result relation. *)
Lemma cc_leaves : forall {A} pc stk O (act : @M St A) X K O' pre R (P : A -> St -> Prop),
  (forall s, mleaves P act s) ->
  call_contract segs env frame pc stk O act X K O' pre R ->
  call_contract segs env frame pc stk O act X K O' pre (fun r s' m' a0' => R r s' m' a0' /\ P r s').
Proof.
  intros A pc stk O act X K O' pre R P HL H.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo H1 H2 H3 H4 H5.
  eapply implM_mono;
    [exact (implM_leaves segs act s P _ _ (HL s)
              (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F fc m c s lo H1 H2 H3 H4 H5))|].
  intros r s' ms' [HQ HP]. exact (gz_post_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R P r s' ms' HQ HP).
Qed.

(** The same for a call contract with its residue ([GzContractsRs.call_contract_rs]). *)
Lemma ccrs_leaves : forall {A} pc stk O (act : @M St A) X K O' pre R Rs (P : A -> St -> Prop),
  (forall s, mleaves P act s) ->
  call_contract_rs segs env frame pc stk O act X K O' pre R Rs ->
  call_contract_rs segs env frame pc stk O act X K O' pre (fun r s' m' a0' => R r s' m' a0' /\ P r s') Rs.
Proof.
  intros A pc stk O act X K O' pre R Rs P HL H.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo H1 H2 H3 H4 H5.
  eapply implM_mono;
    [exact (implM_leaves segs act s P _ _ (HL s)
              (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F fc m c s lo H1 H2 H3 H4 H5))|].
  intros r s' ms' [[HQ HRs] HP]. split; [| exact HRs].
  exact (gz_post_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R P r s' ms' HQ HP).
Qed.

End CC.

(** A leaves' fact at one leaf. *)
Lemma tleaves_tleaf : forall {R} (P : R -> Prop) (t : itree node R) (r : R), tleaves node P t -> tleaf t r -> P r.
Proof.
  intros R P t r. induction t as [r0|n k IH|k IH]; cbn; intros H L.
  - subst r0. exact H.
  - destruct L as [rsp L]. exact (IH rsp (H rsp) L).
  - destruct L as [bs L]. exact (IH bs (H bs) L).
Qed.

Lemma mleaves_tleaf : forall {St A} (P : A -> St -> Prop) (c : @M St A) (s : St) (a : A) (s' : St),
  mleaves P c s -> tleaf (c s) (Ok (a, s')) -> P a s'.
Proof. intros St A P c s a s' H L. exact (tleaves_tleaf _ _ _ H L). Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* The ghost through gz_open's steps                                         *)
(* ------------------------------------------------------------------------- *)

(** The ghost (fd table and file system) as it was. *)
Definition GE (s0 s : GSt) : Prop := gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0.

Lemma rd_file_GE : forall s s' fd, GE s s' -> rd_file s fd -> rd_file s' fd.
Proof. intros s s' fd [Ef Es] H p off E. unfold gfd in E. rewrite Ef in E. rewrite Es. exact (H p off E). Qed.

Lemma mleaves_True : forall {A} (c : M GSt A) s, mleaves (fun _ _ => True) c s.
Proof.
  intros A c s. unfold mleaves. generalize (c s) as t. intros t.
  induction t as [r|n k IH|k IH]; cbn; [destruct r; exact I| exact IH| exact IH].
Qed.

(** A submission-5 action run on [gs_p] leaves the ghost alone. *)
Lemma lift_GE : forall {A} (c : M PState A) s, mleaves (fun _ s' => GE s s') (lift c) s.
Proof.
  intros A c s. unfold mleaves, lift, ebind. generalize (c (gs_p s)) as t. intros t.
  induction t as [r|n k IH|k IH]; cbn; [| exact IH| exact IH].
  destruct r as [|[a p]]; cbn; [exact I| split; reflexivity].
Qed.

Lemma free_GE : forall o s, mleaves (fun _ s' => GE s s') (g_free o) s.
Proof.
  intros [p|] s; unfold g_free; [apply lift_GE|]. apply mleaves_ret. split; reflexivity.
Qed.

Section Ops.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation opsMg := (gzopsMg strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                               i_end).
Local Notation G := (gzst gptr DS IS).

(** gz_error with no message keeps the handle's fd and mode and the ghost. *)
Lemma gz_error_keep : forall (g : G) err s,
  mleaves (fun g' s' => g_fd g' = g_fd g /\ g_mode g' = g_mode g /\ GE s s') (gz_error opsMg g err None) s.
Proof.
  intros g err s. unfold gz_error. cbn [gbind gret gfree gzopsMg].
  eapply mleaves_bind with (P1 := fun g1 s1 => g_fd g1 = g_fd g /\ g_mode g1 = g_mode g /\ GE s s1).
  - destruct (g_msg g) as [[p bs]|].
    + eapply mleaves_bind with (P1 := fun _ s1 => GE s s1).
      * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply free_GE| apply mleaves_ret; split; reflexivity].
      * intros u s1 G1. apply mleaves_ret. split; [reflexivity|]. split; [reflexivity| exact G1].
    + apply mleaves_ret. split; [reflexivity|]. split; [reflexivity| split; reflexivity].
  - intros g1 s1 (F1 & M1 & G1). apply mleaves_ret.
    destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); cbn; (split; [exact F1|]; split; [exact M1| exact G1]).
Qed.

(** gz_reset keeps the handle's fd and mode and the ghost. *)
Lemma gz_reset_keep : forall (g : G) s,
  mleaves (fun g' s' => g_fd g' = g_fd g /\ g_mode g' = g_mode g /\ GE s s') (gz_reset opsMg g) s.
Proof.
  intros g s. unfold gz_reset. cbn [gbind gret gzopsMg].
  eapply mleaves_bind; [apply gz_error_keep|].
  intros g4 s4 (F4 & M4 & G4). apply mleaves_ret. cbn in F4, M4 |- *.
  destruct (g_mode g =? GZ_READ); cbn in F4, M4; (split; [exact F4|]; split; [exact M4| exact G4]).
Qed.

(** lseek keeps every read fd's file ([seek_rd_keepW]). *)
Lemma lseek_rd : forall fd off whence s fd0, rd_file s fd0 ->
  mleaves (fun _ s' => rd_file s' fd0) (g_sys_lseekW fd off whence) s.
Proof.
  intros fd off whence s fd0 H. unfold g_sys_lseekW.
  eapply mleaves_bind with (P1 := fun s1 s' => s1 = s /\ s' = s); [apply mleaves_get; split; reflexivity|].
  intros s1 s' [-> ->]. destruct (negb (fd_rangeb fd)); [apply mleaves_unr|].
  destruct (seek_ghost s fd off whence) eqn:Esk;
    first [ apply mleaves_unr
          | apply mleaves_sys; intros; exact H
          | eapply mleaves_bind with (P1 := fun _ s2 => s2 = s); [apply mleaves_sys; intros; reflexivity|];
            intros v s2 ->;
            eapply mleaves_bind with (P1 := fun _ s3 => rd_file s3 fd0);
              [apply mleaves_put; exact (seek_rd_keepW _ _ _ _ _ _ Esk fd0 H)|];
            intros u s3 H3; apply mleaves_ret; exact H3 ].
Qed.

(** The open decoder: an errno (a failed result), or a fd on an open the ghost lets succeed. *)
Lemma dec_open_g_some : forall fds ok rsp v, dec_open_g fds ok rsp = Some v ->
  (v < 0 /\ sys_failed v = true) \/ (0 <= v /\ ok = true).
Proof.
  intros fds ok rsp v H. unfold dec_open_g in H.
  destruct (dec_rz fd_ok rsp) as [v0|] eqn:E; [| discriminate H].
  destruct (v0 <? 0) eqn:Hn.
  - injection H as <-. left. apply Z.ltb_lt in Hn. split; [exact Hn|].
    destruct (dec_rz_Some fd_ok rsp v0 E) as [(e & _ & -> & He)| (_ & _ & Hv)]; [| lia].
    unfold sys_failed. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
  - destruct (ok && (v0 =? bv_unsigned (alloc_fd fds))
              && match fd_lookup fds (alloc_fd fds) with None => true | Some _ => false end) eqn:Eo;
      [| discriminate H].
    injection H as <-. right. apply Z.ltb_ge in Hn. split; [exact Hn|].
    apply andb_true_iff in Eo as [Eo _]. apply andb_true_iff in Eo as [Eo _]. exact Eo.
Qed.

(** A read open (no access, create or truncate bit): a fd it returns names a file the state holds; a negative
    result is an errno. *)
Lemma open_rdW : forall path fl md s, open_word (Z.lor fl O_LARGEFILE) = 0 ->
  mleaves (fun v s' => (0 <= v -> rd_file s' v) /\ (v < 0 -> sys_failed v = true)) (g_sys_openW path fl md) s.
Proof.
  intros path fl md s Hw. unfold g_sys_openW.
  eapply mleaves_bind with (P1 := fun s1 s' => s1 = s /\ s' = s); [apply mleaves_get; split; reflexivity|].
  intros s1 s' [-> ->]. cbv zeta. destruct (open_guardW s (bytes_of path) (Z.lor fl O_LARGEFILE)); [apply mleaves_unr|].
  eapply mleaves_bind with
    (P1 := fun v s2 => s2 = s /\ (0 <= v -> open_okb s (bytes_of path) (Z.lor fl O_LARGEFILE) = true)
                       /\ (v < 0 -> sys_failed v = true)).
  { apply mleaves_sys. intros rsp v E. split; [reflexivity|].
    destruct (dec_open_g_some _ _ rsp v E) as [(Hn & Hf)|(Hv & Ok)].
    - split; [intros Hv; lia| intros _; exact Hf].
    - split; [intros _; exact Ok| intros Hn; lia]. }
  intros v s2 (-> & Hok & Hneg). destruct (0 <=? v) eqn:Hv.
  - apply Z.leb_le in Hv. specialize (Hok Hv).
    eapply mleaves_bind with (P1 := fun _ s3 => s3 = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s);
      [apply mleaves_upd; reflexivity|].
    intros u s3 ->. apply mleaves_ret. split; [| intros Hn; lia]. intros _.
    (*        m23 (#2049, MReadG p6g3): [rd_file] holds of every fd (an inode always has bytes) *)
    intros p off E. reflexivity.
  - apply Z.leb_gt in Hv. apply mleaves_ret. split; [intros Hv'; lia| exact Hneg].
Qed.

(** musl's open on a read flag word: a fd it returns names a held file. *)
Lemma copen_rdMg : forall path fl md s, open_word (Z.lor fl O_LARGEFILE) = 0 ->
  mleaves (fun rfd s' => forall fd', rfd = inl fd' -> rd_file s' fd') (c_open opsMg path fl md) s.
Proof.
  intros path fl md s Hw. unfold c_open. cbn [gbind gret gsys_open gsys_fcntl gzopsMg].
  eapply mleaves_bind; [apply (open_rdW _ fl _ s Hw)|]. intros r s1 [H1 H1n].
  eapply mleaves_bind with (P1 := fun _ s2 => s2 = s1).
  - destruct ((0 <=? r) && negb (Z.land fl O_CLOEXEC =? 0)).
    + eapply mleaves_bind with (P1 := fun _ s2 => s2 = s1).
      * unfold g_sys_fcntl. destruct ((F_SETFD =? F_SETFD) && fd_rangeb r);
          [apply mleaves_sys; intros; reflexivity| apply mleaves_unr].
      * intros u s2 ->. apply mleaves_ret. reflexivity.
    + apply mleaves_ret. reflexivity.
  - intros u s2 ->. apply mleaves_ret. intros fd' E.
    destruct (sys_failed r) eqn:Ef; [discriminate E|]. injection E as <-.
    destruct (Z_le_gt_dec 0 r) as [Hr|Hr]; [exact (H1 Hr)|].
    pose proof (H1n ltac:(lia)) as X. congruence.
Qed.

(** gz_open's read open: no access, create or truncate bit, with or without O_CLOEXEC / O_EXCL. *)
Lemma gz_oflag_read_word : forall cl ex nb, open_word (Z.lor (gz_oflag GZ_READ cl ex nb) O_LARGEFILE) = 0.
Proof. intros [|] [|] [|]; vm_compute; reflexivity. Qed.  (* 1.4: nb = mode N (O_NONBLOCK) *)

(** THE FACT: every leaf of gzopen at GzStW has [rd_okG] (a read handle's fd on a held file). *)
Theorem gzopen_rdMg : forall path mode s, mleaves (fun r s' => rd_okG rd_file r s') (gzopen opsMg path mode) s.
Proof.
  intros path mode s. unfold gzopen, gz_open. cbn [gbind gret gmalloc gfree gzopsMg].
  assert (NONE : forall (m : M GSt unit) s', mleaves (fun (r : option G) s'' => rd_okG rd_file r s'') (mbind m (fun _ => mret (@None G))) s').
  { intros m s'. eapply mleaves_bind; [apply mleaves_True|]. intros u s'' _. apply mleaves_ret. intros g E; discriminate E. }
  eapply mleaves_bind; [apply mleaves_True|]. intros sp s1 _.
  destruct sp as [p|]; [| apply mleaves_ret; intros g E; discriminate E].
  destruct (parse_mode mode mode0) as [pm|]; [| apply NONE].
  destruct (pm_mode pm =? GZ_NONE); [apply NONE|].
  (* 1.4 (O4): two refused mode pairs: reading with 'T', writing with 'G' *)
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)); [apply NONE|].
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)); [apply NONE|].
  cbv zeta.
  eapply mleaves_bind; [apply mleaves_True|]. intros pp s2 _.
  destruct pp as [q|]; [| apply NONE].
  change (-1 =? -1) with true. cbv iota.  (* 1.4: gz_open tests fd == -1 *)
  destruct (pm_mode pm =? GZ_READ) eqn:ER.
  - (* a read handle *)
    apply Z.eqb_eq in ER.
    eapply mleaves_bind; [apply copen_rdMg; rewrite ER; apply gz_oflag_read_word|].
    intros rfd s3 H3. destruct rfd as [fd'|e].
    2: { eapply mleaves_bind; [apply mleaves_True|]. intros u s4 _. apply NONE. }
    specialize (H3 fd' eq_refl). rewrite ER.
    change (GZ_READ =? GZ_APPEND) with false. cbv iota.
    eapply mleaves_bind with (P1 := fun g1 s4 => g_fd g1 = fd' /\ g_mode g1 = GZ_READ /\ s4 = s3);
      [apply mleaves_ret; split; [reflexivity| split; reflexivity]|].
    intros g1 s4 (F1 & M1 & ->). rewrite M1, Z.eqb_refl.
    eapply mleaves_bind with (P1 := fun g2 s5 => g_fd g2 = fd' /\ g_mode g2 = GZ_READ /\ rd_file s5 fd').
    + eapply mleaves_bind with (P1 := fun _ s5 => rd_file s5 fd').
      * unfold c_lseek. cbn [gbind gret gsys_lseek gzopsMg].
        eapply mleaves_bind with (P1 := fun _ s5 => rd_file s5 fd'); [apply lseek_rd; exact H3|].
        intros v s5 H5. apply mleaves_ret. exact H5.
      * intros r s5 H5. apply mleaves_ret. cbn [set_start g_fd g_mode]. split; [exact F1|]. split; [exact M1| exact H5].
    + intros g2 s5 (F2 & M2 & H5). eapply mleaves_bind; [apply gz_reset_keep|].
      intros g3 s6 (F6 & M6 & G6). apply mleaves_ret. intros g E Hm. injection E as <-.
      rewrite F6, F2. exact (rd_file_GE s5 s6 fd' G6 H5).
  - (* a write or append handle: no read fd *)
    eapply mleaves_bind; [apply mleaves_True|]. intros rfd s3 _. destruct rfd as [fd'|e].
    2: { eapply mleaves_bind; [apply mleaves_True|]. intros u s4 _. apply NONE. }
    eapply mleaves_bind with (P1 := fun g1 _ => g_mode g1 <> GZ_READ).
    + destruct (pm_mode pm =? GZ_APPEND).
      * eapply mleaves_bind; [apply mleaves_True|]. intros r s4 _. apply mleaves_ret.
        cbn [set_mode g_mode]. unfold GZ_WRITE, GZ_READ. lia.
      * apply mleaves_ret. cbn [g_mode]. apply Z.eqb_neq in ER. exact ER.
    + intros g1 s4 Hm1. replace (g_mode g1 =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm1).
      eapply mleaves_bind with (P1 := fun g2 _ => g_mode g2 = g_mode g1); [apply mleaves_ret; reflexivity|].
      intros g2 s5 E2. eapply mleaves_bind; [apply gz_reset_keep|]. intros g3 s6 (_ & M6 & _).
      apply mleaves_ret. intros g E Hm. injection E as <-. exfalso. apply Hm1. rewrite <- E2, <- M6. exact Hm.
Qed.

(** Any refinement of gzopen at GzStW: its post gains [rd_okG]. *)
Corollary gzopen_rd_implMg : forall segs path mode s Q ms,
  implM segs (gzopen opsMg path mode) s Q ms ->
  implM segs (gzopen opsMg path mode) s (fun r s' ms' => Q r s' ms' /\ rd_okG rd_file r s') ms.
Proof. intros segs path mode s Q ms H. exact (implM_leaves segs _ s _ Q ms (gzopen_rdMg path mode s) H). Qed.

(**        's GzInst/GzOblGRW [gz_reset_inR] / [gzopen_inRW] (k1b3-twin) at gzopsMg: gz_reset leaves [in]
    alone, and the handle gzopen returns has an empty [in]. *)
Lemma gz_reset_inMg : forall (g : G) s, mleaves (fun g' _ => g_in g' = g_in g) (gz_reset opsMg g) s.
Proof.
  intros g s. unfold gz_reset, gz_error. cbn [gbind gret gfree gzopsMg].
  eapply mleaves_bind with (P1 := fun g4 _ => g_in g4 = g_in g).
  - eapply mleaves_bind with (P1 := fun g1 _ => g_in g1 = g_in g).
    + destruct (g_msg _) as [[p bs]|].
      * eapply mleaves_bind; [apply mleaves_True|]. intros u s1 _. apply mleaves_ret.
        (* 1.4: gz_reset's mode test reads the handle after set_past too *)
        match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
      * apply mleaves_ret. match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
    + intros g1 s1 E1. apply mleaves_ret. destruct ((Z_OK =? Z_OK) || (Z_OK =? Z_BUF_ERROR)); cbn; exact E1.
  - intros g4 s4 E4. apply mleaves_ret. cbn. exact E4.
Qed.

Theorem gzopen_inMg : forall path mode s,
  mleaves (fun (r : option G) _ => forall g, r = Some g -> b_data (g_in g) = []) (gzopen opsMg path mode) s.
Proof.
  intros path mode s. unfold gzopen, gz_open. cbn [gbind gret gmalloc gfree gzopsMg].
  assert (NONE : forall (m : M GSt unit) s',
            mleaves (fun (r : option G) _ => forall g, r = Some g -> b_data (g_in g) = []) (mbind m (fun _ => mret (@None G))) s').
  { intros m s'. eapply mleaves_bind; [apply mleaves_True|]. intros u s'' _. apply mleaves_ret. intros g E; discriminate E. }
  eapply mleaves_bind; [apply mleaves_True|]. intros sp s1 _.
  destruct sp as [p|]; [| apply mleaves_ret; intros g E; discriminate E].
  destruct (parse_mode mode mode0) as [pm|]; [| apply NONE].
  destruct (pm_mode pm =? GZ_NONE); [apply NONE|].
  (* 1.4 (O4): two refused mode pairs: reading with 'T', writing with 'G' *)
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)); [apply NONE|].
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)); [apply NONE|].
  cbv zeta.
  eapply mleaves_bind; [apply mleaves_True|]. intros pp s2 _.
  destruct pp as [q|]; [| apply NONE].
  eapply mleaves_bind; [apply mleaves_True|]. intros rfd s3 _. destruct rfd as [fd'|e].
  2: { eapply mleaves_bind; [apply mleaves_True|]. intros u s4 _. apply NONE. }
  eapply mleaves_bind with (P1 := fun (g1 : G) _ => b_data (g_in g1) = []).
  - destruct (pm_mode pm =? GZ_APPEND).
    + eapply mleaves_bind; [apply mleaves_True|]. intros r s4 _. apply mleaves_ret. reflexivity.
    + apply mleaves_ret. reflexivity.
  - intros g1 s4 E1.
    eapply mleaves_bind with (P1 := fun (g2 : G) _ => b_data (g_in g2) = []).
    + destruct (g_mode g1 =? GZ_READ).
      * eapply mleaves_bind; [apply mleaves_True|]. intros r s5 _. apply mleaves_ret. cbn. exact E1.
      * apply mleaves_ret. exact E1.
    + intros g2 s5 E2. eapply mleaves_bind; [apply gz_reset_inMg|]. intros g3 s6 E3.
      apply mleaves_ret. intros g E. injection E as <-. rewrite E3. exact E2.
Qed.

Lemma gzopen_in_leafMg : forall path mode s r s',
  tleaf (gzopen opsMg path mode s) (Ok (r, s')) -> forall g, r = Some g -> b_data (g_in g) = [].
Proof. intros path mode s r s' L. exact (mleaves_tleaf _ _ _ _ _ (gzopen_inMg path mode s) L). Qed.

(** At the leaf [implM_reach] gives: the handle gzopen returned, when it reads, reads a held file. *)
Lemma gzopen_rd_leafMg : forall path mode s r s',
  tleaf (gzopen opsMg path mode s) (Ok (r, s')) -> rd_okG rd_file r s'.
Proof. intros path mode s r s' L. exact (mleaves_tleaf _ _ _ _ _ (gzopen_rdMg path mode s) L). Qed.

End Ops.

End WithCeiling.
