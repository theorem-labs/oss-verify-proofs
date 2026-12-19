(** * GzM.MDriver — the driver's part of the gz model side on GSt (owner pc-inflate)

    Submission 5's [Spec.ModelInv] proves its program model safe from its allocator invariant, which no file
    action changes.  On [GzSt.GSt] the model side's assertion [MOwn.own_g] also says that the ghost IS lps's fd
    table and file system, and the driver's [read_all] opens, reads and closes the input file with system calls
    the ghost does not follow.  So the driver is re-done here with three assertions:
    - [own_g X]: the ghost equals lps (what the harness's file actions need);
    - [own_rd X k p]: the same, but for read_all's fd [k] on the input file [p] (#2049: any entry a read-only
      open binds, [rd_ent], that the ghost lacks); its close gives [own_g] back;
    - [own_w X]: no file facts (after a failed read_all, which leaves its fd open, and after the harness).
    The stdio parts are [MStdio]'s lemmas at these assertions.  read_all leaves the ghost alone ([own_rdk],
    [MOwn.own_k]), so the harness gets the ghost the program started with: lps's starting fd table [md_fds0].
    The harness enters as the hypothesis [Hrun] ([own_g] at that table before, [own_w] after, both up to leaked
    blocks), at forced_only ([MSafeFO.mspec_fo]): under the full [nstep], mkstemp's open may answer an injected
    errno, and gzopen may then read-open a nonempty file (GzSt's open guard).  [prog_g_model_ok] is S5's
    [ModelInv.prog_model_ok] for [GzInst.GzProg.prog_g], at [nstep_fo]; it takes the harness's premise [fsinv] of
    the input file system (at the instance, GzSt's two named premises on the temp file's name).  read_all's input
    is bytes, which [Hrun] takes of the payload. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require StackLayout Vdso.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
(*          d1 (#2049): the driver's read-only open of argv[1] (a name with no slash) is safe given the two launch
   clauses, LEMMA HYPOTHESES ONLY (                       ): [WalkSafe.cwd_off_rootb], [WalkSafe.links_off_proc_sysb]. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe OpenSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MStdio MOwn MSafeFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* ------------------------------------------------------------------------- *)
(* lps's fd table                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma md_bv_eqb_refl : forall a : word, bv_eqb a a = true.
Proof. intros a. apply bv_eqb_eq. reflexivity. Qed.

Lemma md_remove_remove : forall fds k, fd_remove (fd_remove fds k) k = fd_remove fds k.
Proof.
  intros fds k. unfold fd_remove. induction fds as [|[k0 e0] r IH]; cbn [List.filter fst]; [reflexivity|].
  destruct (bv_eqb k0 k) eqn:E; cbn [negb]; [exact IH|]. cbn [List.filter fst]. rewrite E. cbn [negb]. f_equal. exact IH.
Qed.

Lemma md_insert_insert : forall fds k e e', fd_insert (fd_insert fds k e) k e' = fd_insert fds k e'.
Proof.
  intros fds k e e'. change (fd_insert (fd_insert fds k e) k e') with ((k, e') :: fd_remove ((k, e) :: fd_remove fds k) k).
  change (fd_insert fds k e') with ((k, e') :: fd_remove fds k). f_equal.
  unfold fd_remove at 1. cbn [List.filter fst]. rewrite md_bv_eqb_refl. cbn [negb].
  fold (fd_remove (fd_remove fds k) k). apply md_remove_remove.
Qed.

Lemma md_remove_absent : forall fds k, fd_lookup fds k = None -> fd_remove fds k = fds.
Proof.
  intros fds k. unfold fd_remove. induction fds as [|[k0 e0] r IH]; intros H; cbn [List.filter fst]; [reflexivity|].
  cbn [fd_lookup] in H. destruct (bv_eqb k0 k) eqn:E; [discriminate|]. cbn [negb]. f_equal. exact (IH H).
Qed.

Lemma md_remove_insert : forall fds k e, fd_lookup fds k = None -> fd_remove (fd_insert fds k e) k = fds.
Proof.
  intros fds k e H. change (fd_insert fds k e) with ((k, e) :: fd_remove fds k).
  unfold fd_remove at 1. cbn [List.filter fst]. rewrite md_bv_eqb_refl. cbn [negb].
  fold (fd_remove (fd_remove fds k) k). rewrite md_remove_remove. exact (md_remove_absent fds k H).
Qed.

(** S5's [ModelInv.diag_ok]. *)
Definition diag_ok (d : diag_msg) : Prop :=
  match d with
  | DUsage a | DCannotOpen a | DReadError a => zlength a < 2^32
  | _ => True
  end.

(** A diagnostic writes stderr only: it keeps any assertion. *)
Lemma s_diag_R : forall {St} (R : @assn St) d,
  diag_ok d -> mspec R (s_diag d) (fun _ => R).
Proof.
  intros St R d Hd. unfold s_diag. destruct d; cbn in Hd.
  all: try (apply stderr_fprintf_R; repeat constructor; unfold zlength in *; cbn; lia).
  all: apply stderr_fwrite_R; unfold zlength; cbn; lia.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The three assertions                                                      *)
(* ------------------------------------------------------------------------- *)

Definition gso (g : GSt) : stdout_st := ps_so (gs_p g).
Definition sso (so : stdout_st) (g : GSt) : GSt := set_p (set_so_ps so (gs_p g)) g.
Lemma gso_sso : forall v s, gso (sso v s) = v. Proof. reflexivity. Qed.

Lemma OWN_weaken : forall X (G G' : PState -> Model -> Prop) p mo,
  (G p mo -> G' p mo) -> OWN X G p mo -> OWN X G' p mo.
Proof. intros X G G' p mo HG [H1 [H2 H3]]. split; [exact H1|]. split; [exact H2| exact (HG H3)]. Qed.

(** gz-st (move297): KL's appended field [kl_v] (               sem727, finding 1: [Spec.KInv.KLV]) reads the
    kernel build too ([vdso_reserved (m_kernel mo)]), so the node keeps the vm maps AND the kernel build, one
    equation of pairs (every caller's [reflexivity] still proves it; the r30q2rw premise was the vm maps alone). *)
Lemma md_KL_fds : forall L pbrk mo mo',
  KL L pbrk mo -> (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo) -> minv mo' -> m_halted mo' = None ->
  KL L pbrk mo'.
Proof.
  intros L pbrk mo mo' K Hvk Hmi Hh. injection Hvk as Hvm Hk. destruct K.
  constructor; try (rewrite Hvm); auto. eapply KLV_vm; eassumption.
Qed.

(** OWN after a node that keeps the vm maps and the kernel build, with any frame predicate shown at the new
    model. *)
Lemma OWN_after_node : forall X G G' p mo n rsp mo' evs,
  OWN X G p mo -> nstep n mo rsp mo' evs -> nsafe n mo -> (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo) ->
  G' p mo' -> OWN X G' p mo'.
Proof.
  intros X G G' p mo n rsp mo' evs [(L & Hc & HK & Hi) [Hnd HG]] Hst Hsafe Hvm HG'.
  destruct (minv_preserved n mo rsp mo' evs (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hsafe Hst) as [Hh' Hmi'].
  split; [|split; [exact Hnd| exact HG']]. exists L. split; [exact Hc|]. split; [eapply md_KL_fds; eauto| exact Hi].
Qed.

Lemma OWN_minv : forall X G p mo, OWN X G p mo -> minv mo /\ m_halted mo = None.
Proof. intros X G p mo [(L & _ & K & _) _]. split; [exact (kl_minv _ _ _ K)| exact (kl_halt _ _ _ K)]. Qed.

(** No file facts. *)
Definition Gw : PState -> Model -> Prop := fun p _ => so_ok (ps_so p).
Lemma frame_ok_Gw : frame_ok Gw.
Proof. intros s s' mo mo' _ Hso _ H. unfold Gw in *. rewrite Hso. exact H. Qed.

Definition own_w (X : list bptr) : @assn GSt := fun s mo => OWN X Gw (gs_p s) mo.

Lemma own_g_w : forall X s mo, own_g X s mo -> own_w X s mo.
Proof. intros X s mo H. eapply OWN_weaken; [| exact H]. intros (H1 & _). exact H1. Qed.

Lemma own_w_so : forall X s mo, own_w X s mo -> so_ok (gso s).
Proof. intros X s mo H. exact (OWN_G _ _ _ _ H). Qed.
Lemma own_w_set_so : forall X s mo v, own_w X s mo -> so_ok v -> own_w X (sso v s) mo.
Proof. intros X s mo v H Hv. unfold own_w, sso in *. cbn [gs_p set_p]. eapply OWN_other; [exact H| reflexivity| reflexivity| exact Hv]. Qed.

Lemma own_g_so : forall X s mo, own_g X s mo -> so_ok (gso s).
Proof. intros X s mo H. exact (proj1 (OWN_G _ _ _ _ H)). Qed.
Lemma own_g_set_so : forall X s mo v, own_g X s mo -> so_ok v -> own_g X (sso v s) mo.
Proof.
  intros X s mo v H Hv. unfold own_g, sso in *. cbn [gs_p gs_fds gs_fs set_p].
  destruct (OWN_G _ _ _ _ H) as (_ & E1 & E2).
  eapply OWN_other; [exact H| reflexivity| reflexivity|]. split; [exact Hv| split; assumption].
Qed.

(**          d1 (#2049): the entries a read-only open binds ([Decode.open_ent_dev]): a folder, a file's inode at
    any offset, or a read-only device. *)
Definition rd_ent (e : FdEntry) : Prop :=
  match e with
  | FdDir _ | FdFile _ _ | FdDevNull true false | FdUrandom true false => True
  | _ => False
  end.

Lemma rd_ent_open : forall r e, open_ent_dev r e -> rd_ent e.
Proof.
  intros r e H. unfold open_ent_dev in H.
  repeat (match type of H with context [match ?x with _ => _ end] => destruct x end);
    try contradiction; subst e; exact I.
Qed.

(** read_all's fd [k] on [p]: the ghost's table plus that entry, which the ghost's table lacks.  #2049: a file fd
    holds an inode, not a name, so the entry is any [rd_ent]; the name [p] stays an argument of the assertions. *)
Definition Grd (F : list (word * FdEntry)) (FS : Fs.Fs) (k : word) (p : path) : PState -> Model -> Prop :=
  fun q mo => so_ok (ps_so q) /\ fd_lookup F k = None /\ m_fs mo = FS
              /\ exists e, rd_ent e /\ m_fds mo = fd_insert F k e.

Lemma frame_ok_Grd : forall F FS k p, frame_ok (Grd F FS k p).
Proof.
  intros F FS k p s s' mo mo' _ Hso (E1 & E2 & _) (H1 & H2 & H3 & e & He & H4). unfold Grd. rewrite Hso.
  split; [exact H1|]. split; [exact H2|]. split; [congruence|]. exists e. split; [exact He| congruence].
Qed.

Definition own_rd (X : list bptr) (k : word) (p : path) : @assn GSt :=
  fun s mo => OWN X (Grd (gs_fds s) (gs_fs s) k p) (gs_p s) mo.

Lemma own_rd_w : forall X k p s mo, own_rd X k p s mo -> own_w X s mo.
Proof. intros X k p s mo H. eapply OWN_weaken; [| exact H]. intros (H1 & _). exact H1. Qed.

Lemma own_rd_perm : forall X Y k p s mo, Permutation X Y -> own_rd X k p s mo -> own_rd Y k p s mo.
Proof. intros X Y k p s mo HP H. unfold own_rd in *. eapply OWN_perm; [exact HP| exact H]. Qed.

(** [own_rd] at a fixed ghost: read_all leaves the ghost alone, so the harness gets it back as it was. *)
Definition own_rdk (X : list bptr) (k : word) (p : path) (F : list (word * FdEntry)) (FS : Fs.Fs) : @assn GSt :=
  fun s mo => own_rd X k p s mo /\ ghost_is F FS s.

Lemma own_rdk_w : forall X k p F FS s mo, own_rdk X k p F FS s mo -> own_w X s mo.
Proof. intros X k p F FS s mo [H _]. exact (own_rd_w _ _ _ _ _ H). Qed.

Lemma own_rdk_perm : forall X Y k p F FS s mo, Permutation X Y -> own_rdk X k p F FS s mo -> own_rdk Y k p F FS s mo.
Proof. intros X Y k p F FS s mo HP [H HG]. split; [exact (own_rd_perm _ _ _ _ _ _ HP H)| exact HG]. Qed.

(** lps's fd table at the start (State.init_model): the three channels. *)
Definition md_fds0 : list (word * FdEntry) :=
  [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
   (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))].

Lemma own_w_perm : forall X Y s mo, Permutation X Y -> own_w X s mo -> own_w Y s mo.
Proof. intros X Y s mo HP H. unfold own_w in *. eapply OWN_perm; [exact HP| exact H]. Qed.

(* ------------------------------------------------------------------------- *)
(* The driver's allocator under each assertion                               *)
(* ------------------------------------------------------------------------- *)

Lemma drv_malloc_w : forall X n, 0 <= n ->
  mspec (own_w X) (drv_malloc_g n)
        (fun r s mo => match r with Some p => own_w (p :: X) s mo /\ n < 2 ^ 63 | None => own_w X s mo end).
Proof.
  intros X n Hn. unfold own_w, drv_malloc_g.
  apply (mspec_lift (raw_malloc n) (fun _ _ => OWN X Gw)
           (fun r _ _ s mo => match r with Some p => OWN (p :: X) Gw s mo /\ n < 2 ^ 63 | None => OWN X Gw s mo end)).
  intros F FS. apply raw_malloc_spec_c; [apply frame_ok_Gw| exact Hn].
Qed.

Lemma drv_free_w : forall X p, mspec (own_w (p :: X)) (drv_free_g p) (fun _ => own_w X).
Proof.
  intros X p. unfold own_w, drv_free_g.
  apply (mspec_lift (raw_free p) (fun _ _ => OWN (p :: X) Gw) (fun _ _ _ => OWN X Gw)).
  intros F FS. apply raw_free_spec_c. apply frame_ok_Gw.
Qed.

Lemma drv_malloc_rd : forall X k p n, 0 <= n ->
  mspec (own_rd X k p) (drv_malloc_g n)
        (fun r s mo => match r with Some q => own_rd (q :: X) k p s mo /\ n < 2 ^ 63 | None => own_rd X k p s mo end).
Proof.
  intros X k p n Hn. unfold own_rd, drv_malloc_g.
  apply (mspec_lift (raw_malloc n) (fun F FS => OWN X (Grd F FS k p))
           (fun r F FS s mo => match r with Some q => OWN (q :: X) (Grd F FS k p) s mo /\ n < 2 ^ 63
                                            | None => OWN X (Grd F FS k p) s mo end)).
  intros F FS. apply raw_malloc_spec_c; [apply frame_ok_Grd| exact Hn].
Qed.

Lemma drv_free_rd : forall X k p q, mspec (own_rd (q :: X) k p) (drv_free_g q) (fun _ => own_rd X k p).
Proof.
  intros X k p q. unfold own_rd, drv_free_g.
  apply (mspec_lift (raw_free q) (fun F FS => OWN (q :: X) (Grd F FS k p)) (fun _ F FS => OWN X (Grd F FS k p))).
  intros F FS. apply raw_free_spec_c. apply frame_ok_Grd.
Qed.

Lemma drv_malloc_rdk : forall X k p n F FS, 0 <= n ->
  mspec (own_rdk X k p F FS) (drv_malloc_g n)
        (fun r s mo => match r with Some q => own_rdk (q :: X) k p F FS s mo /\ n < 2 ^ 63
                                    | None => own_rdk X k p F FS s mo end).
Proof.
  intros X k p n F FS Hn. unfold own_rdk, own_rd, ghost_is, drv_malloc_g.
  apply (mspec_lift (raw_malloc n) (fun F' FS' q mo => OWN X (Grd F' FS' k p) q mo /\ (F' = F /\ FS' = FS))
           (fun r F' FS' q mo => match r with
                                 | Some b => (OWN (b :: X) (Grd F' FS' k p) q mo /\ (F' = F /\ FS' = FS)) /\ n < 2 ^ 63
                                 | None => OWN X (Grd F' FS' k p) q mo /\ (F' = F /\ FS' = FS)
                                 end)).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply raw_malloc_spec_c; [apply frame_ok_Grd| exact Hn]|].
  intros [b|] q mo H.
  - destruct H as [H1 H2]. split; [split; [exact H1| exact HE]| exact H2].
  - split; [exact H| exact HE].
Qed.

Lemma drv_free_rdk : forall X k p q F FS, mspec (own_rdk (q :: X) k p F FS) (drv_free_g q) (fun _ => own_rdk X k p F FS).
Proof.
  intros X k p q F FS. unfold own_rdk, own_rd, ghost_is, drv_free_g.
  apply (mspec_lift (raw_free q) (fun F' FS' r mo => OWN (q :: X) (Grd F' FS' k p) r mo /\ (F' = F /\ FS' = FS))
           (fun _ F' FS' r mo => OWN X (Grd F' FS' k p) r mo /\ (F' = F /\ FS' = FS))).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply raw_free_spec_c; apply frame_ok_Grd|]. intros a r mo H. split; [exact H| exact HE].
Qed.

Lemma drv_free_g_spec_k : forall X p F FS, mspec (own_k (p :: X) F FS) (drv_free_g p) (fun _ => own_k X F FS).
Proof. intros X p F FS. exact (g_raw_free_spec_k X p F FS). Qed.

Lemma drv_malloc_g_spec : forall X n, 0 <= n ->
  mspec (own_g X) (drv_malloc_g n)
        (fun r s mo => match r with Some p => own_g (p :: X) s mo /\ n < 2 ^ 63 | None => own_g X s mo end).
Proof. intros X n Hn. exact (g_raw_malloc_spec X n Hn). Qed.

Lemma drv_free_g_spec : forall X p, mspec (own_g (p :: X)) (drv_free_g p) (fun _ => own_g X).
Proof. intros X p. exact (g_raw_free_spec X p). Qed.

(* ------------------------------------------------------------------------- *)
(* read_all                                                                  *)
(* ------------------------------------------------------------------------- *)

Definition rd_inv (X : list bptr) (k : word) (p : path) (F : list (word * FdEntry)) (FS : Fs.Fs)
    (st : @rd_st bptr) : @assn GSt := fun s mo =>
  own_rdk (rd_buf st :: X) k p F FS s mo
  /\ Forall (fun b => 0 <= b < 256) (rd_content st)
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists j, (j <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat j)).

Definition rd_meas (st : @rd_st bptr) : nat := Z.to_nat (MAX_INPUT + 1 - zlength (rd_content st)).

Lemma md_zlength_u8s : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

(** The input read is bytes. *)
Lemma md_u8s_bytes : forall bs, Forall (fun b => 0 <= b < 256) (u8s_of_bytes bs).
Proof.
  intros bs. unfold u8s_of_bytes. apply Forall_forall. intros b Hb. apply in_map_iff in Hb as (x & <- & _).
  pose proof (bv_unsigned_in_range 8 x) as H. unfold bv_modulus in H. cbn in H. lia.
Qed.

Lemma md_forall_skipn : forall (P : Z -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|a l]; [constructor|].
  inversion H as [|? ? _ Hl]; subst. cbn [skipn]. exact (IH l Hl).
Qed.

Lemma md_pow2_le_1024 : forall j, (j <= 10)%nat -> 2 ^ Z.of_nat j <= 1024.
Proof. intros j Hj. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.

Lemma md_lookup_insert_same : forall fds k e, fd_lookup (fd_insert fds k e) k = Some e.
Proof. intros fds k e. change (fd_insert fds k e) with ((k, e) :: fd_remove fds k). cbn [fd_lookup]. rewrite md_bv_eqb_refl. reflexivity. Qed.

(** A read of read_all's fd that returned data keeps [own_rd]: lps moves the fd's offset. *)
Lemma own_rd_after_data : forall X k p s mo n rsp mo' evs q off off',
  own_rd X k p s mo -> nstep n mo rsp mo' evs -> nsafe n mo ->
  fd_lookup (m_fds mo) k = Some (FdFile q off) ->
  mo' = with_fds (fd_insert (m_fds mo) k (FdFile q off')) mo ->
  own_rd X k p s mo'.
Proof.
  intros X k p s mo n rsp mo' evs q off off' H Hst Hsafe Hlk Emo.
  pose proof (OWN_G _ _ _ _ H) as (H1 & H2 & H3 & e & He & H4).
  eapply OWN_after_node; [exact H| exact Hst| exact Hsafe| subst mo'; reflexivity|].
  rewrite H4, md_lookup_insert_same in Hlk. injection Hlk as Ee. subst e.
  split; [exact H1|]. split; [exact H2|]. split; [subst mo'; exact H3|].
  exists (FdFile q off'). split; [exact I|]. subst mo'. cbn [m_fds with_fds].
  rewrite H4. apply md_insert_insert.
Qed.

Lemma own_rdk_after_data : forall X k p F FS s mo n rsp mo' evs q off off',
  own_rdk X k p F FS s mo -> nstep n mo rsp mo' evs -> nsafe n mo ->
  fd_lookup (m_fds mo) k = Some (FdFile q off) ->
  mo' = with_fds (fd_insert (m_fds mo) k (FdFile q off')) mo ->
  own_rdk X k p F FS s mo'.
Proof.
  intros X k p F FS s mo n rsp mo' evs q off off' [H HG] Hst Hs Hlk Emo.
  split; [exact (own_rd_after_data X k p s mo n rsp mo' evs q off off' H Hst Hs Hlk Emo)| exact HG].
Qed.

(**          d1 (#2049 devices): a read of /dev/urandom moves only lps's urandom stream. *)
Lemma own_rd_after_urandom : forall X k p s mo n rsp mo' evs u,
  own_rd X k p s mo -> nstep n mo rsp mo' evs -> nsafe n mo ->
  mo' = with_urandom u mo -> own_rd X k p s mo'.
Proof.
  intros X k p s mo n rsp mo' evs u H Hst Hsafe Emo.
  pose proof (OWN_G _ _ _ _ H) as (H1 & H2 & H3 & e & He & H4).
  eapply OWN_after_node; [exact H| exact Hst| exact Hsafe| subst mo'; reflexivity|].
  subst mo'. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. exists e. split; [exact He| exact H4].
Qed.

Lemma own_rdk_after_urandom : forall X k p F FS s mo n rsp mo' evs u,
  own_rdk X k p F FS s mo -> nstep n mo rsp mo' evs -> nsafe n mo ->
  mo' = with_urandom u mo -> own_rdk X k p F FS s mo'.
Proof.
  intros X k p F FS s mo n rsp mo' evs u [H HG] Hst Hs Emo.
  split; [exact (own_rd_after_urandom X k p s mo n rsp mo' evs u H Hst Hs Emo)| exact HG].
Qed.

Variable rstage : Z.

(** S5's [ModelInv.read_loop_body_spec], under [own_rd]. *)
Lemma read_loop_body_spec_g : forall X k p F FS fd path st,
  zlength path < 2^32 -> 0 <= fd -> Z_to_bv 64 fd = k ->
  mspec (rd_inv X k p F FS st) (read_loop_body io_g drv_malloc_g drv_free_g rstage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_inv X k p F FS st' s mo /\ (rd_meas st' < rd_meas st)%nat
                       | inr RdExit => exists X', own_w X' s mo
                       | inr (RdDone buf content) => own_rdk (buf :: X) k p F FS s mo /\ zlength content <= MAX_INPUT
                                                     /\ Forall (fun b => 0 <= b < 256) content
                       end).
Proof.
  intros X k p F FS fd path st Hpath Hfd Hk. unfold read_loop_body.
  eapply mspec_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own_w X' s mo
                         | Some st1 => rd_inv X k p F FS st1 s mo /\ rd_content st1 = rd_content st
                                       /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspec_if_pre.
    - apply mspec_if_pre.
      + eapply mspec_seq; [eapply mspec_pre; [apply (s_diag_R (own_rdk (rd_buf st :: X) k p F FS) DTooBig I)|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspec_ret. intros s mo Ho. exists (rd_buf st :: X). exact (own_rdk_w _ _ _ _ _ _ _ Ho).
      + apply mspec_pointwise. intros s0 mo0 [[(Ho0 & Hby & Hlen & j & Hj & Hcap) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (md_pow2_le_1024 j Hj) as Hp.
        eapply mspec_bind. { eapply mspec_pre; [apply drv_malloc_rdk; lia|]. intros s mo [-> ->]. exact Ho0. }
        intros [nb|]; cbn beta iota.
        * apply mspec_pure. intros _. eapply mspec_seq.
          { eapply mspec_pre; [apply (drv_free_rdk (nb :: X) k p (rd_buf st) F FS)|].
            intros s mo Ho. eapply own_rdk_perm; [apply perm_swap| exact Ho]. }
          intros _. apply mspec_ret. intros s mo Ho. cbn. unfold rd_inv. cbn. splits; auto; try lia.
          exists (S j). split; [unfold MAX_INPUT in Hlt; assert (j <> 10)%nat by (intros ->; cbn in Hcap; lia); lia|].
          rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspec_seq; [apply (s_diag_R (own_rdk (rd_buf st :: X) k p F FS) DOom I)|]. intros _.
          apply mspec_ret. intros s mo Ho. exists (rd_buf st :: X). exact (own_rdk_w _ _ _ _ _ _ _ Ho).
    - apply mspec_ret. intros s mo [[Ho [Hby [Hlen Hj]]] Hne]. apply Z.eqb_neq in Hne.
      split; [|split; [reflexivity|lia]]. split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspec_ret. intros s mo H. exact H. }
  eapply mspec_bind; [apply mspec_get|]. intros sg. cbn beta iota.
  apply mspec_pointwise. intros s1 mo1 [Hsg ((Ho & Hby & Hlen & j & Hj & Hcap) & Hct & Hlt)]. subst sg.
  pose proof (md_pow2_le_1024 j Hj) as Hp.
  apply mspec_bind with (Q1 := fun a s mo => s = s1 /\ own_rdk (rd_buf st1 :: X) k p F FS s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= rd_cap st1 - zlength (rd_content st) end).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|].
    intros rsp mo' evs Hst.
    (*          d1 (#2049 devices): read_all's fd may be a read-only device ([nstep_dec_read_dev]) *)
    destruct (OWN_minv _ _ _ _ (proj1 Ho)) as [Hmi _].
    pose proof (nstep_dec_read_dev fd _ (Z.min (rd_cap st1 - zlength (rd_content st)) 65536) mo1 rsp mo' evs Hmi
                  ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|].
    cbn beta. split; [reflexivity|].
    destruct a as [e|bs].
    - subst mo'. split; [exact Ho| exact I].
    - destruct Ha as (Hbl & [(q & off & Hlk & Hbs & Emo) | [(wr & Hlk & Hbs & Emo) | (wr & u & Hlk & Hbs & Emo)]]).
      + split; [| unfold zlength in *; lia].
        rewrite Hk in Hlk, Emo. eapply own_rdk_after_data; [exact Ho| exact Hst| exact I| exact Hlk| exact Emo].
      + subst mo'. split; [exact Ho| unfold zlength in *; lia].
      + split; [| unfold zlength in *; lia].
        eapply own_rdk_after_urandom; [exact Ho| exact Hst| exact I| exact Emo]. }
  intros [e|bs]; cbn beta iota.
  - eapply mspec_seq. { eapply mspec_pre; [apply (s_diag_R (own_rdk (rd_buf st1 :: X) k p F FS) (DReadError path) Hpath)|].
                        intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspec_ret. intros s mo Ho'. exists (rd_buf st1 :: X). exact (own_rdk_w _ _ _ _ _ _ _ Ho').
  - apply mspec_if; intros C.
    + apply mspec_ret. intros s mo (-> & Ho' & _). split; [exact Ho'|]. rewrite Hct.
      split; [unfold MAX_INPUT in *; lia| rewrite <- Hct; exact Hby].
    + apply mspec_ret. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      split.
      * unfold rd_inv. cbn. split; [exact Ho'|].
        split; [apply Forall_app; split; [exact Hby| apply md_u8s_bytes]|].
        rewrite ms_zlength_app, md_zlength_u8s, Hct. split; [lia|]. exists j. auto.
      * unfold rd_meas. cbn. rewrite ms_zlength_app, md_zlength_u8s, Hct. unfold MAX_INPUT in *. lia.
Qed.

(** S5's [ModelInv.read_all_spec]: from [own_g], the input in a block of the driver's and [own_g] again (its fd
    closed), or a diagnostic and [own_w] (a failed read leaves the fd open). *)
(**          d1 (#2049): [own_k] and launch clause 1 at the current model ([WalkSafe.cwd_off_rootb]: the working
    folder is not the root), which the driver's open of argv[1] needs; no node before it changes the folder. *)
Definition own_kc (X : list bptr) (F : list (word * FdEntry)) (FS : Fs.Fs) : @assn GSt :=
  fun s mo => own_k X F FS s mo /\ cwd_off_rootb (m_cwd mo) = true.

(**          d1 (#2049): the open is safe given the two launch clauses (LEMMA HYPOTHESES: [own_kc]'s clause 1 and
    [links_off_proc_sysb FS],                        ) and a free descriptor; it binds any [rd_ent]. *)
Lemma read_all_spec_g : forall X F FS path, zlength path < 2^32 -> path_okZ path ->
  links_off_proc_sysb FS = true -> lowest_fd_none F = false ->
  mspec (own_kc X F FS) (read_all io_g drv_malloc_g drv_free_g rstage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own_w X' s mo
                       | RdDone buf content => own_k (buf :: X) F FS s mo /\ zlength content <= MAX_INPUT
                                               /\ Forall (fun b => 0 <= b < 256) content
                       end).
Proof.
  intros X F FS path Hpath Hpok Hlinks Hfree. unfold read_all.
  set (pb := map (Z_to_bv 8) path).
  apply mspec_bind with (Q1 := fun r s mo => match r with
                                             | SVal fd => own_rdk X (Z_to_bv 64 fd) pb F FS s mo /\ 0 <= fd
                                             | SErr _ => own_k X F FS s mo end).
  { apply mspec_sys. intros s mo [[Ho HG] Hcwd].
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    assert (Hl : links_off_proc_sysb (m_fs mo) = true) by (rewrite EFS, (proj2 HG); exact Hlinks).
    assert (Hfr : lowest_fd_none (m_fds mo) = false) by (rewrite EF, (proj1 HG); exact Hfree).
    assert (Hsl : path_has_slash pb = false) by exact (proj1 Hpok).
    assert (Hns : nsafe (NOpen pb) mo) by (apply open_noslash_nsafe; assumption).
    split; [exact Hns|]. intros rsp mo' evs Hst.
    destruct (OWN_minv _ _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_open_dev _ mo rsp mo' evs Hmi (fun Hne _ => ores_noslash_modeled mo pb Hcwd Hl Hne Hsl) Hst)
      as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. cbn beta.
    destruct a as [e|fd].
    - destruct Ha as [-> _]. split; [exact Ho| exact HG].
    - destruct Ha as (_ & Hrng & Hlk & ent & Hent & Emo). split; [|lia]. split; [| exact HG].
      pose proof (OWN_G _ _ _ _ Ho) as (Hso & _).
      unfold own_rd. eapply OWN_after_node; [exact Ho| exact Hst| exact Hns| subst mo'; destruct (dev_ent ent); reflexivity|].
      split; [exact Hso|]. split; [rewrite <- EF; exact Hlk|]. split; [subst mo'; destruct (dev_ent ent); exact EFS|].
      exists ent. split.
      + exact (rd_ent_open _ _ Hent).
      + subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity. }
  intros [e|fd]; cbn beta iota.
  - eapply mspec_seq; [apply (s_diag_R (own_k X F FS) (DCannotOpen path) Hpath)|]. intros _.
    apply mspec_ret. intros s mo Ho. exists X. exact (own_g_w _ _ _ (proj1 Ho)).
  - apply mspec_pointwise. intros s0 mo0 [Ho0 Hfd].
    eapply mspec_bind; [eapply mspec_pre; [apply drv_malloc_rdk; lia| intros s mo [-> ->]; exact Ho0]|].
    intros [buf|]; cbn beta iota.
    2:{ eapply mspec_seq; [apply (s_diag_R (own_rdk X (Z_to_bv 64 fd) pb F FS) DOom I)|]. intros _.
        apply mspec_ret. intros s mo Ho. exists X. exact (own_rdk_w _ _ _ _ _ _ _ Ho). }
    apply mspec_pure. intros _.
    eapply mspec_bind.
    + eapply mspec_pre.
      * apply (mspec_loop (read_loop_body io_g drv_malloc_g drv_free_g rstage fd path) (rd_inv X (Z_to_bv 64 fd) pb F FS)
                 (fun r s mo => match r with RdExit => exists X', own_w X' s mo
                                | RdDone buf content => own_rdk (buf :: X) (Z_to_bv 64 fd) pb F FS s mo
                                                        /\ zlength content <= MAX_INPUT
                                                        /\ Forall (fun b => 0 <= b < 256) content end)
                 rd_meas).
        { intros st. eapply mspec_post; [apply read_loop_body_spec_g; [exact Hpath| exact Hfd| reflexivity]|].
          intros [st'|[|b c]] s mo H; exact H. }
        unfold rd_meas, READ_FUEL. cbn [rd_content]. unfold zlength. cbn [length Z.of_nat]. unfold MAX_INPUT. lia.
      * intros s mo Ho. unfold rd_inv. cbn. split; [exact Ho|]. split; [constructor|]. split; [unfold zlength; cbn; lia|].
        exists 0%nat. split; [lia|reflexivity].
    + intros [|buf' content]; cbn beta iota; [apply mspec_ret; intros s mo H; exact H|].
      apply mspec_pointwise. intros s1 mo1 [[Ho1 HG1] [Hlen Hby]].
      eapply mspec_bind with (Q1 := fun _ s mo => own_k (buf' :: X) F FS s mo).
      * apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        exists a. split; [exact Hdec|]. cbn beta.
        pose proof (OWN_G _ _ _ _ Ho1) as (Hso & Hnone & Hfs & e & _ & Hfds).
        destruct a as [e'|v].
        -- exfalso. destruct Ha as (_ & _ & Hlk). rewrite Hfds, md_lookup_insert_same in Hlk. discriminate Hlk.
        -- destruct Ha as (_ & _ & Emo). split; [| exact HG1].
           unfold own_g. eapply OWN_after_node; [exact Ho1| exact Hst| exact I| subst mo'; reflexivity|].
           split; [exact Hso|]. subst mo'. cbn [m_fds m_fs with_fds]. split; [|exact Hfs].
           rewrite Hfds. apply md_remove_insert. exact Hnone.
      * intros _. apply mspec_ret. intros s mo Ho. split; [exact Ho| split; [exact Hlen| exact Hby]].
Qed.

(* ------------------------------------------------------------------------- *)
(* main, exit, startup, the program                                          *)
(* ------------------------------------------------------------------------- *)

(** Ownership up to leaked blocks (S5's [TargetSafe.lown]). *)
Definition lownA (A : list bptr -> @assn GSt) (X : list bptr) : @assn GSt := fun s mo => exists Y, A (Y ++ X) s mo.

Section Main.
Context {DS IS : Type}.
Variable gops : gz_ops (Monad.M GSt) gptr DS IS.
Variable hops : h_ops (Monad.M GSt).
Variable gfuel : nat.
(** What the harness needs of the input file system, kept abstract here: the harness's spec (piece C,
    GzM/MHarness) proves [Hrun] at GzSt's two named premises on the temp file's name ([gzio_name_ok],
    [gzio_name_canon]). *)
Variable fsinv : Fs.Fs -> Prop.

(** The harness, at forced_only ([MSafeFO]), from the ghost equal to lps with lps's starting fd table (read_all
    has closed its fd) and a file system satisfying [fsinv], over a payload of bytes, to no file facts; any
    leak. *)
Hypothesis Hrun : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run_g gops hops gfuel cfg payload)
           (fun _ => lownA own_w X).

(**          d1 (#2049): the precondition carries launch clause 1 ([own_kc]) and the lemma takes clause 2
    ([links_off_proc_sysb FS]), both LEMMA HYPOTHESES (                       ). *)
Lemma main_model_spec_g : forall X FS argv, fsinv FS -> links_off_proc_sysb FS = true ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fo (own_kc X md_fds0 FS)
           (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) (run_g gops hops gfuel) (mret 0) argv)
           (fun _ s mo => exists X', own_w X' s mo).
Proof.
  intros X FS argv Hfs Hlinks Hargv Hpaths. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspec_fo_if; intros Hlen2.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_kc X md_fds0 FS) (DUsage (nth 0 argv [])) (Hnth 0%nat))|].
    intros _. apply mspec_fo_ret. intros s mo Ho. exists X. exact (own_g_w _ _ _ (proj1 (proj1 Ho))). }
  assert (Hp1 : path_okZ (nth 1 argv [])).
  { apply Bool.negb_false_iff in Hlen2. apply Z.eqb_eq in Hlen2.
    destruct argv as [|a0 [|a1 rest]]; cbn in Hlen2; try lia. cbn. inversion Hpaths; assumption. }
  eapply mspec_fo_bind; [apply mspec_fo_of; apply read_all_spec_g; [apply Hnth| exact Hp1| exact Hlinks| reflexivity]|].
  intros [|buf content]; cbn beta iota; [apply mspec_fo_ret; intros s mo H; exact H|].
  apply mspec_fo_pure. intros [Hlen Hby].
  apply mspec_fo_if; intros _.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DShortHdr I)|]. intros _.
    eapply mspec_fo_seq; [apply mspec_fo_of, drv_free_g_spec_k|]. intros _. apply mspec_fo_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  apply mspec_fo_if; intros _.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DCfgOverrun I)|]. intros _.
    eapply mspec_fo_seq; [apply mspec_fo_of, drv_free_g_spec_k|]. intros _. apply mspec_fo_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  eapply mspec_fo_seq; [apply mspec_fo_ret; intros s mo H; exact H|]. intros _.
  eapply mspec_fo_seq;
    [eapply mspec_fo_pre; [eapply Hrun; [exact Hfs| apply md_forall_skipn; exact Hby]|
                           intros s mo [H HG]; split; [exists []; exact H| exact HG]]|].
  intros status.
  eapply mspec_fo_seq with (R := lownA own_w (buf :: X)).
  { destruct (Z.testbit _ 15); [|apply mspec_fo_ret; intros s mo H; exact H].
    eapply mspec_fo_seq; [apply mspec_fo_ret; intros s mo H; exact H|]. intros n. apply mspec_fo_ret.
    intros s mo H; exact H. }
  intros status'. unfold lownA. apply mspec_fo_exI. intros Y.
  eapply mspec_fo_seq.
  { eapply mspec_fo_pre; [apply mspec_fo_of, (drv_free_w (Y ++ X) buf)|]. intros s mo Ho.
    eapply own_w_perm; [| exact Ho]. apply Permutation_sym, Permutation_middle. }
  intros _. apply mspec_fo_ret. intros s mo Ho. exists (Y ++ X). exact Ho.
Qed.

Lemma exit_model_spec_g : forall code,
  mspec (fun s mo => exists X, own_w X s mo) (exit_model io_g code) (fun _ _ _ => False).
Proof.
  intros code. unfold exit_model.
  eapply mspec_seq with (R := fun s mo => exists X, own_w X s mo).
  - change (io_exit io_g) with (stdout_exit_flush gso sso).
    apply (stdout_exit_flush_R gso sso (fun s mo => exists X, own_w X s mo)).
    + intros s mo [X H]. exact (own_w_so _ _ _ H).
    + intros s mo v [X H] Hv. exists X. exact (own_w_set_so _ _ _ _ H Hv).
    + exact gso_sso.
  - intros _. apply mspec_sys. intros s mo _. split; [exact I|]. intros rsp mo' evs [].
Qed.

Lemma startup_spec_g : forall X, mspec (own_g X) startup_g (fun _ => own_g X).
Proof.
  intros X. unfold startup_g. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (OWN_minv _ _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|].
  pose proof (OWN_G _ _ _ _ Ho) as (Hso & E1 & E2).
  unfold own_g. eapply OWN_after_node; [exact Ho| exact Hst| exact I| |].
  - destruct Hmo as [[_ ->] | [_ ->]]; reflexivity.
  - destruct Hmo as [[_ ->] | [_ ->]]; [exact (OWN_G _ _ _ _ Ho)|]. split; [exact Hso|]. cbn [m_fds m_fs with_tid].
    split; assumption.
Qed.

Lemma startup_spec_k : forall X F FS, mspec (own_k X F FS) startup_g (fun _ => own_k X F FS).
Proof.
  intros X F FS. unfold startup_g. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo [Ho HG]. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (OWN_minv _ _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|]. split; [| exact HG].
  pose proof (OWN_G _ _ _ _ Ho) as (Hso & E1 & E2).
  unfold own_g. eapply OWN_after_node; [exact Ho| exact Hst| exact I| |].
  - destruct Hmo as [[_ ->] | [_ ->]]; reflexivity.
  - destruct Hmo as [[_ ->] | [_ ->]]; [exact (OWN_G _ _ _ _ Ho)|]. split; [exact Hso|]. cbn [m_fds m_fs with_tid].
    split; assumption.
Qed.

(**          d1 (#2049): [startup_spec_k] at [own_kc]: set_tid_address keeps the working folder. *)
Lemma startup_spec_kc : forall X F FS, mspec (own_kc X F FS) startup_g (fun _ => own_kc X F FS).
Proof.
  intros X F FS. unfold startup_g. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo [[Ho HG] Hc]. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (OWN_minv _ _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|].
  pose proof (OWN_G _ _ _ _ Ho) as (Hso & E1 & E2).
  split; [split; [| exact HG]|].
  - unfold own_g. eapply OWN_after_node; [exact Ho| exact Hst| exact I| |].
    + destruct Hmo as [[_ ->] | [_ ->]]; reflexivity.
    + destruct Hmo as [[_ ->] | [_ ->]]; [exact (OWN_G _ _ _ _ Ho)|]. split; [exact Hso|]. cbn [m_fds m_fs with_tid].
      split; assumption.
  - destruct Hmo as [[_ ->] | [_ ->]]; exact Hc.
Qed.

(**          d1 (#2049): from [own_kc]; clause 2 as a lemma hypothesis (                       ). *)
Lemma prog_with_spec_g : forall FS argv, fsinv FS -> links_off_proc_sysb FS = true ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fo (own_kc [] md_fds0 FS) (prog_with_g gops hops gfuel rstage argv) (fun _ _ _ => False).
Proof.
  intros FS argv Hfs Hlinks Hargv Hpaths. unfold prog_with_g.
  eapply mspec_fo_bind; [apply mspec_fo_of, startup_spec_kc|]. intros u.
  eapply mspec_fo_bind; [apply (main_model_spec_g [] FS argv Hfs Hlinks Hargv Hpaths)|]. intros code.
  apply mspec_fo_of, exit_model_spec_g.
Qed.

(* ------------------------------------------------------------------------- *)
(* The initial state and the program (S5's ModelInv.GI_init, prog_model_ok)  *)
(* ------------------------------------------------------------------------- *)

Lemma md_reserved_top_ge : forall l e, In e l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= reserved_top l.
Proof.
  induction l as [|[a sz] l IH]; intros e Hin; [destruct Hin|].
  cbn [reserved_top]. destruct Hin as [<-|Hin]; cbn [fst snd]; [lia|]. specialize (IH e Hin). lia.
Qed.

(* Start-up port, shape (b) (mmap-port 03:28:46Z): the driver's initial ghost is stated at the model the run
   starts from, [Run.init_config]'s [with_vdso v (init_model ..)] (TopLevel's [mo0]).  The facts below about
   [with_vdso] are restated here, not imported from TopLevel: two of the six gzio packages have no TopLevel. *)
Lemma md_minv_with_vdso : forall v m, minv m -> minv (with_vdso v m).
Proof. intros v m H. unfold minv in *. exact H. Qed.

Lemma md_vm_wv : forall v m, m_vmmaps (with_vdso v m) = m_vmmaps m.
Proof. reflexivity. Qed.

Lemma md_wv_reserved : forall v R b mb sp lim inp,
  vm_reserved (m_vmmaps (with_vdso v (init_model R b mb sp lim inp)))
  = R ++ vdso_reserved (in_kernel inp)
           (page_round_down_Z (Z.min (bv_unsigned mb) (bv_unsigned sp - stack_max_size))).
Proof. reflexivity. Qed.

Lemma md_wv_start : forall v R b mb sp lim inp,
  vm_start_brk (m_vmmaps (with_vdso v (init_model R b mb sp lim inp))) = b.
Proof. reflexivity. Qed.

Lemma md_wv_kernel : forall v R b mb sp lim inp,
  m_kernel (with_vdso v (init_model R b mb sp lim inp)) = in_kernel inp.
Proof. reflexivity. Qed.

Lemma md_wv_vdso_top : forall v R b mb sp lim inp,
  vdso_top (m_vmmaps (with_vdso v (init_model R b mb sp lim inp)))
  = page_round_down_Z (Z.min (bv_unsigned mb) (bv_unsigned sp - stack_max_size)).
Proof. intros v R b mb sp lim inp. exact (vdso_top_init_model R b mb sp lim inp). Qed.

(* The launch's vDSO pair starts at or above VLO: the mmap base is at least [mmap_base_min] (Sv48) and the
   stack's ceiling is far above it. *)
Lemma md_vdso_init_vlo : forall kb (mbase sp : word) e,
  mmap_base_min <= bv_unsigned mbase ->
  bv_unsigned sp - stack_max_size = alloc_ceiling ->
  In e (vdso_reserved kb (page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)))) ->
  VLO <= elo e.
Proof.
  intros kb mbase sp [a n] Hmb Htop Hin.
  pose proof alloc_ceiling_ge as Hge. pose proof alloc_ceiling_le as Hle.
  assert (Hm : mmap_base_min <= Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size) <= 0x800000000000).
  { unfold mmap_base_min in *. lia. }
  revert Hin Hm. generalize (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)) as m. intros m Hin Hm.
  assert (Hpr : m - 4096 < page_round_down_Z m <= m).
  { unfold page_round_down_Z, page_size.
    pose proof (Z.div_mod m 4096 ltac:(lia)) as Dm. pose proof (Z.mod_pos_bound m 4096 ltac:(lia)) as Bm. lia. }
  assert (H64 : page_round_down_Z m < two_pow_64) by (change two_pow_64 with 18446744073709551616; lia).
  destruct (vdso_reserved_above kb (page_round_down_Z m) a n H64 Hin) as [Hlo _].
  pose proof (vdso_len_bounds kb) as Hlen.
  unfold elo. cbn [fst]. unfold VLO, mmap_base_min, page_size in *. lia.
Qed.

Lemma own_g_init : forall segs brk0 mbase sp lim inp v,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase ->
  bv_unsigned sp - stack_max_size = alloc_ceiling ->
  launch_ok inp ->
  let mo := with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp) in
  own_g [] (gs_init segs mo) mo.
Proof.
  intros segs brk0 mbase sp lim inp v (Hlo & Hhi & Hal) Hpos Hceil H33 Hmb Htop Hrdr mo.
  change (2 ^ 33) with 8589934592 in H33.
  unfold own_g, gs_init, OWN. cbn [gs_p gs_fds gs_fs].
  split; [|split; [apply List.NoDup_nil|]].
  - exists (led_init (reservedZ segs)). split; [apply creach_init|]. split; [|intros c []].
    subst mo. constructor.
    + apply md_minv_with_vdso, minv_init. exact Hrdr.
    + reflexivity.
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model].
      split; [intros e []| apply pwdisj_nil].
    + rewrite md_wv_reserved, List.map_app. intros x Hx. apply List.in_or_app. left. exact Hx.
    + rewrite md_wv_reserved, md_wv_start. intros e Hin. apply List.in_app_or in Hin. destruct Hin as [Hin|Hin].
      * left. pose proof (md_reserved_top_ge _ _ Hin). unfold ehi. lia.
      * right. exact (md_vdso_init_vlo (in_kernel inp) mbase sp e Hmb Htop Hin).
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model].
      unfold PGSZ in *. unfold page_size in Hal. lia.
    + intros b l [].
    + intros b l k [].
    + apply List.NoDup_nil.
    + intros b l H. discriminate.
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model]. split; reflexivity.
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model]. exact Htop.
    + split; [|split].
      * rewrite md_wv_start. unfold PGSZ, VLO. lia.
      * exists (segments_reserved segs). split.
        -- rewrite md_wv_reserved, md_wv_kernel, md_wv_vdso_top. reflexivity.
        -- intros e Hin. rewrite md_wv_start. pose proof (md_reserved_top_ge _ _ Hin). unfold ehi. lia.
      * intros b l [[]|[k []]].
  - split; [unfold so_ok; cbn [ps_so ps_init so_buf stdout_init]; unfold zlength, STDOUT_BUFSIZ; cbn; lia|].
    split; reflexivity.
Qed.

(* Run.valid_input_either pins the Sv48 address space and the launch's channel reader. *)
Lemma md_vie_launch : forall inp, valid_input_either inp -> in_va_size inp = Sv48 /\ launch_ok inp.
Proof.
  intros inp H. red in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  (* #2049 devices: [launch_ok] is the channel reader and Run.valid_urandom *)
  split; [assumption| unfold launch_ok; split; assumption].
Qed.

Lemma md_argv_Z_short : forall argv, valid_argv argv -> Forall (fun a => zlength a < 2^32) (argv_Z argv).
Proof.
  intros argv (_ & _ & HF & _). unfold argv_Z. apply Forall_map. eapply Forall_impl; [|exact HF].
  intros a Ha. unfold zlength in *. rewrite length_map. lia.
Qed.

Lemma md_map_Z_to_bv_unsigned : forall (a : list byte), map (Z_to_bv 8) (map bv_unsigned a) = a.
Proof. intros a. exact (GzCall.gz_bytes_unsigned a). Qed.

Lemma md_argv_Z_paths : forall argv, valid_argv argv -> Forall path_okZ (tl (argv_Z argv)).
Proof.
  intros argv (_ & _ & _ & _ & HF). unfold argv_Z. destruct argv as [|a0 rest]; [constructor|]. cbn [map tl] in *.
  apply Forall_map. eapply Forall_impl; [|exact HF]. intros a [H1 H2]. unfold path_okZ. rewrite md_map_Z_to_bv_unsigned. auto.
Qed.

(** S5's [ModelInv.segs_ok]. *)
Definition segs_ok (segs : list Segment) : Prop :=
  0 < reserved_top (segments_reserved segs)
  /\ reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= 0x7fff7f800000
  /\ reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33.

Lemma md_segs_ok_ceil : forall segs, segs_ok segs ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling.
Proof. intros segs (_ & H & _). etransitivity; [exact H| apply alloc_ceiling_ge]. Qed.

(** gzio_fuzzer's program model is safe at forced_only, given the harness's part ([Hrun]). *)
Theorem prog_g_model_ok : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  fsinv (in_fs inp) ->
  (*          d1: the two #2049 launch clauses, LEMMA HYPOTHESES ONLY (                       ) *)
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo (prog_g gops hops gfuel segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo nsafe (prog_g gops hops gfuel segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim [sp brk0 mbase drw] inp Hsegs Hve Hvi Hfs Hcwd Hlinks Htop mo.
  destruct (md_vie_launch inp Hvi) as [Hsv Hrdr].
  apply (proj1 (valid_entry_sv48 _ _ _ Hsv)) in Hve.
  destruct Hve as (_ & Hbrk & (Hmb & _) & _). destruct Hvi as (Hargv & _).
  unfold prog_g. cbn [en_brk en_mmap_base en_sp en_draw] in *.
  apply (mspec_fo_program (own_kc [] md_fds0 (m_fs mo)) (prog_with_g gops hops gfuel rstage (argv_Z (in_argv inp)))).
  - apply prog_with_spec_g; [exact Hfs| exact Hlinks| apply md_argv_Z_short| apply md_argv_Z_paths]; exact Hargv.
  - split; [split|].
    + apply (own_g_init segs); [exact Hbrk| exact (proj1 Hsegs)| apply md_segs_ok_ceil; exact Hsegs
        | exact (proj2 (proj2 Hsegs))| exact Hmb| exact Htop| exact Hrdr].
    + split; reflexivity.
    + exact Hcwd.
Qed.

End Main.
End WithCeiling.
