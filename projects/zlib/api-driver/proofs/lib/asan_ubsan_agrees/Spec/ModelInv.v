(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP STree Malloc Stdio PState Harness Adapter Driver Prog KInv KLink KEv KEvP TargetSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OldShims.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import NodesEvs OpenSafeR.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ModelInv () := KReplay.lz_vm "##RbI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees6Malloc8ProgDeps4bptrI!st[4Spec6D!sH$8diag_msg!tl^!sv$8ModelInv7!sx$ok!sua5MSafe5mspec!u_bPState!s,&00!wk=unit!u}l2GI!uxconad1M!slbStdio>stderr_fprintf!syg<pieces_usage!swgB!sw&cannot_open!s}gA!s}&read_error!s|g=!vo'writeC46Stdlib5Lists4List6concat!z+,7Numbers7BinNums1Z!z&c!tY%:!uW&oom!yAh!su&too_big!syg@!sy&short_hdr!yEpfg_overrunK!#5gp1!~hjA!}31_GIK!y'+!yG%7ListDef6Forall02C5!yg&6ZArith6BinInt1Z2l!|zb6Prelim7zlength!uYj9PIECE_MAX!xIg3strK!|a'7Strings6!s-%6s!s,$02!sG45Ascii5ascii01K!#84;bool!sFD2!tNC!sg>list02!sFB1C!sF;3appK!#3<>2!sD=8positive!sKI1!sKG3!zK34Znat5Nat2Z9is_nonneg!uE<6!z#%!uH@1!{V<6of_natI!wT'9micromega:ZM!s1';!s[%!z+$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!stF3Op203K!#AU@1!uJ<8B!t\&C!ws@CZ!sT$Checker_sound!tB25Logic2eq01I!}]A!#CS2!s`,0!tTA=!tT0C!y'<4f!wn9!yJ,2!yJF8!weE!#36<6option!sH/!#9+81!#;Fq2!svr3!svr4!#:[i@!#CR/_GI!tvr5!svr6!svr7C!svg6s_diag".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section DriverSpec.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> Monad.M St (option ptr).
Variable drv_free : ptr -> Monad.M St unit.
Variable read_stage : Z.   (* [comment removed for export] *)
Variable alloc_init : Z -> Monad.M St unit.
Variable run : Z -> list Z -> Monad.M St Z.
Variable alloc_count : Monad.M St Z.
(* [comment removed for export] *)
Variable own : list ptr -> assn St.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ARG_MAX_LEN : Z := 131071.
Definition diag_ok (d : diag_msg) : Prop :=
  match d with
  | DUsage a | DCannotOpen a | DReadError a => zlength a <= ARG_MAX_LEN
  | _ => True
  end.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspec (own X) (drv_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p, mspec (own (p :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, diag_ok d -> mspec (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspec (own X) (io_exit io) (fun _ => own X).
Hypothesis Hinit : forall X bm, mspec (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspec (own X) alloc_count (fun _ => own X).
(* [comment removed for export] *)
Hypothesis Hrun : forall X cfg payload, zlength payload <= MAX_INPUT -> mspecP (own X) (run cfg payload) (fun _ => own X).
(* [comment removed for export] *)
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
(*        or2: the run invariant MX (OpenSafeR: launch clauses on the file system, no device descriptor) rides in
   [own]; a model that keeps the memory maps keeps [own] when it also keeps MX. *)
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> MX mo' -> own X s mo'.
Hypothesis Hown_mx : forall X s mo, own X s mo -> MX mo.

(*        or2: the io nodes of [mx_node] (the #2049 minv_preserved needs nsafe; these need none) *)
Lemma own_after_node : forall X s mo n rsp mo' evs,
  own X s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> mx_node n -> own X s mo'.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hvm Hn. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_plain n mo rsp mo' evs (mx_node_plain n Hn) Hmi Hh Hst) as [Hh' Hmi'].
  eapply Hown_fds; eauto. exact (MX_after_node n mo rsp mo' evs Hn (Hown_mx _ _ _ Ho) Hst).
Qed.

(* [comment removed for export] *)
Definition rd_inv (X : list ptr) (st : rd_st) : assn St := fun s mo =>
  own (rd_buf st :: X) s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Definition rd_meas (st : @rd_st ptr) : nat := Z.to_nat (MAX_INPUT + 1 - zlength (rd_content st)).

Lemma zlength_app {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

Lemma pow2_le_1024 : forall k, (k <= 10)%nat -> 2 ^ Z.of_nat k <= 1024.
Proof.
  intros k Hk. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
Qed.

(* [comment removed for export] *)

Lemma m_vmmaps_with_fds : forall f mo, m_vmmaps (with_fds f mo) = m_vmmaps mo.
Proof. reflexivity. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma zlength_skipn_le : forall {A} n (l : list A), zlength (skipn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite length_skipn. lia. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
End DriverSpec.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition so_ok (so : stdout_st) : Prop := zlength (so_buf so) <= STDOUT_BUFSIZ.
(*        or2: + the run invariant MX (Lib/OpenSafeR), kept by every memory step (vm_only) *)
Definition Gso : PState -> Model -> Prop := fun s mo => so_ok (ps_so s) /\ MX mo.

Lemma frame_ok_Gso : frame_ok Gso.
Proof. intros s s' mo mo' _ Hso Hvo [H HM]. split; [rewrite Hso; exact H| exact (MX_vm_only _ _ Hvo HM)]. Qed.

Definition GI (X : list bptr) : assn PState := OWN X Gso.

Lemma KL_fds : forall L pbrk mo mo',
  KL L pbrk mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> KL L pbrk mo'.
Proof.
  intros L pbrk mo mo' K Hvm Hmi Hh. destruct K. constructor; try (rewrite Hvm); auto.
Qed.

Lemma GI_minv : forall X s mo, GI X s mo -> minv mo /\ m_halted mo = None.
Proof. intros X s mo [(L & _ & K & _) _]. split; [exact (kl_minv _ _ _ K)| exact (kl_halt _ _ _ K)]. Qed.

(*        or2: + MX of the new model *)
Lemma GI_fds : forall X s mo mo', GI X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> MX mo' -> GI X s mo'.
Proof.
  intros X s mo mo' [(L & Hc & K & Hi) [Hnd [HG _]]] Hvm Hmi Hh HM. split; [|split; [exact Hnd| split; [exact HG| exact HM]]].
  exists L. split; [exact Hc|]. split; [eapply KL_fds; eauto| exact Hi].
Qed.

Lemma GI_mx : forall X s mo, GI X s mo -> MX mo.
Proof. intros X s mo H. exact (proj2 (OWN_G _ _ _ _ H)). Qed.

Lemma GI_perm : forall X Y s mo, Permutation X Y -> GI X s mo -> GI Y s mo.
Proof. intros. eapply OWN_perm; eauto. Qed.

(*        or2: the io nodes of [mx_node] (the #2049 minv_preserved needs nsafe; these need none) *)
Lemma GI_after_node : forall X s mo n rsp mo' evs,
  GI X s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> mx_node n -> GI X s mo'.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hvm Hn. destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_plain n mo rsp mo' evs (mx_node_plain n Hn) Hmi Hh Hst) as [Hh' Hmi'].
  eapply GI_fds; eauto. exact (MX_after_node n mo rsp mo' evs Hn (GI_mx _ _ _ Ho) Hst).
Qed.

Lemma GI_set_so : forall X s mo v, GI X s mo -> so_ok v -> GI X (set_so_ps v s) mo.
Proof. intros X s mo v H Hv. eapply OWN_other; [exact H|reflexivity|reflexivity| split; [exact Hv| exact (GI_mx _ _ _ H)]]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma startup_GI : forall X, mspec (GI X) startup (fun _ => GI X).
Proof.
  intros X. unfold startup. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|]. eapply GI_after_node; [exact Ho| exact Hst| | exact I].
  destruct Hmo as [[_ ->]|[_ ->]]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma length_to_bytes : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma length_concat_to_bytes : forall iov, length (concat (map to_bytes iov)) = length (concat iov).
Proof. induction iov as [|a iov IH]; cbn; [reflexivity|]. rewrite !length_app, length_to_bytes, IH. reflexivity. Qed.

Lemma iov_total_eq : forall iov, iov_total iov = Z.of_nat (length (concat iov)).
Proof. intros. reflexivity. Qed.

Lemma iov_advance_shrinks : forall iov cnt, 1 <= cnt -> (0 < length (concat iov))%nat ->
  (length (concat (iov_advance iov cnt)) < length (concat iov))%nat.
Proof.
  intros iov cnt Hc Hpos. assert (1 <= Z.to_nat cnt)%nat by lia.
  destruct iov as [|a [|b rest]]; cbn in *.
  - lia.
  - rewrite !app_nil_r in *. rewrite length_skipn. lia.
  - rewrite !length_app in Hpos. destruct (Z.ltb_spec (zlength a) cnt); cbn; rewrite ?app_nil_r, ?length_app, ?length_skipn; unfold zlength in *.
    + assert (1 <= Z.to_nat (cnt - Z.of_nat (length a)))%nat by lia. lia.
    + lia.
Qed.

(* [comment removed for export] *)
Lemma stdio_write_loop_GI : forall X fd fuel iov,
  (length (concat iov) < fuel)%nat -> Z.of_nat (length (concat iov)) < 2^63 ->
  mspec (GI X) (stdio_write_loop fuel fd iov) (fun _ => GI X).
Proof.
  intros X fd fuel. induction fuel as [|fuel IH]; intros iov Hf Hb; [lia|].
  cbn [stdio_write_loop].
  eapply mspec_bind with (Q1 := fun cnt s mo => GI X s mo /\
     ((length (concat iov) = 0%nat /\ cnt = 0) \/ 1 <= cnt <= Z.of_nat (length (concat iov)))).
  - apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (nstep_dec_writev fd (map to_bytes iov) mo rsp mo' evs ltac:(rewrite length_concat_to_bytes; lia) Hst) as (k & Hdec & Hk & -> & _).
    rewrite length_concat_to_bytes in Hdec, Hk. exists k. rewrite iov_total_eq. split; [exact Hdec|]. split; [exact Ho| exact Hk].
  - intros cnt. apply mspec_if_pre.
    + apply mspec_ret. intros s mo [[H _] _]. exact H.
    + apply mspec_pointwise. intros s0 mo0 [[Ho Hk] Hne]. rewrite iov_total_eq in Hne. apply Z.eqb_neq in Hne.
      assert (1 <= cnt /\ (0 < length (concat iov))%nat) as [H1 H2] by (destruct Hk as [[? ?]|?]; lia).
      pose proof (iov_advance_shrinks iov cnt H1 H2).
      eapply mspec_pre; [apply IH; lia|]. intros s mo [-> ->]. exact Ho.
Qed.

Lemma stdio_write_GI : forall X fd buf s, zlength buf + zlength s <= WRITE_MAX ->
  mspec (GI X) (stdio_write fd buf s) (fun _ => GI X).
Proof.
  intros X fd buf s Hlen. unfold stdio_write.
  destruct (Z.ltb_spec WRITE_MAX (zlength buf + zlength s)); [lia|].
  assert (E : length (concat (match buf with [] => [s] | _ :: _ => [buf; s] end)) = (length buf + length s)%nat).
  { destruct buf; cbn; rewrite ?app_nil_r, ?length_app; cbn; lia. }
  apply stdio_write_loop_GI; rewrite E; unfold zlength, WRITE_MAX in *; lia.
Qed.

Lemma upd_so_GI : forall X f,
  mspec (fun s mo => GI X s mo /\ so_ok (f (ps_so s))) (upd_so ps_so set_so_ps f)
        (fun _ s mo => GI X s mo /\ exists so0, ps_so s = f so0).
Proof.
  intros X f. unfold upd_so. apply mspec_upd'. intros s mo [Ho Hok]. split; [apply GI_set_so; [exact Ho| exact Hok]|]. cbn. eauto.
Qed.

Lemma rd_so_GI : forall (X : list bptr) (P : assn PState), mspec P (rd_so ps_so) (fun so s mo => P s mo /\ so = ps_so s).
Proof.
  intros X P. unfold rd_so. eapply mspec_bind; [apply mspec_get|]. intros s0. apply mspec_ret.
  intros s mo [-> Ho]. split; [exact Ho| reflexivity].
Qed.

Lemma GI_so_ok : forall X s mo, GI X s mo -> so_ok (ps_so s).
Proof. intros X s mo H. exact (proj1 (OWN_G _ _ _ _ H)). Qed.

(* [comment removed for export] *)
Definition PIECE_MAX : Z := 1048576.

(* [comment removed for export] *)
Lemma stdout_stdio_write_GI : forall X s, zlength s <= PIECE_MAX ->
  mspec (GI X) (stdout_stdio_write ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_stdio_write. eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  eapply mspec_seq. { eapply mspec_pre; [apply stdio_write_GI; unfold PIECE_MAX, WRITE_MAX in *; lia|]. intros s' mo' [-> ->]; exact Ho. }
  intros _. eapply mspec_conseq; [apply upd_so_GI| |].
  - intros s' mo' Ho'. split; [exact Ho'|]. unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s' mo' [Ho' [so0 ->]]. split; [exact Ho'| reflexivity].
Qed.

Lemma stdout_writefn_GI : forall X s, zlength s <= PIECE_MAX ->
  mspec (GI X) (stdout_writefn ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_writefn. eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->].
  eapply mspec_seq with (R := GI X).
  - destruct (so_first (ps_so s1)).
    + eapply mspec_seq.
      { eapply mspec_conseq; [apply upd_so_GI| |]; [intros s' mo' [-> ->]; split; [exact Ho| exact (GI_so_ok _ _ _ Ho)]| intros [] s' mo' [H _]; exact H]. }
      intros _. eapply mspec_bind with (Q1 := fun r s mo => GI X s mo /\ match r with SErr _ => True | SVal _ => False end).
      * apply mspec_sys. intros s' mo' Ho'. split; [exact I|]. intros rsp mo'' evs Hst.
        pose proof (nstep_dec_ioctl 1 TIOCGWINSZ mo' rsp mo'' evs Hst) as (Hdec & -> & _).
        eexists. split; [exact Hdec|]. split; [exact Ho'| exact I].
      * intros [e|v]; [| intros s' mo' [_ []]].
        eapply mspec_conseq; [apply upd_so_GI| |]; [intros s' mo' [H _]; split; [exact H| exact (GI_so_ok _ _ _ H)]| intros [] s' mo' [H _]; exact H].
    + apply mspec_ret. intros s' mo' [-> ->]; exact Ho.
  - intros _. apply stdout_stdio_write_GI. exact Hs.
Qed.

Lemma zlength_firstn_le' : forall {A} n (l : list A), zlength (firstn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite firstn_length. lia. Qed.

Lemma stdout_towrite_GI : forall X, mspec (GI X) (stdout_towrite ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_towrite. eapply mspec_conseq; [apply upd_so_GI| |].
  - intros s mo Ho. split; [exact Ho|]. pose proof (GI_so_ok _ _ _ Ho) as Hok. destruct (so_active (ps_so s)); [exact Hok|].
    unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s mo [H _]; exact H.
Qed.

Lemma stdout_fwritex_GI : forall X s, zlength s <= PIECE_MAX ->
  mspec (GI X) (stdout_fwritex ps_so set_so_ps s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stdout_fwritex.
  eapply mspec_seq; [apply stdout_towrite_GI|]. intros _.
  eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  apply mspec_if; intros C1.
  { eapply mspec_conseq; [apply stdout_writefn_GI; exact Hs| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H _]; exact H]. }
  apply Z.ltb_ge in C1.
  destruct (so_lbf_nl (ps_so s1)).
  - set (i := after_last_nl s).
    eapply mspec_seq with (R := fun s' mo => GI X s' mo /\ zlength (so_buf (ps_so s')) + zlength (skipn (Z.to_nat i) s) <= STDOUT_BUFSIZ).
    + destruct (0 <? i).
      * eapply mspec_conseq; [apply stdout_writefn_GI; pose proof (zlength_firstn_le' (Z.to_nat i) s); lia| intros s' mo' [-> ->]; exact Ho|].
        intros [] s' mo' [H Hb]. split; [exact H|]. rewrite Hb. pose proof (zlength_skipn_le (Z.to_nat i) s). unfold zlength, STDOUT_BUFSIZ in *; cbn; lia.
      * apply mspec_ret. intros s' mo' [-> ->]. split; [exact Ho|]. pose proof (zlength_skipn_le (Z.to_nat i) s). unfold STDOUT_BUFSIZ in *; lia.
    + intros _. eapply mspec_conseq; [apply upd_so_GI| |]; [| intros [] s' mo' [H _]; exact H].
      intros s' mo' [H Hb]. split; [exact H|]. unfold so_ok. cbn. rewrite zlength_app. exact Hb.
  - eapply mspec_conseq; [apply upd_so_GI| |]; [| intros [] s' mo' [H _]; exact H].
    intros s' mo' [-> ->]. split; [exact Ho|]. unfold so_ok. cbn. rewrite zlength_app. unfold STDOUT_BUFSIZ in *; lia.
Qed.

Lemma out_pieces_GI : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (out_pieces ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. induction Hps as [|p ps Hp Hps IH]; cbn [out_pieces].
  - apply mspec_ret. intros s mo H; exact H.
  - eapply mspec_seq; [apply stdout_fwritex_GI; exact Hp|]. intros _. exact IH.
Qed.

Lemma stdout_vprintf_GI : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (stdout_vprintf ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stdout_vprintf. eapply mspec_seq; [apply stdout_towrite_GI|]. intros _. apply out_pieces_GI. exact Hps.
Qed.

Lemma stdout_exit_flush_GI : forall X, mspec (GI X) (stdout_exit_flush ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_exit_flush. eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. destruct (0 <? _).
  - eapply mspec_conseq; [apply stdout_writefn_GI; unfold zlength, PIECE_MAX; cbn; lia| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H _]; exact H].
  - apply mspec_ret. intros s' mo' [-> ->]; exact Ho.
Qed.

Lemma stderr_pieces_GI : forall X ps buf, zlength buf <= INTERNAL_BUFSIZ -> Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (stderr_pieces buf ps) (fun buf' s mo => GI X s mo /\ zlength buf' <= INTERNAL_BUFSIZ).
Proof.
  intros X ps. induction ps as [|p ps IH]; intros buf Hbuf Hps; cbn [stderr_pieces].
  - apply mspec_ret. intros s mo H. auto.
  - inversion Hps; subst. unfold INTERNAL_BUFSIZ, PIECE_MAX in *. apply mspec_if; intros C.
    + eapply mspec_seq; [apply stdio_write_GI; unfold zlength, WRITE_MAX in *; lia|]. intros _. apply IH; [unfold zlength; cbn; lia| assumption].
    + apply Z.ltb_ge in C. apply IH; [rewrite zlength_app; lia| assumption].
Qed.

Lemma stderr_fprintf_GI : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (stderr_fprintf ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stderr_fprintf. eapply mspec_bind; [apply stderr_pieces_GI; [unfold zlength, INTERNAL_BUFSIZ; cbn; lia| exact Hps]|].
  intros buf. apply mspec_pointwise. intros s1 mo1 [Ho Hb]. unfold INTERNAL_BUFSIZ in Hb.
  eapply mspec_pre; [apply stdio_write_GI; unfold zlength, WRITE_MAX in *; cbn; lia|]. intros s mo [-> ->]; exact Ho.
Qed.

Lemma stderr_fwrite_GI : forall X s, zlength s <= PIECE_MAX -> mspec (GI X) (stderr_fwrite s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stderr_fwrite. apply mspec_if; intros _; [|apply mspec_ret; intros s0 mo H; exact H].
  apply stdio_write_GI. unfold zlength, PIECE_MAX, WRITE_MAX in *; cbn; lia.
Qed.

(* [comment removed for export] *)

Lemma s_diag_GI : forall X d, diag_ok d -> mspec (GI X) (s_diag d) (fun _ => GI X).
Proof.
  ltac2:(KReplay.run1z (kr_t_ModelInv ()) [] "##mCp%1p%2p'2g0000S10g000PO1g001^S11g002nS12f0O1Q11Q!s0%g004=S13g005GS14g006US15g0075S16f4!sT$g008?Q14Q15O2f1g009ES17Q!sW$:XS18f0O1O2Q!s:';iS19!s:2=@S1:!s:%g00>VS1;!s?%?hS1<g00@CS1=g00@aO2S1>O2S1?!sd+B0S1@O2S1AQ!s^$Q1<Q!sT$CCO2S1BO2S1C!sA2DXO2S1DO2S1Ei201di215argv0i221pn0112000071012110122!s'$0!s#&Q15Q16f5O1pB0000O5i232HdpB1123f1Q10Q1=O1Q12g00Eo!uS$1g00G?S1Ff5Q18f!s7%HXS1G!sU,!s-%g00I9S1Hg00IUS1IQ1=f0!v;$JbS1JO2pB0122S1Kg00L3S1Lg00M;S1Mg00M\S1Ng00N;S1Og00N[S1PQ1OQ!s+&!s%%PO8S1QQ1MQ1N!s:+!sI6R!sI-P!s%-!sI-S!sl1O!sI4!si1!sF5S1T!sI'!tw6!sI&U!sI-!tW2!sI'Vg00O;S1WO2S1XO2!s$-1S1Yg00O\S1Z!w+-P<S1[!wA&!s>+Q!s95f!s3/g00P\S1\Q1=Q1L!te$V!vD4!s/0!uy,!uP3!sF6!uP2!va=O!sf<!sF7W!v-1!uF$=g00Q9S1]g00QWS1^g00R<S1_Q!s1%aS1`O1!s$%!v4'O3S1aO3S1b!s8$!v1%O1S1cO3S1dO3S1eO3S1fO3g00SFg00SkS1gQ1=f1O2S1hO1S1iQ!{D$TKS1jg00TiS1kQ!sA%lO2S1mQ1[g00UIS1n!{~&n!w@$V5S1o!wM'VSS1p!s3'W1S1qg00WUS1r!s;'X@S1s!}d$5g00X_S1tg00Y?S1u!uu%YjS1v!x8$]Q1_!s%$!ui$S1wO1S1x!}+$ZMS1yQ!sN,^!s%^!t+&zO1S1{O1S1|!w$'!s$=S1}O2S1~O4g00[4S20O7g00[TQ!u`&Q1tO2S21g00\6f0f2g00\hg00]BS22Q1O!u=$]bQ22g00^<f0f2O!s>$3dg00^h!uP$jf1O3O4S23i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1HQ1xQ1}O2f0i277__arith!sD$7i284cstr!s4$8S24!sU$kQ!y&$Q1Y!zM%}O2e!s?$I!s<'Q1J!s:$!#5u,K!}R,fQ1iQ!y>$Q!y9/Q!y4&Q!y/&Q1q!vC,!xx&Q1tQ!xn$!xA'jO2Q1yQ1~O4Q20O7Q21Q23!us%!ug%!u^-j!u^&!uS%S!sB&8!uK1!|:&!uP'S26!uS/!sD'!uX$S27eS28!u^;eQ!sB3f1Q1d!ut'=!uw3g00_G!|{&Q!|+,_e!u}9!v<>g00`!t~%`O2S29Q!{j0_!s%Lw!{%$2:!{F>2;O2!wB&g00`lQ15!x%C!t^&!wy'O8!w{;i294__x1pB0129!u5$Hf0Q2;O2Q1Hf!wg%pB1000pB1129f0!x7+f3O2O1f2O2!x\%!xY-l!zq2f!x>'eS2<!x;3bQ1cQ!{_3b!{_8b!sm'g00aN!sl-O2S2=O6!s$+3Q13!#BX$!#?q%!#AH$!#?A%O2!s?&6!#@2&S2>O5e!u|$3!s+$1!#Cx$!#@8-a!#@8%Q!#@3$9f!s2$!uB1L!#>s6!#=e/2?!#:,3O!sI3@!#;x9!sI-A!sI$U!#<O+!s~&S!#<;9!sa-B!sU$B!tx1!sO7C!#<#9!sI-D!tO-C!#=>9!sU-E!sI$T!tO'XO2S2F!#<j/!s$51S2G!#?g@!#?zBQ1aQ1cO3S2HO3S2IO3S2JO3S2K!#5}m!~T%{!}h%L!#62M2L!#62/!#6/52G!{s72G!#8TA2JQ!#68;2I!#6862HQ!}U5aQ1c!vFq`!}8%!#9JJ!sX%!vCC1a!#387a!vC+!~~,S2M!#3%>9!#3%%!~q-i2:4path!s4$:!~y5c?!~y0:!~y<!}\%!~?%!}z5!#I[/!|K4N!|K,!~E0!sX5!sU$O!s~-!}$%N!s+-C!s2,!}u+!}AD!}E&PQ!|Hv_Q1z!#;7&Q!|MOQ!#?Y1R!|P7P!|P8P!y3,!y$@:!y$5!xx/2g00dOO1g00e_S2Sf3Q1>Q2R!z^1>!z^8>!tQ'!tL23O1Q1?!s3&4!#:E+T!tP+!tF%g7!z4%3Q1@!z0V!s8%!#8a%!#7D$Q!s2$!#8#,!#9D2!#8y'!#N96!sF4X!ybAU!#8%S!#<S,!#<,5!{c&!#Q&-!sI8!u/1P!sF<P!sFK!uo2S2W!vf$!s+%VQ1!#<8:!su'W!v<7X!un0!#S[7P!u:8!uW6!wc0!sF%!xT&!#3Y$R!tr4O!t+/!sx&!yL%!#49-!wN2!tR4Q!t+-!#46$O!ud7!ur2Q1aO3S2Y!#=O%ZO3S2[O3S2\O3!#3|j^!#HM']!#3wN]!#3w/!#3n0U!#3n7U!#=@B\Q25Q26eQ27eS2^!sM;[Q!sB42XQ2Z!v/k{O1S2_!v&O_!v&>X!v&8X!v&:!xY$!u?k|O1S2`!u?O`!u?>!#T372Y!#?@5!#9;33O1Q1AQ!#7]3hGO1Q!#8x$B!ukj2:O1S2a!ukOa!#<%1b!#:P0B!#:P7B!#:P>C!ua5iW!ua+DQ!t13D!t18D!t1?E!t1/!#h[%107111211112:!s'$01!s$%!#=8$!sj-2O1g00jgQ14f!#Oo+3!#h{+!#=w-0i2;1X!s1$;o").
Qed.

Lemma fmt_u_length : forall fuel n acc, (length (digits_aux fuel n acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|fuel IH]; intros n acc; cbn [digits_aux]; [lia|].
  destruct (n =? 0); [cbn; lia|]. etransitivity; [apply IH|]. cbn. lia.
Qed.

Lemma pieces_pct_d_short : forall v, Forall (fun p => zlength p <= PIECE_MAX) (pieces_pct_d v).
Proof.
  intros v. unfold pieces_pct_d, fmt_u.
  pose proof (fmt_u_length 20 v []) as L1. pose proof (fmt_u_length 20 (- v) []) as L2. cbn [length] in L1, L2.
  destruct (v =? 0); [|destruct (v <? 0)]; repeat constructor; unfold zlength, PIECE_MAX; cbn [length]; lia.
Qed.

Lemma s_emit_GI : forall X v, mspec (GI X) (s_emit ps_so set_so_ps v) (fun _ => GI X).
Proof. intros X v. unfold s_emit. apply stdout_vprintf_GI. apply pieces_pct_d_short. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma reserved_top_ge : forall l e, In e l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= reserved_top l.
Proof.
  induction l as [|[a sz] l IH]; intros e Hin; [destruct Hin|].
  cbn [reserved_top]. destruct Hin as [<-|Hin]; cbn [fst snd]; [lia|]. specialize (IH e Hin). lia.
Qed.

(*                TRIAL sem727 (statement change): the start model is with_vdso of init_model (TopLevel mo0 at
           ), for any vDSO run v; + the image bound, mmap_base_min <= mbase and the channel reader (APPENDED; the
   facts KLink KL_init takes, as LB_Init QI_init). The KL launch proof is KLink KL_init. *)
Lemma GI_init : forall segs brk0 mbase sp lim inp atop v,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->            (* [comment removed for export] *)
  atop = bv_unsigned sp - stack_max_size ->                     (* [comment removed for export] *)
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase ->
  in_channel_reader inp = true -> valid_image inp ->   (*        sp1: #2049 minv_init *)
  GI [] (ps_init (reservedZ segs) atop) (with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
Proof.
  intros segs brk0 mbase sp lim inp atop v Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr Hvim. unfold GI, OWN.
  pose proof alloc_ceiling_lo_val as Hclo.
  assert (Hat : 0 < atop <= atop_hi) by (unfold atop_hi, sp_window_lo, sp_window_hi, stack_max_size in *; lia).
  (*        or2: Gso carries MX; at the launch it is the image clauses of valid_image and the three channels *)
  split; [|split; [apply List.NoDup_nil| unfold Gso; split;
    [unfold so_ok; cbn [ps_so ps_init so_buf stdout_init]; unfold zlength, STDOUT_BUFSIZ; cbn; lia
    | apply (MX_frame (init_model (segments_reserved segs) brk0 mbase sp lim inp)); [reflexivity| reflexivity| reflexivity|];
      apply MX_init; exact Hvim]]].
  exists (led_init (reservedZ segs) atop). split; [apply creach_init; exact Hat|]. split; [|intros c []].
  apply KL_with_vdso.
  exact (KL_init segs brk0 mbase sp lim inp (reservedZ segs) atop _ eq_refl Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr Hvim).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*        or2: argv[1] of a valid argv, as the driver's open names it (OpenSafeR.argok) *)
Lemma argok_argv_Z : forall argv, valid_argv argv -> argok (map (Z_to_bv 8) (nth 1 (argv_Z argv) [])).
Proof.
  intros argv (_ & _ & _ & Hnul & Hsl). unfold argv_Z.
  destruct argv as [|a0 [|a1 rest]].
  - cbn. split; [reflexivity| split; [reflexivity| intros []]].
  - cbn. split; [reflexivity| split; [reflexivity| intros []]].
  - cbn [nth map]. rewrite map_map. rewrite (map_ext _ (fun b => b)) by (intros b; apply Z_to_bv_bv_unsigned).
    rewrite map_id.
    cbn [tl] in Hsl. inversion Hsl as [|? ? [H1 H2] _]; subst.
    inversion Hnul as [|? ? _ Hn]; subst. inversion Hn as [|? ? Hn1 _]; subst.
    split; [exact H1| split; [exact H2| exact Hn1]].
Qed.

(*        or2: the startup (set_tid) keeps the descriptors, so a free one stays free for main's open *)
Lemma startup_GI_fd : forall X,
  mspec (fun s mo => GI X s mo /\ lowest_fd_none (m_fds mo) = false) startup
        (fun _ s mo => GI X s mo /\ lowest_fd_none (m_fds mo) = false).
Proof.
  intros X. unfold startup. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo [Ho Hf]. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|]. split.
  - eapply GI_after_node; [exact Ho| exact Hst| | exact I]. destruct Hmo as [[_ ->]|[_ ->]]; reflexivity.
  - destruct Hmo as [[_ ->]|[_ ->]]; exact Hf.
Qed.

Lemma argv_Z_short : forall argv, valid_argv argv -> Forall (fun a => zlength a <= ARG_MAX_LEN) (argv_Z argv).
Proof.
  intros argv (_ & _ & HF & _). unfold argv_Z. apply Forall_map. eapply Forall_impl; [|exact HF].
  intros a Ha. unfold zlength, ARG_MAX_LEN in *. rewrite length_map. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
