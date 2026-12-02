(* [comment removed for export]







 *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState Driver Prog KLink KEv KEvP ModelInv FreshIface ModelInvC
     StepB MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget LB_PStdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require OpenSafeR.                   
Import OpenSafeR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* ===================================================================== *)
(** ** Pure facts about what the driver hands over *)
(* ===================================================================== *)
Definition bytes_ok (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Lemma bytes_ok_app : forall l1 l2, bytes_ok l1 -> bytes_ok l2 -> bytes_ok (l1 ++ l2).
Proof. intros l1 l2 H1 H2. apply Forall_app. auto. Qed.
Lemma bytes_ok_u8s : forall bs, bytes_ok (u8s_of_bytes bs).
Proof.
  intros bs. unfold bytes_ok, u8s_of_bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as Hb. cbn in Hb. unfold bv_modulus in Hb. cbn in Hb. lia.
Qed.
Lemma bytes_ok_firstn : forall n l, bytes_ok l -> bytes_ok (firstn n l).
Proof. intros n l H. unfold bytes_ok in *. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. tauto. Qed.
Lemma bytes_ok_skipn : forall n l, bytes_ok l -> bytes_ok (skipn n l).
Proof. intros n l H. unfold bytes_ok in *. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. tauto. Qed.

Lemma znth_byte : forall l i, bytes_ok l -> 0 <= znth l i < 256.
Proof.
  intros l i Hl. unfold znth. destruct (i <? 0); [lia|].
  destruct (nth_in_or_default (Z.to_nat i) l 0) as [Hin| ->]; [| lia].
  unfold bytes_ok in Hl. rewrite Forall_forall in Hl. apply Hl. exact Hin.
Qed.

Lemma le32_range : forall l, bytes_ok l -> 0 <= le32 l < 2^32.
Proof.
  intros l H. unfold le32. pose proof (znth_byte l 0 H). pose proof (znth_byte l 1 H). pose proof (znth_byte l 2 H). pose proof (znth_byte l 3 H). lia.
Qed.

Lemma zlength_firstn_le_n : forall {A} n (l : list A), zlength (firstn n l) <= Z.of_nat n.
Proof. intros A n l. unfold zlength. rewrite length_firstn. lia. Qed.

Lemma hdr_config_ok : forall cl content, bytes_ok content -> 0 <= cl < 2^15 ->
  bytes_ok (hdr_config cl content) /\ zlength (hdr_config cl content) < 2^16.
Proof.
  intros cl content HB Hcl. unfold hdr_config. split; [apply bytes_ok_firstn; apply bytes_ok_skipn; exact HB|].
  pose proof (zlength_firstn_le_n (Z.to_nat cl) (skipn 2 content)). lia.
Qed.

Lemma hdr_payload_ok : forall cl content, bytes_ok content -> zlength content <= MAX_INPUT ->
  bytes_ok (hdr_payload cl content) /\ zlength (hdr_payload cl content) < 2^27.
Proof.
  intros cl content HB HL. unfold hdr_payload. split; [apply bytes_ok_skipn; exact HB|].
  pose proof (zlength_skipn_le (Z.to_nat (6 + cl)) content). unfold MAX_INPUT in HL. lia.
Qed.

Lemma hdr_bitmap_ok : forall cl content, bytes_ok content -> 0 <= hdr_bitmap cl content < 2^32.
Proof. intros cl content HB. unfold hdr_bitmap. apply le32_range. apply bytes_ok_skipn. exact HB. Qed.

Lemma land_7fff_range : forall w, 0 <= Z.land w 0x7fff < 2^15.
Proof.
  intros w. change 0x7fff with (Z.ones 15). rewrite Z.land_ones; [| lia]. pose proof (Z.mod_pos_bound w (2^15) ltac:(lia)). lia.
Qed.

(* ===================================================================== *)
(** ** [read_all]'s content is a byte list (a leaf fact of its tree, every kernel answer) *)
(* ===================================================================== *)
Lemma tall_true : forall {R} (t : itree node (exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.

Lemma tall_mbind_any : forall {St A B} (m : Monad.M St A) (f : A -> Monad.M St B) (Q : B * St -> Prop) s,
  (forall a s', tall Q (f a s')) -> tall Q (Monad.mbind m f s).
Proof. intros St A B m f Q s Hf. unfold Monad.mbind. eapply tall_ebind; [apply tall_true|]. intros [a s'] _. apply Hf. Qed.

Lemma tall_mbind : forall {St A B} (m : Monad.M St A) (f : A -> Monad.M St B) (P : A * St -> Prop) (Q : B * St -> Prop) s,
  tall P (m s) -> (forall a s', P (a, s') -> tall Q (f a s')) -> tall Q (Monad.mbind m f s).
Proof. intros St A B m f P Q s Hm Hf. unfold Monad.mbind. eapply tall_ebind; [exact Hm|]. intros [a s'] H. apply Hf. exact H. Qed.

Lemma tall_mret : forall {St A} (a : A) (Q : A * St -> Prop) (s : St), Q (a, s) -> tall Q (Monad.mret a s).
Proof. intros St A a Q s H. exact H. Qed.

Section ReadBytes.
  Context {St ptr : Type}.
  Variable io : IOStyle St.
  Variable drv_malloc : Z -> Monad.M St (option ptr).
  Variable drv_free : ptr -> Monad.M St unit.
  Variable read_stage : Z.

  Definition rd_bytes (r : @rd_result ptr) : Prop := match r with RdDone _ c => bytes_ok c | RdExit => True end.

  Lemma read_loop_bytes : forall fuel fd path st s, bytes_ok (rd_content st) ->
    tall (fun p => rd_bytes (fst p)) (Monad.mloop fuel (read_loop_body io drv_malloc drv_free read_stage fd path) st s).
  Proof.
    induction fuel as [|fuel IH]; intros fd path st s Hst; cbn [Monad.mloop].
    - exact I.
    - eapply (tall_mbind _ _ (fun p => match fst p with inl st' => bytes_ok (rd_content st') | inr r => rd_bytes r end)).
      + unfold read_loop_body.
        eapply (tall_mbind _ _ (fun p => match fst p with Some st1 => rd_content st1 = rd_content st | None => True end)).
        { destruct (zlength (rd_content st) =? rd_cap st); [| apply tall_mret; reflexivity].
          destruct (MAX_INPUT <=? rd_cap st); [apply tall_mbind_any; intros; apply tall_mret; exact I|].
          apply tall_mbind_any. intros [nb|] s'; [| apply tall_mbind_any; intros; apply tall_mret; exact I].
          apply tall_mbind_any. intros. apply tall_mret. reflexivity. }
        intros [st1|] s1 E; [| apply tall_mret; exact I].
        apply tall_mbind_any. intros [e|bs] s2; [apply tall_mbind_any; intros; apply tall_mret; exact I|].
        destruct (Nat.eqb _ _); apply tall_mret; cbn; [rewrite E; exact Hst|].
        rewrite E. apply bytes_ok_app; [exact Hst| apply bytes_ok_u8s].
      + intros [st'|r] s' H; [apply IH; exact H| apply tall_mret; exact H].
  Qed.

  Lemma read_all_bytes : forall path s, tall (fun p => rd_bytes (fst p)) (read_all io drv_malloc drv_free read_stage path s).
  Proof.
    intros path s. unfold read_all.
    apply tall_mbind_any. intros [e|fd] s1; [apply tall_mbind_any; intros; apply tall_mret; exact I|].
    apply tall_mbind_any. intros [buf|] s2; [| apply tall_mbind_any; intros; apply tall_mret; exact I].
    eapply tall_mbind; [apply read_loop_bytes; unfold bytes_ok; cbn; constructor|].
    intros [|b c] s3 H; [apply tall_mret; exact I|].
    apply tall_mbind_any. intros. apply tall_mret. exact H.
  Qed.
End ReadBytes.

(** the bridge: a [tall] leaf fact strengthens a pruned triple *)
Lemma mspecP_tall : forall {St A} (P : assn St) (m : Monad.M St A) (Q : A -> assn St) (Phi : A * St -> Prop),
  mspecP P m Q -> (forall s, tall Phi (m s)) -> mspecP P m (fun a s mo => Q a s mo /\ Phi (a, s)).
Proof.
  intros St A P m Q Phi Hm HPhi s mo HP. unfold etwfP.
  eapply twfP_mono; [eapply etwfP_tall; [exact (Hm s mo HP)| apply HPhi]|]. intros [|[a s']] mo'; cbn; tauto.
Qed.

(* ===================================================================== *)
(** ** Section P: the driver in the pruned strong logic *)
(* ===================================================================== *)
Section P.
  Variable rs : Z.                                             (* the image's read_stage address *)
  Variable runD : Z -> list Z -> list Z -> Monad.M PState (Z * Z).

  (** Spec/ModelInvC's sized ownership, without the freshness counter *)
  Definition ownG (X : list (bptr * Z)) (k : Z) : assn PState := GI (map fst X).

  (** what the VM needs from its caller and gives back: entered holding [X] (the input buffer), it may leak library blocks *)
  Hypothesis HrunD : forall (X : list bptr) bitmap config payload,
    bytes_ok config -> bytes_ok payload -> zlength config < 2^16 -> zlength payload < 2^27 -> 0 <= bitmap < 2^32 ->
    mspecP (GI X) (runD bitmap config payload) (fun _ s mo => exists J, GI (J ++ X) s mo).

  Lemma ownG_m : forall X k n s0, 0 <= n <= 2^62 -> FPRE X k n ->
    mspecP (fun s mo => s = s0 /\ ownG X k s mo) (raw_malloc n)
           (fun r s mo => match r with Some p => ownG ((p, n) :: X) (k + 1) s mo /\ n < 2^63 | None => False end).
  Proof.
    intros X k n s0 Hn _. unfold ownG.
    eapply mspecP_pre; [apply (raw_malloc_specP (map fst X) Gso n frame_ok_Gso); [lia| unfold size_overflows; apply Z.leb_gt; lia]|].
    intros s mo [_ H]. exact H.
  Qed.
  Lemma ownG_f : forall X k p n, mspecP (ownG ((p, n) :: X) k) (raw_free p) (fun _ => ownG X k).
  Proof. intros X k p n. unfold ownG. cbn [map fst]. apply mspec_mspecP. apply raw_free_spec. apply frame_ok_Gso. Qed.
  Lemma ownG_perm : forall X Y k s mo, Permutation X Y -> ownG X k s mo -> ownG Y k s mo.
  Proof. intros X Y k s mo HP H. unfold ownG in *. eapply GI_perm; [apply Permutation_map; exact HP| exact H]. Qed.
  Lemma ownG_diag : forall X k d, diag_ok d -> mspecP (ownG X k) (io_diag Prog.io d) (fun _ => ownG X k).
  Proof. intros X k d Hd. unfold ownG. apply mspec_mspecP. cbn [Prog.io io_diag io_S]. apply s_diag_GI. exact Hd. Qed.
  Lemma ownG_minv : forall X k s mo, ownG X k s mo -> minv mo /\ m_halted mo = None.
  Proof. intros X k s mo H. exact (GI_minv _ _ _ H). Qed.
  (*        or2: + MX of the new model (GI_fds); the run invariant read back *)
  Lemma ownG_fds : forall X k s mo mo', ownG X k s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> MX mo' -> ownG X k s mo'.
  Proof. intros X k s mo mo' H. exact (GI_fds _ _ _ _ H). Qed.
  Lemma ownG_mx : forall X k s mo, ownG X k s mo -> MX mo.
  Proof. intros X k s mo H. exact (GI_mx _ _ _ H). Qed.

  (*        or2 (statement change): + argv[1]'s name facts and a free descriptor at the open *)
  Lemma read_allD_specP : forall X path, zlength path <= ARG_MAX_LEN -> RDX X -> argok (map (Z_to_bv 8) path) ->
    mspecP (fun s mo => ownG X 0 s mo /\ lowest_fd_none (m_fds mo) = false) (read_all Prog.io raw_malloc raw_free rs path)
           (fun r s mo => match r with
                          | RdExit => exists X', GI X' s mo
                          | RdDone buf content => exists j, (j <= 10)%nat /\ GI (buf :: map fst X) s mo
                                                  /\ zlength content <= MAX_INPUT /\ bytes_ok content
                          end).
  Proof.
    intros X path Hpath HR Hok.
    eapply mspecP_post.
    - eapply mspecP_tall; [| intros s; apply read_all_bytes].
      apply (read_all_specP Prog.io raw_malloc raw_free rs ownG ownG_m ownG_f ownG_perm ownG_diag ownG_minv ownG_fds ownG_mx X 0 path Hpath HR ltac:(lia) Hok).
    - intros [|buf content] s mo [H HB]; cbn in HB.
      + destruct H as (X' & k & H). exists (map fst X'). exact H.
      + destruct H as (j & k & Hj & _ & H & HL). exists j. auto.
  Qed.

  Local Ltac retP := apply mspecP_ret; intros ? ? HH; eexists; exact HH.

  (*        or2 (statement change): + argv[1]'s name facts and a free descriptor (read_allD_specP's open) *)
  Theorem main_modelD_specP : forall X argv,
    Forall (fun a => zlength a <= ARG_MAX_LEN) argv -> RDX X -> argok (map (Z_to_bv 8) (nth 1 argv [])) ->
    mspecP (fun s mo => ownG X 0 s mo /\ lowest_fd_none (m_fds mo) = false)
           (main_modelD Prog.io raw_malloc raw_free rs runD argv) (fun _ s mo => exists X', GI X' s mo).
  Proof.
    intros X argv Hargv HR Hok. unfold main_modelD.
    assert (Hnth : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
    { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength, ARG_MAX_LEN; cbn; lia].
      exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
    apply mspecP_if; intros _.
    { eapply mspecP_pre; [| intros s mo [Ho _]; exact Ho].
      eapply mspecP_seq; [apply ownG_diag; cbn; apply Hnth|]. intros _. retP. }
    eapply mspecP_bind; [apply (read_allD_specP X); [apply Hnth| exact HR| exact Hok]|].
    intros [|buf content]; cbn beta iota; [apply mspecP_ret; intros s mo H; exact H|].
    apply mspecP_exI. intros j. apply mspecP_pure_l. intros Hj. apply mspecP_pointwise. intros s0 mo0 (HG & Hlen & HB).
    eapply mspecP_pre with (P := GI (buf :: map fst X)); [| intros s mo [-> ->]; exact HG].
    apply mspecP_if; intros _.
    { eapply mspecP_seq; [apply mspec_mspecP; cbn [Prog.io io_diag io_S]; apply s_diag_GI; exact I|]. intros _.
      eapply mspecP_seq; [apply mspec_mspecP; apply raw_free_spec; apply frame_ok_Gso|]. intros _. retP. }
    apply mspecP_if; intros _.
    { eapply mspecP_seq; [apply mspec_mspecP; cbn [Prog.io io_diag io_S]; apply s_diag_GI; exact I|]. intros _.
      eapply mspecP_seq; [apply mspec_mspecP; apply raw_free_spec; apply frame_ok_Gso|]. intros _. retP. }
    set (cl := Z.land (le16 content) 0x7fff). pose proof (land_7fff_range (le16 content)) as Hcl. fold cl in Hcl.
    destruct (hdr_config_ok cl content HB Hcl) as [C1 C2]. destruct (hdr_payload_ok cl content HB Hlen) as [P1 P2].
    eapply mspecP_bind; [apply (HrunD (buf :: map fst X)); [exact C1| exact P1| exact C2| exact P2| apply hdr_bitmap_ok; exact HB]|].
    intros [status n]. cbn beta iota. apply mspecP_exI. intros J.
    eapply mspecP_seq.
    - eapply mspecP_pre; [apply mspec_mspecP; apply (raw_free_spec (J ++ map fst X) Gso buf frame_ok_Gso)|].
      intros s mo H. eapply GI_perm; [| exact H]. symmetry. apply Permutation_middle.
    - intros _. retP.
  Qed.

  (** exit: flush stdout, exit_group — never returns *)
  Lemma exit_modelD_specP : forall code,
    mspecP (fun s mo => exists X, GI X s mo) (exit_model Prog.io code) (fun _ _ _ => False).
  Proof.
    intros code. unfold exit_model.
    eapply mspecP_seq with (R := fun s mo => exists X, GI X s mo).
    - apply mspecP_exI. intros X. eapply mspecP_post; [apply mspec_mspecP; cbn [Prog.io io_exit io_S]; apply stdout_exit_flush_GI|].
      intros a s mo H. exists X. exact H.
    - intros _. apply mspecP_sys. intros s mo _. split; [exact I|]. intros rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
  Qed.
End P.


(* ===================================================================== *)
(** ** Section L: the driver in the live-byte logic (caps [Pdsl]) *)
(* ===================================================================== *)
(** the bridge: a [tall] leaf fact strengthens a live-byte triple *)
Lemma twl_tall : forall {A} B (t : itree node (exc A)) mo (Q : A -> Model -> Prop) (Phi : A -> Prop),
  etwl B t mo Q -> tall Phi t -> etwl B t mo (fun a mo1 => Q a mo1 /\ Phi a).
Proof.
  intros A B t. induction t as [r|n k IH]; intros mo Q Phi H Ht; cbn -[NF] in *.
  - destruct r as [|a]; cbn in *; [exact H| split; [exact H| exact Ht]].
  - destruct H as [HN Hk]. split; [exact HN|]. intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as [HB H']. split; [exact HB|].
    apply IH; [exact H'| apply Ht].
Qed.
Lemma mspecL_tall : forall {St A} B (P : assn St) (m : Monad.M St A) (Q : A -> assn St) (Phi : A * St -> Prop),
  mspecL B P m Q -> (forall s, tall Phi (m s)) -> mspecL B P m (fun a s mo => Q a s mo /\ Phi (a, s)).
Proof.
  intros St A B P m Q Phi Hm HPhi s mo HP. unfold etwl.
  eapply twl_mono; [eapply twl_tall; [exact (Hm s mo HP)| apply HPhi]|]. intros [|[a s']] mo'; cbn; tauto.
Qed.

(** the driver's own mallocs fit the DSL caps: the first read buffer and its doublings *)
Lemma Pdsl_small_ge : forall c, 0 <= c < 48 -> LIB_CAP + SLACK <= Pdsl c.
Proof.
  intros c Hc. unfold Pdsl. replace ((0 <=? c) && (c <? 48)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  assert (0 <= arena_cap c) by (unfold arena_cap, ARENA_LIVE_MAX; apply Z.div_pos; lia). lia.
Qed.

Lemma Pdsl_63 : Pdsl 63 = BIG_CAP.
Proof. reflexivity. Qed.

Lemma OK_firstD : malok Pdsl [] 65536.
Proof.
  unfold malok. split; [| split; [| unfold NREQ; lia]].
  - split; intros Hn; [| unfold MMAP_THRESHOLD in Hn; lia].
    pose proof (size_to_class_ok 65536 ltac:(unfold MMAP_THRESHOLD; lia)) as [Hc _].
    pose proof (Pdsl_small_ge _ Hc). replace (LRX [] (size_to_class 65536)) with 0 by reflexivity. unfold LIB_CAP, SLACK in *. lia.
  - rewrite PHI_Pdsl_eq. replace (R63X []) with 0 by reflexivity.
    replace (bigb 65536) with 0 by (unfold bigb, MMAP_THRESHOLD; reflexivity). unfold LBUDGET. lia.
Qed.

Lemma OK_growD : forall b k, (k <= 9)%nat -> malok Pdsl [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).
Proof.
  intros b k Hk. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as Hq.
  assert (Hp : 2 ^ Z.of_nat k <= 512). { change 512 with (2 ^ 9). apply Z.pow_le_mono_r; lia. }
  unfold malok. split; [| split; [| unfold NREQ; lia]].
  - split; intros Hn; [unfold MMAP_THRESHOLD in Hn; lia|].
    rewrite n63X_cons, Pdsl_63. replace (n63X []) with 0 by reflexivity. unfold BIG_CAP. destruct (_ <=? _); lia.
  - rewrite R63X_cons, PHI_Pdsl_eq. replace (R63X []) with 0 by reflexivity.
    pose proof (bigb_le (65536 * 2 ^ Z.of_nat k) (2^26) ltac:(lia)). pose proof (bigb_le (65536 * 2 ^ Z.of_nat k * 2) (2^26) ltac:(lia)).
    unfold LBUDGET. lia.
Qed.

Section L.
  Variable rs : Z.
  Variable runD : Z -> list Z -> list Z -> Monad.M PState (Z * Z).

  #[local] Abbreviation OWN X := (LB_PTarget.Q Pdsl X).

  (** what the VM gives in the live-byte logic: entered on the one input buffer, it may leak library blocks *)
  Hypothesis HrunD_L : forall (b : bptr) (j : nat) bitmap config payload,
    (j <= 10)%nat -> bytes_ok config -> bytes_ok payload -> zlength config < 2^16 -> zlength payload < 2^27 -> 0 <= bitmap < 2^32 ->
    mspecL LBUDGET (QI [(b, 65536 * 2 ^ Z.of_nat j)] Pdsl) (runD bitmap config payload)
           (fun _ s mo => exists J, QI (J ++ [(b, 65536 * 2 ^ Z.of_nat j)]) Pdsl s mo).

  Lemma ownQ_m : forall X n, 0 <= n ->
    mspecL LBUDGET (fun s mo => OWN X s mo /\ malok Pdsl X n) (raw_malloc n)
           (fun r s mo => match r with Some p => OWN ((p, n) :: X) s mo /\ n < 2^63 | None => OWN X s mo end).
  Proof. intros X n Hn. apply malloc_Q. exact Hn. Qed.
  Lemma ownQ_f : forall X p n, mspecL LBUDGET (OWN ((p, n) :: X)) (raw_free p) (fun _ => OWN X).
  Proof. intros X p n. unfold Q. apply raw_free_L. Qed.
  Lemma ownQ_perm : forall X Y s mo, Permutation X Y -> OWN X s mo -> OWN Y s mo.
  Proof. intros X Y s mo HP H. unfold Q in *. eapply QI_perm; eauto. Qed.
  Lemma ownQ_minv : forall X s mo, OWN X s mo -> minv mo /\ m_halted mo = None.  Proof. intros X. apply QI_minv. Qed.
  Lemma ownQ_fds : forall X s mo mo', OWN X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> OWN X s mo'.  Proof. intros X. apply QI_fds. Qed.
  Lemma ownQ_live : forall X s mo, OWN X s mo -> live mo <= LBUDGET.  Proof. intros X. apply QI_live. Qed.
  Lemma ownQ_so : forall X s mo v, OWN X s mo -> OWN X (set_so_ps v s) mo.  Proof. intros X. apply QI_set_so. Qed.
  Lemma ownQ_diag : forall X d, mspecL LBUDGET (OWN X) (io_diag Prog.io d) (fun _ => OWN X).
  Proof. intros X d. cbn [Prog.io io_diag io_S]. apply (s_diag_L LBUDGET (OWN X) (ownQ_live X)). Qed.

  Lemma read_allD_L : forall path,
    mspecL LBUDGET (OWN []) (read_all Prog.io raw_malloc raw_free rs path)
           (fun r s mo => match r with
                          | RdExit => exists X', OWN X' s mo
                          | RdDone buf content => exists j, (j <= 10)%nat /\ OWN [(buf, 65536 * 2 ^ Z.of_nat j)] s mo
                                                  /\ zlength content <= MAX_INPUT /\ bytes_ok content
                          end).
  Proof.
    intros path. eapply mspecL_post.
    - eapply mspecL_tall; [| intros s; apply read_all_bytes].
      apply (read_all_L LBUDGET Prog.io raw_malloc raw_free rs (LB_PTarget.Q Pdsl) (malok Pdsl)
               ownQ_m ownQ_f ownQ_perm ownQ_diag ownQ_minv ownQ_fds ownQ_live OK_firstD OK_growD path).
    - intros [|buf content] s mo [H HB]; cbn in HB.
      + exact H.
      + destruct H as ((j & Hj & H & _) & HL). exists j. auto.
  Qed.

  Local Ltac retL := apply mspecL_ret; intros ? ? HH; eexists; exact HH.

  Theorem main_modelD_L : forall argv,
    mspecL LBUDGET (OWN []) (main_modelD Prog.io raw_malloc raw_free rs runD argv) (fun _ s mo => exists X', OWN X' s mo).
  Proof.
    intros argv. unfold main_modelD.
    apply mspecL_if; intros _.
    { eapply mspecL_seq; [apply ownQ_diag|]. intros _. retL. }
    eapply mspecL_bind; [apply read_allD_L|].
    intros [|buf content]; cbn beta iota; [apply mspecL_ret; intros s mo H; exact H|].
    apply mspecL_exI. intros j. apply mspecL_pure_l. intros Hj. apply mspecL_pointwise. intros s0 mo0 (HG & Hlen & HB).
    eapply mspecL_pre with (P := OWN [(buf, 65536 * 2 ^ Z.of_nat j)]); [| intros s mo [-> ->]; exact HG].
    apply mspecL_if; intros _.
    { eapply mspecL_seq; [apply ownQ_diag|]. intros _. eapply mspecL_seq; [apply ownQ_f|]. intros _. retL. }
    apply mspecL_if; intros _.
    { eapply mspecL_seq; [apply ownQ_diag|]. intros _. eapply mspecL_seq; [apply ownQ_f|]. intros _. retL. }
    set (cl := Z.land (le16 content) 0x7fff). pose proof (land_7fff_range (le16 content)) as Hcl. fold cl in Hcl.
    destruct (hdr_config_ok cl content HB Hcl) as [C1 C2]. destruct (hdr_payload_ok cl content HB Hlen) as [P1 P2].
    eapply mspecL_bind; [apply (HrunD_L buf j); [exact Hj| exact C1| exact P1| exact C2| exact P2| apply hdr_bitmap_ok; exact HB]|].
    intros [status n]. cbn beta iota. apply mspecL_exI. intros J.
    eapply mspecL_seq.
    - eapply mspecL_pre; [apply (ownQ_f J buf (65536 * 2 ^ Z.of_nat j))|].
      intros s mo H. eapply ownQ_perm; [| exact H]. symmetry. apply Permutation_cons_append.
    - intros _. retL.
  Qed.

  Lemma exit_modelD_L : forall code,
    mspecL LBUDGET (fun s mo => exists X, OWN X s mo) (exit_model Prog.io code) (fun _ _ _ => False).
  Proof.
    intros code. unfold exit_model. eapply mspecL_seq with (R := fun s mo => exists X, OWN X s mo).
    - apply mspecL_exI. intros X. eapply mspecL_post; [cbn [Prog.io io_exit io_S]; apply (stdout_exit_flush_L LBUDGET (OWN X) (ownQ_live X) (ownQ_so X))|].
      intros a s mo H. exists X. exact H.
    - intros _. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo _ rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
  Qed.
End L.
