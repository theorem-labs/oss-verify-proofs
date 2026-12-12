(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio Malloc PState KEv ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget LB_PStdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD DslPrimDFacts DslRunDFacts ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_LiveD () := KReplay.lz_vm "##QyI47Corelib7Numbers7BinNums1N00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec8DslMonad2MDI!ss[4Spec6PState!s,&!ti^6Malloc8ProgDeps4bptrI8!u_^Zlib2zt00!sld4zobj00!w[,4Init9Datatypes4list!sF?prod!sF/!xC4Z00I!xCc6D!wQ%ds!wQ&56Stdlib6NArith6BinNat1N2lt!yXhLogic6dspecL!swd5LiveD3atQ!sqkstQ!uy<4succK!|s?1C4!sb&9micromega;ZifyClasses;rew_iff_rev!xg25!v7$2eq!wJ>3add!sC<6of_nat!sF=to!sF1Z!sF+Int1Z3add!uS>Z01!sa<4of_N!uqB5mkrelC!uk77iff_sym!t-34Znat3N2Z7inj_iff!t1B6mkapp2!smA!u\0!w@21!u:Eapp!}h<3nat!x+/!vD2!wg'4!tm67nat_N_Z!sC9N_nat_Z!uO<9is_nonneg!tK<2leK!#48@1I!us5:ZM!u~,!sw$!|i$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6^<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF2!}]=8positive!t98!u/13Op201K!v>A1!v}<8B!uo&C!yN@CZ!sT$Checker_sou!wZ?bool00K!sFA1!t@A=!t@0C!zJ<4find!#4?+7!~C&9MorphismsNReflexive_partial_app_m!sF&!#;Ul5dassn!tY?:respectfu!#6A,7Program6Basics4flip!sD=impl!t1?@r!ud,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!xIgPrimD8mrep_aux!t~E<eq!uUO8symmetry!t$IS!sT%ic!#A`i<!uO'_stQ!#@Z73and!#E#?e!#:L=t!#;3;6inj_lt!#=AA7!#BH%!sMB9and!~/%!t>Be!#;8?3!sD@1!#;8E8!sJF5!sJF!#8EI5!#99F2!#7-;6option02!|7m4mrep".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(* ===================================================================== *)
(** ** Counting lemmas *)
(* ===================================================================== *)
Lemma zcount_app {A} (f : A -> bool) (l1 l2 : list A) : zcount f (l1 ++ l2) = zcount f l1 + zcount f l2.
Proof. unfold zcount. rewrite filter_app, zlen_app. reflexivity. Qed.
Lemma zcount_le_zlen {A} (f : A -> bool) (l : list A) : 0 <= zcount f l <= zlen l.
Proof. unfold zcount, zlen. induction l as [|x l IH]; cbn; [lia|]. destruct (f x); cbn; lia. Qed.

Lemma LRX_app X Y c : LRX (X ++ Y) c = LRX X c + LRX Y c.
Proof. unfold LRX. apply zcount_app. Qed.
Lemma n63X_app X Y : n63X (X ++ Y) = n63X X + n63X Y.
Proof. unfold n63X. apply zcount_app. Qed.
Lemma R63X_app X Y : R63X (X ++ Y) = R63X X + R63X Y.
Proof. unfold R63X. rewrite map_app, zsum_app. reflexivity. Qed.
Lemma LRX_nonneg X c : 0 <= LRX X c.  Proof. unfold LRX. apply zcount_le_zlen. Qed.
Lemma n63X_nonneg X : 0 <= n63X X.  Proof. unfold n63X. apply zcount_le_zlen. Qed.
Lemma R63X_nonneg X : 0 <= R63X X.
Proof. induction X as [|[p n] X IH]; [cbv; discriminate|]. rewrite R63X_cons. pose proof (bigb_nonneg n). lia. Qed.
Lemma LRX_le_len X c : LRX X c <= zlen X.  Proof. unfold LRX. apply zcount_le_zlen. Qed.

(** the smallest request of a class is below every request of that class *)
Lemma first_in_class_le : forall c fuel n0 t, n0 <= t < n0 + Z.of_nat fuel -> size_to_class t = c -> first_in_class c n0 fuel <= t.
Proof.
  intros c fuel. induction fuel as [|f IH]; intros n0 t Ht Hc; cbn [first_in_class]; [lia|].
  destruct (Z.eqb_spec (size_to_class n0) c) as [E|NE]; [lia|].
  assert (t <> n0) by (intros ->; congruence). apply IH; [lia| exact Hc].
Qed.
Lemma minreq_le : forall t, 1 <= t <= 140000 -> minreq (size_to_class t) <= t.
Proof. intros t Ht. unfold minreq. apply first_in_class_le; [rewrite Z2Nat.id; lia| reflexivity]. Qed.

(** m blocks' worth: if every class-c arena block is at least m bytes, m * (their count) <= the arena's total *)
Lemma arena_LRX_bound : forall (ar : list (bptr * Z)) c m,
  Forall (fun bt => 16 <= snd bt <= 16 + 65536) ar -> 0 < m ->
  (forall t, 16 <= t <= 16 + 65536 -> size_to_class t = c -> m <= t) ->
  m * LRX ar c <= arena_total ar.
Proof.
  intros ar c m Har Hm Hmin. induction ar as [|[p t] ar IH]; [replace (LRX [] c) with 0 by reflexivity; cbn [arena_total fold_right]; lia|].
  inversion Har as [|x l Ht Har']; subst. cbn in Ht. specialize (IH Har').
  rewrite LRX_cons. cbn [arena_total fold_right snd]. fold (arena_total ar).
  destruct (negb (MMAP_THRESHOLD <=? t) && (size_to_class t =? c)) eqn:E.
  - apply andb_prop in E. destruct E as [_ E]. apply Z.eqb_eq in E. specialize (Hmin t Ht E). nia.
  - lia.
Qed.

(** no arena block is big; their big-bytes are 0 *)
Lemma arena_R63X : forall (ar : list (bptr * Z)), Forall (fun bt => 16 <= snd bt <= 16 + 65536) ar -> R63X ar = 0 /\ n63X ar = 0.
Proof.
  intros ar Har. induction ar as [|[p t] ar IH]; [cbv; auto|].
  inversion Har as [|x l Ht Har']; subst. cbn in Ht. destruct (IH Har') as [A B].
  rewrite R63X_cons, n63X_cons, A, B. unfold bigb, MMAP_THRESHOLD. destruct (Z.leb_spec 131052 t); lia.
Qed.

(** the library's big bytes: at most [LIB_BIG_CAP] big blocks of at most [LIBREQ_MAX] bytes each *)
Lemma round_up_pg_mono : forall x y, 0 < x <= y -> round_up_pg x <= round_up_pg y.
Proof.
  intros x y Hxy. pose proof (round_up_pg_spec x) as [A B]. pose proof (round_up_pg_spec y) as [C D].
  apply Z.div_exact in B; [| lia]. apply Z.div_exact in D; [| lia].
  set (qx := round_up_pg x / 4096) in *. set (qy := round_up_pg y / 4096) in *. nia.
Qed.
Lemma bigb_mono : forall n m, 0 <= n <= m -> bigb n <= bigb m.
Proof.
  intros n m Hnm. unfold bigb. destruct (Z.leb_spec MMAP_THRESHOLD n), (Z.leb_spec MMAP_THRESHOLD m); try lia.
  - apply round_up_pg_mono. unfold IB, UNIT, MMAP_THRESHOLD in *. lia.
  - pose proof (round_up_pg_spec (m + IB + UNIT)). unfold IB, UNIT, MMAP_THRESHOLD in *. lia.
Qed.
Lemma lib_R63X : forall (bl : list (N * (bptr * Z))), Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) bl ->
  R63X (map snd bl) <= n63X (map snd bl) * bigb LIBREQ_MAX.
Proof.
  intros bl Hbl. induction bl as [|[k [p t]] bl IH]; [replace (R63X (map snd [])) with 0 by reflexivity; replace (n63X (map snd [])) with 0 by reflexivity; lia|].
  inversion Hbl as [|x l Ht Hbl']; subst. cbn in Ht. specialize (IH Hbl'). cbn [map snd].
  rewrite R63X_cons, n63X_cons. pose proof (n63X_nonneg (map snd bl)).
  unfold bigb at 1. destruct (Z.leb_spec MMAP_THRESHOLD t).
  - pose proof (bigb_mono t LIBREQ_MAX ltac:(lia)). unfold bigb at 1 in H1. rewrite (proj2 (Z.leb_le _ _) H0) in H1. nia.
  - lia.
Qed.

(**             LIBREQ_MAX = 32 + 2^23 (an 8 MiB inflate window), so a library block is at most 2049 pages;
    the room lemma's budget still closes: PHI Pdsl + 80 blocks + the caller's buffer is about 1.3e9 < LBUDGET *)
Lemma bigb_LIBREQ_MAX : bigb LIBREQ_MAX = 8392704.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** The room lemma *)
(* ===================================================================== *)
(** an arena request [16 + n] of a D-state within the live cap is admitted by the caps [Pdsl] whatever the library and the caller hold *)
Theorem zalloc_room : forall (d : DS) (X : list (bptr * Z)) n,
  dinv d -> lib_facts (d_blocks d) -> callerX X -> 0 <= n <= 65536 -> d_live d + (16 + n) <= ARENA_LIVE_MAX ->
  ROOMX (held d ++ X) Pdsl (16 + n) /\ 16 + n <= NREQ /\ PHI Pdsl + R63X (held d ++ X) + bigb (16 + n) <= LBUDGET.
Proof.
  intros d X n Hd [LS LC LB] (b & j & -> & Hj) Hn Hlive.
  pose proof (di_arena _ Hd) as Har. pose proof (di_live _ Hd) as Hl.
  pose proof (size_to_class_ok (16 + n) ltac:(unfold MMAP_THRESHOLD; lia)) as [Hc _].
  set (c := size_to_class (16 + n)) in *.
  assert (Hpow : 1 <= 2 ^ Z.of_nat j <= 1024).
  { split; [pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j)); lia| change 1024 with (2^10); apply Z.pow_le_mono_r; lia]. }
  unfold held. rewrite <- app_assoc. split; [| split].
  - (* ROOMX: small request *)
    split; [| unfold MMAP_THRESHOLD; lia]. intros _. fold c. rewrite !LRX_app.
    (* the arena: every class-c block is >= max 16 (minreq c) bytes, and so is 16+n *)
    set (m := Z.max 16 (minreq c)).
    assert (Hmin : forall t, 16 <= t <= 16 + 65536 -> size_to_class t = c -> m <= t).
    { intros t Ht Htc. subst m c. rewrite <- Htc. pose proof (minreq_le t ltac:(lia)). lia. }
    pose proof (arena_LRX_bound (d_arena d) c m Har ltac:(lia) Hmin) as HA.
    assert (Hm16 : m <= 16 + n) by (apply Hmin; [lia| reflexivity]).
    assert (HA' : m * (LRX (d_arena d) c + 1) <= ARENA_LIVE_MAX) by (rewrite <- Hl in HA; nia).
    assert (Hcap : LRX (d_arena d) c + 1 <= arena_cap c).
    { unfold arena_cap. fold m. apply Z.div_le_lower_bound; [lia|]. lia. }
    (* the library: at most LIB_CAP blocks of any class *)
    pose proof (LRX_le_len (map snd (d_blocks d)) c) as HLb. unfold zlen in HLb. rewrite length_map in HLb.
    (* the caller: one block *)
    assert (HX : LRX [(b, 65536 * 2 ^ Z.of_nat j)] c <= 1) by (rewrite LRX_cons; unfold LRX, zcount, zlen; cbn; destruct (_ && _); lia).
    unfold Pdsl. replace ((0 <=? c) && (c <? 48)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    unfold LIB_CAP, SLACK in *. lia.
  - unfold NREQ. lia.
  - (* big bytes: arena 0, library <= 40 * bigb LIBREQ_MAX, caller <= its buffer + a page; the request is small *)
    rewrite !R63X_app. destruct (arena_R63X _ Har) as [-> _].
    pose proof (lib_R63X _ LS) as HR. rewrite bigb_LIBREQ_MAX in HR.
    assert (HX : R63X [(b, 65536 * 2 ^ Z.of_nat j)] <= 2^26 + 4115).
    { rewrite R63X_cons. cbn [R63X zsum map fold_right]. pose proof (bigb_le (65536 * 2 ^ Z.of_nat j) (2^26) ltac:(lia)). cbv [R63X zsum map fold_right] ; lia. }
    assert (Hb0 : bigb (16 + n) = 0) by (unfold bigb, MMAP_THRESHOLD; destruct (Z.leb_spec 131052 (16 + n)); lia).
    rewrite Hb0, PHI_Pdsl_eq. unfold LIB_BIG_CAP, LBUDGET in *. lia.
Qed.

(* ===================================================================== *)
(** ** The three effect atoms in the live-byte logic *)
(* ===================================================================== *)
(** [QD X d] as an invariant for Spec/LB_PStdio's stdio lemmas *)
Lemma QD_minv X (d : DS) s mo : QD X d s mo -> minv mo /\ m_halted mo = None.  Proof. apply QI_minv. Qed.
Lemma QD_fds X (d : DS) s mo mo' : QD X d s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> QD X d s mo'.  Proof. apply QI_fds. Qed.
Lemma QD_live X (d : DS) s mo : QD X d s mo -> live mo <= LBUDGET.  Proof. apply QI_live. Qed.
Lemma QD_so X (d : DS) s mo v : QD X d s mo -> QD X d (set_so_ps v s) mo.  Proof. apply QI_set_so. Qed.

(** the spine's live-byte assertion: the D-state's blocks plus the caller's, under the caps, AND the caller's shape (one input
    buffer — a pure fact about [X], carried inside the assertion so that the lemma statements keep SpineFactsP's shape) *)
Definition QC (X : list (bptr * Z)) (d : DS) : assn PState := fun s mo => QD X d s mo /\ callerX X.
Lemma QC_live X (d : DS) s mo : QC X d s mo -> live mo <= LBUDGET.  Proof. intros [H _]. eapply QI_live. exact H. Qed.
Lemma QC_so X (d : DS) s mo v : QC X d s mo -> QC X d (set_so_ps v s) mo.  Proof. intros [H C]. split; [apply QI_set_so; exact H| exact C]. Qed.
Lemma QC_minv X (d : DS) s mo : QC X d s mo -> minv mo /\ m_halted mo = None.  Proof. intros [H _]. eapply QI_minv. exact H. Qed.
Lemma QC_fds X (d : DS) s mo mo' : QC X d s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> QC X d s mo'.
Proof. intros [H C] E Hm Hh. split; [eapply QI_fds; eauto| exact C]. Qed.

(** pointwise assertions, live-byte edition (cf. DslPrimDFacts [atG]/[resG]/[stG]) *)
Definition atQ (X : list (bptr * Z)) (d0 : DS) : dassn PState bptr zt zobj := fun d s mo => d = d0 /\ QC X d0 s mo.
Definition resQ {A} (X : list (bptr * Z)) (a1 : A) (d1 : DS) : A -> dassn PState bptr zt zobj :=
  fun a d s mo => a = a1 /\ d = d1 /\ QC X d1 s mo.
Definition stQ {A} (X : list (bptr * Z)) (K : DS -> Prop) : A -> dassn PState bptr zt zobj :=
  fun _ d s mo => K d /\ QC X d s mo.
Definition stQv {A} (X : list (bptr * Z)) (K : A -> DS -> Prop) : A -> dassn PState bptr zt zobj :=
  fun a d s mo => K a d /\ QC X d s mo.

Lemma QD_held : forall X (d d' : DS), held d' = held d -> forall s mo, QC X d s mo -> QC X d' s mo.
Proof. intros X d d' E s mo [H C]. unfold QC, QD. rewrite E. auto. Qed.

(** the caller's shape out of the precondition *)
Lemma atQ_cx : forall {A} (m : MDP A) X (d0 : DS) (Q : A -> dassn PState bptr zt zobj),
  (callerX X -> dspecL (atQ X d0) m Q) -> dspecL (atQ X d0) m Q.
Proof. intros A m X d0 Q H d s mo [-> [HQ HC]]. exact (H HC d0 s mo (conj eq_refl (conj HQ HC))). Qed.

(** structural rules *)
Lemma bind_Q : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr zt zobj) (a1 : A) (d1 : DS) (Q : B -> dassn PState bptr zt zobj),
  dspecL P m (resQ X a1 d1) -> dspecL (atQ X d1) (f a1) Q -> dspecL P (bindD m f) Q.
Proof.
  intros A B m f X P a1 d1 Q Hm Hf. eapply dspecL_bind; [exact Hm|].
  intros a d. apply mspecL_pointwise. intros s mo (-> & -> & HQ).
  eapply mspecL_pre; [exact (Hf d1)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HQ].
Qed.
Lemma conseq_Q : forall {A} (m : MDP A) X (d0 : DS) (a1 a2 : A) (d1 d2 : DS),
  dspecL (atQ X d0) m (resQ X a1 d1) -> a1 = a2 -> d1 = d2 -> dspecL (atQ X d0) m (resQ X a2 d2).
Proof. intros A m X d0 a1 a2 d1 d2 Hm -> ->. exact Hm. Qed.
Lemma pure_Q : forall {A} (f : DS -> A * DS) X (d0 : DS),
  held (snd (f d0)) = held d0 -> dspecL (atQ X d0) (pureD f) (resQ X (fst (f d0)) (snd (f d0))).
Proof.
  intros A f X d0 Hh. apply dspecL_pure. intros d s mo [-> HQ]. split; [reflexivity|]. split; [reflexivity|]. eapply QD_held; [exact Hh| exact HQ].
Qed.
Lemma modify_Q : forall (f : DS -> DS) X (d0 : DS), held (f d0) = held d0 -> dspecL (atQ X d0) (modify f) (resQ X tt (f d0)).
Proof. intros f X d0 Hh. unfold modify. apply dspecL_modify. intros d s mo [-> HQ]. split; [reflexivity|]. split; [reflexivity|]. eapply QD_held; eauto. Qed.
Lemma modify_Q' : forall (f : DS -> DS) X (d0 : DS),
  dspecL (fun d s mo => d = d0 /\ QC X (f d0) s mo) (modify f) (resQ X tt (f d0)).
Proof. intros f X d0. unfold modify. apply dspecL_modify. intros d s mo [-> HQ]. split; [reflexivity|]. split; [reflexivity| exact HQ]. Qed.
Lemma ret_Q : forall {A} (a : A) X (d0 : DS), dspecL (atQ X d0) (ret a) (resQ X a d0).
Proof. intros A a X d0. unfold ret. apply dspecL_ret. intros d s mo [-> HQ]. split; [reflexivity|]. split; [reflexivity| exact HQ]. Qed.
Lemma getD_Q : forall X (d0 : DS), dspecL (atQ X d0) getD (resQ X d0 d0).
Proof. intros X d0 d. unfold getD. apply mspecL_ret. intros s mo [-> HQ]. cbn. split; [reflexivity|]. split; [reflexivity| exact HQ]. Qed.
Lemma bind_stQ : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr zt zobj) (K : DS -> Prop) (Q : B -> dassn PState bptr zt zobj),
  dspecL P m (stQ X K) -> (forall a d1, K d1 -> dspecL (atQ X d1) (f a) Q) -> dspecL P (bindD m f) Q.
Proof.
  intros A B m f X P K Q Hm Hf. eapply dspecL_bind; [exact Hm|].
  intros a d. apply mspecL_pointwise. intros s mo [HK HQ].
  eapply mspecL_pre; [exact (Hf a d HK d)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HQ].
Qed.
Lemma bind_stQv : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr zt zobj) (K : A -> DS -> Prop) (Q : B -> dassn PState bptr zt zobj),
  dspecL P m (stQv X K) -> (forall a d1, K a d1 -> dspecL (atQ X d1) (f a) Q) -> dspecL P (bindD m f) Q.
Proof.
  intros A B m f X P K Q Hm Hf. eapply dspecL_bind; [exact Hm|].
  intros a d. apply mspecL_pointwise. intros s mo [HK HQ].
  eapply mspecL_pre; [exact (Hf a d HK d)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HQ].
Qed.
Lemma resQ_stQ : forall {A} (m : MDP A) X P (a1 : A) (d1 : DS) (K : DS -> Prop),
  dspecL P m (resQ X a1 d1) -> K d1 -> dspecL P m (stQ X K).
Proof. intros A m X P a1 d1 K Hm HK. eapply dspecL_post; [exact Hm|]. intros a d s mo (-> & -> & HQ). split; [exact HK| exact HQ]. Qed.
Lemma resQ_stQv : forall {A} (m : MDP A) X P (a1 : A) (d1 : DS) (K : A -> DS -> Prop),
  dspecL P m (resQ X a1 d1) -> K a1 d1 -> dspecL P m (stQv X K).
Proof. intros A m X P a1 d1 K Hm HK. eapply dspecL_post; [exact Hm|]. intros a d s mo (-> & -> & HQ). split; [exact HK| exact HQ]. Qed.
Lemma stQ_weaken : forall {A} (m : MDP A) X P (K K' : DS -> Prop),
  dspecL P m (stQ X K) -> (forall d, K d -> K' d) -> dspecL P m (stQ (A:=A) X K').
Proof. intros A m X P K K' Hm HK. eapply dspecL_post; [exact Hm|]. intros a d s mo [H1 H2]. split; [apply HK; exact H1| exact H2]. Qed.
Lemma stQv_weaken : forall {A} (m : MDP A) X P (K K' : A -> DS -> Prop),
  dspecL P m (stQv X K) -> (forall a d, K a d -> K' a d) -> dspecL P m (stQv X K').
Proof. intros A m X P K K' Hm HK. eapply dspecL_post; [exact Hm|]. intros a d s mo [H1 H2]. split; [apply HK; exact H1| exact H2]. Qed.

Lemma mrep_aux_stQ : forall {A} (f : N -> MDP A) X (Inv : N -> DS -> Prop) k i acc (d0 : DS),
  (forall j d, (i <= j < i + N.of_nat k)%N -> Inv j d -> dspecL (atQ X d) (f j) (stQ X (Inv (N.succ j)))) ->
  Inv i d0 -> dspecL (atQ X d0) (mrep_aux k i f acc) (stQ X (Inv (i + N.of_nat k)%N)).
Proof.
  intros A f X Inv k. induction k as [|k IH]; intros i acc d0 Hf H0; cbn [mrep_aux].
  - eapply resQ_stQ; [apply ret_Q|]. rewrite N.add_0_r. exact H0.
  - eapply bind_stQ; [apply Hf; [lia| exact H0]|]. intros y d1 H1.
    replace (i + N.of_nat (S k))%N with (N.succ i + N.of_nat k)%N by lia.
    apply IH; [| exact H1]. intros j d Hj. apply Hf. lia.
Qed.
Lemma mrep_stQ : forall {A} (f : N -> MDP A) X (Inv : N -> DS -> Prop) n (d0 : DS),
  (forall j d, (j < n)%N -> Inv j d -> dspecL (atQ X d) (f j) (stQ X (Inv (N.succ j)))) ->
  Inv 0%N d0 -> dspecL (atQ X d0) (mrep n f) (stQ X (Inv n)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_LiveD ()) [] "##O|p%1p%2p'2p200g0000S1!s-$NS11g001[S12g002iS13g0047S14g005=S15f1O5pB10!s`$6ES16g006eQ!sP$7ES17O2O1S18Q!sz$7cQ13Q14Q15O3S19p-0!sd%S1:!s/';Q10Q19!s+%g0094S1<f1f3O2f5f2f1O2g009PS1=Q12!sv+f9g00:aS1>f7f2O2f8f3O1g00;lS1?f9f7f6g00=7f3O1O1O3O8!t@%!s+%i201dpB1120i211j!s1$1f3g00=US1@!tE&>3S1Ag00>^S1B!uJ%?8S1CQ1@g00?US1Dg00@5S1E!t6%S1FO2S1Gf3O3S1HQ1BQ17g00@US1Ig00A2S1Jg00APS1K!sY$2S1LQ!s2&3g00AnS1M!v+$7!sd$0O1Q1K!so%O1!s?$0g00BS!s9%Q1Kf1!sI$f0O1O3!sZ%f1f0!st$C!s1%2O3i221ypB0122i231x!s1$3Q1GQ1Lg00CQS1N!t+%!tK'!s%%C!tL$!s%%Ig00D7S1OQ1@Q!u>$DXS1P!sN$JO2S1QQ1F!uC&g00E2S1Rg00EWS1S!s|-Dg00F6S1T!s{$7f0!tZ%g00FVS1UQ!vk%!sn&Q1R!sa$S!sd'E!s\$T!s_1G3S1Vf3!sZ+!tb%!w$+WO<O<OB!sG-WO<g00GPS1X!t|&H3S1YQ1J!s]-Z!x'%HOS1[g00HoS1\O1Q16Q1\!sZ$I[S1]Q17!yE&J9S1^!wn$g00JWS1_g00K;S1`!s;'KfS1ag00LES1bQ1bg00LeS1cg00MES1d!t?%N0S1e!s1&S!v|,fg00O6S1g!sA%OYS1hO2S1i!xY$P>Q1iO4g00PeS1jO7g00QEQ!tJ&Q1cO2S1kg00Qgf0f2Q1Pg00RYS1lg00S9S1mO2!yT$!s6$Yf0f2O2Q1mO3dg00TE!tV%f1O3O4S1ni244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wx$7!{C'7Q1IQ1Jf0O2f0O3!}<$7f0Q1Kf5O1O1i287__arith!sm$8i294cstr!s4$9O4Q!|r&0!zg$@Q1DQ1Ef4!~Q$2f4!v7$TdS1oQ11!#3E-Q16f9O1O5S1p!s2&g00U_!sJ/O4S1q!#4U&rp-0i2:1Q!tr$:S1s!tF$pO1S1tg00VoS1uQ!sM$!s?$rO1S1vg00WVp-0!s%%g00X4S1wO4S1xO4S1yQ!#5'0!tX&Q1>f7f4O2S1zO6Q1oQ1qQ!tv%:O1Q!tc,{!#6O$12!#6L'|!tK$qO1S1}Q1u!s\$sQ1tQ1yO4S1~!t?9O5S2!tl$RS21!t;$!vK4:O1O!s/$;!tP/22!tP2!s>'3!tK$qQ1|Q1}Q1~O4S24g00Y?S25Q23Q!s4$Z5S26!sM'~Q26!t~'y!s2$!vk%xg00Zl!s1$wg00[]O3O4!s$$3Q20O4Q1zg00\NS27!sq$zO2O8g00]:!#8~0Q1Ef5O1Q1@f8Q1[!un$9S28Q27Q1pQ28O2Q1?!v0&f7f6!zA$3!s:1!y}0!za$O2S29O1S2:O3!wq$8Q1:Q1{i2;1K!v9$;S2;!w]$8O1S2<!v8$:Q1r!s:$:O1S2=Q1vO4S2>!t;,O1S2?Q21!sv&22!sq%!v~'@!sl$8Q2;Q2<Q2>O4S2AQ25Q2@Q2A!v\$!sC%>!s2$!t=%vg00^MS2!z]%!va'?O4f7!u{$8f7O2!un%Q2:!tK$;!t6$0!sh$!#:'%2=O4S2CQ25Q1;Q2C!t/$!sH$2=Q2!uI%O4O3f6f5Q29g00_<!sG$!sf%g00_g!sp&9f5f0O6O7O;O;i2<5lemmapB012<f0g00`Vf8!wQ%!~5&!wC$[f8O1f3!#>q'ajS2Dg00bES2EQ!#=S$Q1<f1!wt06!wt%O2!#??&Q1AQ1<f2f7O2g00baS2FQ1Kf2!#9r$7O!sm$!#<z'<Q1KQ2Fg00c=S2Gf2!sR+!#9c&2!x|%Hf7!sf&!sA,!ss$S2IO<g00c]Q2DQ!ty%2O2S2J!tV$!t|07!xq%KO2S2LO2S2MO2Q2DQ!#:A'!t;&NQ!u'-I!sB&7!u_'S2Og00dDQ2JQ2MQ!sT7!#<4'!s10K!tO'PO1S2QO2S2R!v+/2!#<t$Yg00dm!#>L$Q1Q!v2,2HO<!vZ5Q!vU/2HQ2LQ2RQ!#?^EQ!#?Y&Q1QQ2KQ2QQ1RQ!#?;0Q!#?62Q!#?1$7O1Q2P!#?,EQ1V!x$,2I!#>q$O<O6f0O4Q2OQ!#>i$Q1ZQ1X!#7N$!wS'9O1O2p-!t[+[Q!#>g1eM!s>$]Q1!#F+$!s:$kQ17O1O4Q!#>s+fI!#=G+aQ1b!s%$cg00fm!s?:gQ!s?7f4O6Q1_!sA7Q1d!tZ$ig00h5S2SQ1e!s7$fQ!#?@&h\Q1h!yv%TO3O4Q1jO7O7g00iAQ1bO1!t%CQ2SQ2T!s_'8Q1kQ1n!#>h$!#>\$!#>S$!#>K$i2=4__x2!s4$=i2>4__p!#>g$>!vr,2Df2Q2Ff0!#>q%!{H&Q2Ff1f2O2!#9v'127!s+$=!s+$>f0!wm,6!~1%K!#:c$!s6$f3O4!#?A&?5cstr0!s5$?!#?H$i2@3Hj!s9%@O4O3i2A2Hj!tk$A!s+$!yS%1f1O:O2i2B1H!sS$B!#<X5!vL$>f5f2O2g00ic!#:?/7f3f6O7!#8Q%7O1f5f4!#J5$O8ei2C2H!t:%Ci2D2Hf!s2$Di2E2d!s>%Ei2F1n!s1$Fi2G3Inv!s3$Gi2H1X!s1$Hi2I1!s`%Ii2J1!u9%Jo").
Qed.

(** the effect atoms *)
Lemma emitD_L : forall X (d0 : DS) bs, dspecL (atQ X d0) (emitD ps_so set_so_ps bs) (resQ X tt d0).
Proof.
  intros X d0 bs. unfold emitD, atQ, resQ.
  eapply dspecL_post; [apply dspecL_liftP_pt; apply (stdout_fwritex_L LBUDGET (QC X d0) (QC_live X d0) (QC_so X d0))|].
  intros [] d s mo [-> HQ]. auto.
Qed.

Lemma dsl_vnote_v_L : forall L X (d0 : DS) fold line,
  dspecL (atQ X d0) (dsl_vnote_v ps_so set_so_ps L fold line) (resQ X tt (vnote_upd L fold line d0)).
Proof.
  intros L X d0 fold line. unfold dsl_vnote_v.
  eapply bind_Q; [apply getD_Q|].
  eapply bind_Q; [apply modify_Q; reflexivity|].
  unfold vnote_upd. destruct (d_terse d0) eqn:Et.
  - apply ret_Q.
  - destruct (Z.of_N (DSL_OUT_MAX L) <? d_out_written d0 + zlength (note_clip L line)) eqn:Ec.
    + apply ret_Q.
    + eapply bind_Q; [apply modify_Q; reflexivity|]. cbn [d_out_written d_out d_digest d_out_bytes sd_out_bytes sd_digest].
      eapply conseq_Q; [apply emitD_L| reflexivity|].
      destruct d0; reflexivity.
Qed.

Lemma free_blocksD_L : forall (bs : list (bptr * Z)) Y (d0 : DS) (C : Prop),
  dspecL (fun d s mo => d = d0 /\ QI (bs ++ Y) Pdsl s mo /\ C) (free_blocksD raw_free bs) (fun _ d s mo => d = d0 /\ QI Y Pdsl s mo /\ C).
Proof.
  induction bs as [|[p t] bs IH]; intros Y d0 C; cbn [free_blocksD app].
  - unfold ret, retD. apply dspecL_ret. intros d s mo [-> HQ]. auto.
  - eapply dspecL_bind.
    + apply (dspecL_liftP_pt _ d0 _ (fun _ s mo => QI (bs ++ Y) Pdsl s mo /\ C)). apply mspecL_pure. intros HC.
      eapply mspecL_post; [apply (raw_free_L (bs ++ Y) Pdsl p t)|]. intros a s mo H. split; [exact H| exact HC].
    + intros [] d. cbn. apply IH.
Qed.

Lemma arena_releaseD_L : forall X (d0 : DS),
  dspecL (atQ X d0) (arena_releaseD raw_free) (fun _ d s mo => d = d0 /\ QI (map snd (d_blocks d0) ++ X) Pdsl s mo /\ callerX X).
Proof.
  intros X d0. unfold arena_releaseD. eapply bind_Q; [apply getD_Q|].
  eapply dspecL_pre; [apply (free_blocksD_L (d_arena d0) (map snd (d_blocks d0) ++ X) d0 (callerX X))|].
  intros d s mo [-> [HQ HC]]. split; [reflexivity|]. unfold QD, held in HQ. rewrite <- app_assoc in HQ. auto.
Qed.

Lemma summary_clear_L : forall X (d0 : DS),
  dspecL (fun d s mo => d = d0 /\ QI (map snd (d_blocks d0) ++ X) Pdsl s mo /\ callerX X)
         (modify (fun d => sd_live (sd_arena d []) 0)) (resQ X tt (sd_live (sd_arena d0 []) 0)).
Proof.
  intros X d0. unfold modify. apply dspecL_modify. intros d s mo [-> [HQ HC]]. split; [reflexivity|]. split; [reflexivity|].
  unfold QC, QD, held. destruct d0; cbn. auto.
Qed.

(** the arena request: refused by the caps (no call) or granted; under [dinv] + the library's facts + the caller's shape the malloc
    node is admitted ([zalloc_room]) *)
Lemma dsl_zalloc_L : forall X (d0 : DS) n, dinv d0 -> lib_facts (d_blocks d0) ->
  dspecL (atQ X d0) (dsl_zalloc raw_malloc Lz n)
         (fun b d s mo => (b = false /\ zalloc_ok Lz n d0 = false /\ d = d0 /\ QC X d0 s mo)
                       \/ (b = true /\ zalloc_ok Lz n d0 = true /\ exists p, d = zalloc_push Lz n p d0 /\ QC X (zalloc_push Lz n p d0) s mo)).
Proof.
  intros X d0 n Hd HL. apply atQ_cx. intros HX. unfold dsl_zalloc, zalloc_ok.
  eapply bind_Q; [apply getD_Q|].
  destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1; [| assert (n <= DSL_BUF_MAX Lz)%N by (apply N.ltb_ge in E1; exact E1)].
  { eapply dspecL_post; [apply ret_Q|]. intros b d s mo (-> & -> & HQ). left. auto. }
  destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live d0) + (DSL_ARENA_HDR Lz + n))%N eqn:E2.
  { eapply dspecL_post; [apply ret_Q|]. intros b d s mo (-> & -> & HQ). left. auto. }
  apply N.ltb_ge in E2. pose proof (vw_live _ (di_wf _ Hd)) as Hlv.
  assert (Hn' : 0 <= Z.of_N n <= 65536) by (cbv [DSL_BUF_MAX Lz] in H; lia).
  assert (Hroom : d_live d0 + (16 + Z.of_N n) <= ARENA_LIVE_MAX) by (unfold ARENA_LIVE_MAX; cbv [DSL_LIVE_MAX DSL_ARENA_HDR Lz] in E2; lia).
  destruct (zalloc_room d0 X (Z.of_N n) Hd HL HX Hn' Hroom) as (R1 & R2 & R3).
  eapply dspecL_bind.
  { eapply dspecL_liftP_pt. eapply mspecL_pre; [apply (raw_malloc_LQ (held d0 ++ X) Pdsl (Z.of_N (DSL_ARENA_HDR Lz + n))); lia|].
    intros s mo [HQ _]. cbv [DSL_ARENA_HDR Lz]. rewrite N2Z.inj_add. cbn [Z.of_N]. change (Z.pos (xO (xO (xO (xO xH))))) with 16.
    split; [exact HQ|]. split; [exact R1|]. split; [exact R2| exact R3]. }
  intros [p|].
  - eapply dspecL_pre.
    + eapply bind_Q; [apply (modify_Q' _ X d0)|].
      eapply dspecL_post; [apply ret_Q|]. intros b d s mo (-> & -> & HQ). right. split; [reflexivity|]. split; [reflexivity|].
      exists p. split; [reflexivity| exact HQ].
    + intros d s mo [-> [HQ _]]. split; [reflexivity|]. split; [| exact HX]. revert HQ. unfold QD, held, zalloc_push. destruct d0; cbn -[Z.of_N Z.add N.add QI].
      cbv [DSL_ARENA_HDR Lz]. rewrite N2Z.inj_add. intros HQ. exact HQ.
  - (* the refused answer: the VM halts (unrD) — harmless in the live-byte logic *)
    eapply dspecL_pre; [apply dspecL_unr|]. intros d s mo H0. exact I.
Qed.
