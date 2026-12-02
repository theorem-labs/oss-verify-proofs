(* [comment removed for export]

 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic DslPrimDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslRunD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(** ** The unreached walk is pure: its closed form ([uloop_fun]) and its fuel      *)
(* ------------------------------------------------------------------------- *)
Section UnreachedPure.
  Context {St ptr T H : Type}.
  #[local] Abbreviation DS := (dstate ptr T H).
  Implicit Types (d : DS).

  (** one header step of dsl_unreached: (is it a missed check?, the D-state with pc = frame_end) *)
  Definition ustep_fun d : bool * DS :=
    let '(raw, pc', fe') := hdrZ (d_prog d) (d_pc d) in
    let d1 := sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe' in
    let b := znth (d_prog d1) (d_pc d1) in
    let hit := (raw =? DSL_OP_VM) && ((d_fe d1 =? d_pc d1) || negb ((b =? DSL_VOP_SNAP) || (b =? DSL_VOP_ALLOCS))) in
    (hit, sd_pc d1 (d_fe d1)).

  Fixpoint uloop_fun (fuel : nat) (n : Z) d : option (Z * DS) :=
    if d_pc d <? zlength (d_prog d) then
      match fuel with
      | O => None
      | S f => let '(hit, d1) := ustep_fun d in uloop_fun f (if hit then n + 1 else n) d1
      end
    else Some (n, d).

  (** (stated pointwise in the program state [s]: the monad's laws hold up to it) *)
  Lemma unreached_stepD_eq : forall d s, @unreached_stepD St ptr T H d s = Monad.mret (ustep_fun d) s.
  Proof.
    intros d s. unfold unreached_stepD, ustep_fun, frame_hdrD, bindD, pureD, getD, modify, modifyD, ret, retD.
    rewrite Monad.mbind_mret. cbn [fst snd]. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'].
    rewrite !Monad.mbind_mret. cbn [fst snd]. reflexivity.
  Qed.

  Lemma unreached_loopD_eq : forall fuel n d s,
    @unreached_loopD St ptr T H fuel n d s = match uloop_fun fuel n d with Some r => Monad.mret r s | None => Monad.munr s end.
  Proof.
    induction fuel as [|f IH]; intros n d s; cbn [unreached_loopD uloop_fun].
    - unfold bindD, getD. rewrite Monad.mbind_mret. cbn [fst snd]. destruct (d_pc d <? zlength (d_prog d)); reflexivity.
    - unfold bindD at 1. unfold getD. rewrite Monad.mbind_mret. cbn [fst snd]. destruct (d_pc d <? zlength (d_prog d)); [| reflexivity].
      unfold bindD at 1. unfold Monad.mbind. rewrite unreached_stepD_eq. unfold Monad.mret at 1. cbn [ebind fst snd].
      destruct (ustep_fun d) as [hit d1]. cbn [fst snd]. apply IH.
  Qed.

  (** every step moves pc forward by at least the op byte, and never past the end (bytes are bytes: a length byte is >= 0) *)
  Lemma znth_range : forall l i, Forall (fun b => 0 <= b < 256) l -> 0 <= znth l i < 256.
  Proof.
    intros l i Hl. unfold znth. destruct (i <? 0); [lia|].
    destruct (nth_in_or_default (Z.to_nat i) l 0) as [Hin| ->]; [| lia].
    rewrite Forall_forall in Hl. apply Hl. exact Hin.
  Qed.

  Lemma fetchZ_pc : forall prog pc, 0 <= pc -> Forall (fun b => 0 <= b < 256) prog ->
    let '(b, p) := fetchZ prog pc in pc <= p <= Z.max pc (zlength prog) /\ (pc < zlength prog -> p = pc + 1) /\ 0 <= b < 256.
  Proof.
    intros prog pc Hpc HB. unfold fetchZ. destruct (Z.ltb_spec pc (zlength prog)).
    - pose proof (znth_range prog pc HB). repeat split; lia.
    - repeat split; lia.
  Qed.

  Lemma hdrZ_pc : forall prog pc, 0 <= pc < zlength prog -> Forall (fun b => 0 <= b < 256) prog ->
    let '(raw, p, fe) := hdrZ prog pc in pc + 1 <= p /\ p <= fe <= zlength prog /\ 0 <= raw < 256.
  Proof.
    intros prog pc Hpc HB. unfold hdrZ.
    pose proof (fetchZ_pc prog pc ltac:(lia) HB) as F1. destruct (fetchZ prog pc) as [raw p1]. destruct F1 as (F1a & F1b & F1c). specialize (F1b ltac:(lia)).
    pose proof (fetchZ_pc prog p1 ltac:(lia) HB) as F2. destruct (fetchZ prog p1) as [lenb p2]. destruct F2 as (F2a & _ & F2c).
    destruct (lenb =? 255).
    - pose proof (fetchZ_pc prog p2 ltac:(lia) HB) as F3. destruct (fetchZ prog p2) as [lo p3]. destruct F3 as (F3a & _ & F3c).
      pose proof (fetchZ_pc prog p3 ltac:(lia) HB) as F4. destruct (fetchZ prog p3) as [hi p4]. destruct F4 as (F4a & _ & F4c).
      destruct (Z.leb_spec (lo + 256 * hi) (zlength prog - p4)); repeat split; lia.
    - destruct (Z.leb_spec lenb (zlength prog - p2)); repeat split; lia.
  Qed.

  Lemma ustep_fun_pc : forall d, 0 <= d_pc d < zlength (d_prog d) -> Forall (fun b => 0 <= b < 256) (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    d_pc d + 1 <= d_pc d1 <= zlength (d_prog d) /\ d_prog d1 = d_prog d /\ (0 <= d_op_off d1 < d_pc d1 /\ d_pc d1 = d_fe d1).
  Proof.
    intros d Hpc HB. unfold ustep_fun. pose proof (hdrZ_pc (d_prog d) (d_pc d) Hpc HB) as Hh.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe]. destruct d; cbn in *. split; [lia|]. split; [reflexivity| lia].
  Qed.

  (** [length prog] steps suffice from any pc >= 0 (each step eats at least one byte) *)
  Lemma uloop_fun_total : forall fuel n d, Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
    (Z.to_nat (zlength (d_prog d) - d_pc d) <= fuel)%nat -> exists r, uloop_fun fuel n d = Some r.
  Proof.
    induction fuel as [|f IH]; intros n d HB Hpc Hf; cbn [uloop_fun].
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))); [exfalso; lia| eexists; reflexivity].
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))); [| eexists; reflexivity].
      pose proof (ustep_fun_pc d ltac:(lia) HB) as Hs. destruct (ustep_fun d) as [hit d1]. destruct Hs as (Hs & Hp & _).
      apply IH; [rewrite Hp; exact HB| lia| rewrite Hp; lia].
  Qed.

  (** what the walk does NOT change, and where the cursor ends *)
  Record uf (d d' : DS) : Prop := mkUf {
    uf_eq : d' = sd_fe (sd_op_off (sd_pc d (d_pc d')) (d_op_off d')) (d_fe d');
    uf_pc : d_pc d <= d_pc d' <= Z.max (d_pc d) (zlength (d_prog d));
    uf_cur : d' = d \/ (0 <= d_op_off d' < d_pc d' /\ d_pc d' = d_fe d' /\ d_fe d' <= zlength (d_prog d)) }.
  Lemma uloop_fun_frame : forall fuel n d n' d', Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
    uloop_fun fuel n d = Some (n', d') -> uf d d' /\ n <= n' <= n + Z.of_nat fuel /\ zlength (d_prog d) <= d_pc d' .
  Proof.
    induction fuel as [|f IH]; intros n d n' d' HB Hpc E; cbn [uloop_fun] in E.
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))); [discriminate|]. inversion E; subst. split; [| lia].
      constructor; [destruct d'; reflexivity| lia| left; reflexivity].
    - destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))).
      + pose proof (ustep_fun_pc d ltac:(lia) HB) as Hs. destruct (ustep_fun d) as [hit d1] eqn:Eu. destruct Hs as (Hs & Hp & Hc).
        destruct (IH _ _ _ _ ltac:(rewrite Hp; exact HB) ltac:(lia) E) as ([E1 P1 C1] & N1 & L1).
        rewrite Hp in P1, L1, C1. split; [| destruct hit; lia].
        constructor; [| lia|].
        * rewrite E1. unfold ustep_fun in Eu. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe]. inversion Eu; subst. destruct d; reflexivity.
        * right. destruct C1 as [->|C1]; lia.
      + inversion E; subst. split; [| lia]. constructor; [destruct d'; reflexivity| lia| left; reflexivity].
  Qed.
End UnreachedPure.

Section Inst.
  Context {T H : Type}.
  #[local] Abbreviation DS := (dstate bptr T H).
  #[local] Abbreviation MDP := (DslMonad.MD PState bptr T H).
  Implicit Types (d : DS).

  (* ----------------------------------------------------------------- *)
  (** *** releasing blocks *)
  (* ----------------------------------------------------------------- *)
  Lemma free_blocksD_G : forall (bs : list (bptr * Z)) Y (d0 : DS),
    dspecP (fun d s mo => d = d0 /\ GI (map fst bs ++ Y) s mo) (free_blocksD raw_free bs) (fun _ d s mo => d = d0 /\ GI Y s mo).
  Proof.
    induction bs as [|[p t] bs IH]; intros Y d0; cbn [free_blocksD map fst app].
    - unfold ret, retD. apply dspecP_ret. intros d s mo [-> HG]. auto.
    - eapply dspecP_bind.
      + apply dspecP_liftP_pt. apply (raw_free_specP (map fst bs ++ Y) Gso p frame_ok_Gso).
      + intros [] d. apply mspecP_pointwise. intros s mo [-> HG]. eapply mspecP_pre; [exact (IH Y d0 d0)|]. intros s' mo' [-> ->]. auto.
  Qed.

  (** after the free loop the D-state still lists the (freed) arena blocks; the ownership assertion no longer has them:
      this is the one place the two are out of step, until [summaryD]'s first [modify] clears [d_arena] *)
  Lemma arena_releaseD_G : forall X (d0 : DS),
    dspecP (atG X d0) (arena_releaseD raw_free)
           (fun _ d s mo => d = d0 /\ GI (map (fun b => fst (snd b)) (d_blocks d0) ++ X) s mo).
  Proof.
    intros X d0. unfold arena_releaseD. eapply bind_G; [apply getD_G|].
    eapply dspecP_pre; [apply (free_blocksD_G (d_arena d0) (map (fun b => fst (snd b)) (d_blocks d0) ++ X) d0)|].
    intros d s mo [-> HG]. split; [reflexivity|]. rewrite dheld_app, <- app_assoc in HG. exact HG.
  Qed.

  Lemma summary_clear_G : forall X (d0 : DS),
    dspecP (fun d s mo => d = d0 /\ GI (map (fun b => fst (snd b)) (d_blocks d0) ++ X) s mo)
           (modify (fun d => sd_live (sd_arena d []) 0)) (resG X tt (sd_live (sd_arena d0 []) 0)).
  Proof.
    intros X d0. unfold modify. apply dspecP_modify. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|].
    rewrite dheld_app. destruct d0; cbn. exact HG.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** predicate-style posts and loop combinators *)
  (* ----------------------------------------------------------------- *)
  (** "some D-state satisfying K, owning its blocks" *)
  Definition stG {A} (X : list bptr) (K : DS -> Prop) : A -> dassn PState bptr T H :=
    fun _ d s mo => K d /\ GI (dheld d ++ X) s mo.

  Lemma bind_stG : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr T H) (K : DS -> Prop) (Q : B -> dassn PState bptr T H),
    dspecP P m (stG X K) -> (forall a d1, K d1 -> dspecP (atG X d1) (f a) Q) -> dspecP P (bindD m f) Q.
  Proof.
    intros A B m f X P K Q Hm Hf. eapply dspecP_bind; [exact Hm|].
    intros a d. apply mspecP_pointwise. intros s mo [HK HG].
    eapply mspecP_pre; [exact (Hf a d HK d)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HG].
  Qed.

  Lemma resG_stG : forall {A} (m : MDP A) X P (a1 : A) (d1 : DS) (K : DS -> Prop),
    dspecP P m (resG X a1 d1) -> K d1 -> dspecP P m (stG X K).
  Proof. intros A m X P a1 d1 K Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo (-> & -> & HG). split; [exact HK| exact HG]. Qed.

  Lemma stG_weaken : forall {A} (m : MDP A) X P (K K' : DS -> Prop),
    dspecP P m (stG X K) -> (forall d, K d -> K' d) -> dspecP P m (stG (A:=A) X K').
  Proof. intros A m X P K K' Hm HK. eapply dspecP_post; [exact Hm|]. intros a d s mo [H1 H2]. split; [apply HK; exact H1| exact H2]. Qed.

  (** [mrep n f] with an index-dependent invariant *)
  Lemma mrep_aux_stG : forall {A} (f : N -> MDP A) X (Inv : N -> DS -> Prop) k i acc (d0 : DS),
    (forall j d, (i <= j < i + N.of_nat k)%N -> Inv j d -> dspecP (atG X d) (f j) (stG X (Inv (N.succ j)))) ->
    Inv i d0 -> dspecP (atG X d0) (mrep_aux k i f acc) (stG X (Inv (i + N.of_nat k)%N)).
  Proof.
    intros A f X Inv k. induction k as [|k IH]; intros i acc d0 Hf H0; cbn [mrep_aux].
    - eapply resG_stG; [apply ret_G|]. rewrite N.add_0_r. exact H0.
    - eapply bind_stG; [apply Hf; [lia| exact H0]|]. intros y d1 H1.
      replace (i + N.of_nat (S k))%N with (N.succ i + N.of_nat k)%N by lia.
      apply IH; [| exact H1]. intros j d Hj. apply Hf. lia.
  Qed.

  Lemma mrep_stG : forall {A} (f : N -> MDP A) X (Inv : N -> DS -> Prop) n (d0 : DS),
    (forall j d, (j < n)%N -> Inv j d -> dspecP (atG X d) (f j) (stG X (Inv (N.succ j)))) ->
    Inv 0%N d0 -> dspecP (atG X d0) (mrep n f) (stG X (Inv n)).
  Proof.
    intros A f X Inv n d0 Hf H0. unfold mrep. replace n with (0 + N.of_nat (N.to_nat n))%N at 2 by lia.
    apply mrep_aux_stG; [| exact H0]. intros j d Hj. apply Hf. lia.
  Qed.
End Inst.
