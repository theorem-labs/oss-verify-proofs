(*        (seat of             )           , a trial build in my own tree F/trial/tf4, UNREAD: THE MODEL's want_def KEEPS
   V's BIT RESERVOIR ([d_nbits]). A MODEL-LEVEL fact (no machine state, no image, no hypothesis), in the form
   [BudLift.implM_tall_and] joins to a site's post (            's        of          ,
                                                                                                                 ; the
   template is        's BudKeepD.KH / BudKeepB.dT_want_def, which walk the same model computation for the handle table
   and the budget).
     [KN m]: the program m keeps [d_nbits] ([BudKeepD.dT], every leaf).
     [KN_want_def]: [ZArmsGen.want_def] is KN. The only model primitive that writes [d_nbits] is [DslPrimD.dsl_flag]
       (DslPrimD.v l.89-90), and want_def runs none: dsl_hget (a choice and a pure scan), the stream's arena grant, five
       choices, the zmodel lift of deflateInit2_ (its replay of mallocs and frees), the note, dsl_hput (a choice, the
       cleared slot's destructor, the handle store).
   USE, at a want_def call whose entry state is d (       's site statement WD stays word for word):
     eapply implMD_bind.
     { eapply BudLift.implM_tall_and; [ <the site WD> | exact (KN_want_def raw_malloc raw_free ps_so set_so_ps _ d st eq_refl) ]. }
     cbv beta. intros w d2 st2 ms2 [PO2 NB2].      (* NB2 : d_nbits d2 = d_nbits d *)
   FIRST EDITION. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Logic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

  (** the program keeps V's bit count *)
  Definition KN {A} (m : MD A) : Prop := forall n : Z, dT (fun d : DS => d_nbits d = n) m (fun _ d => d_nbits d = n).

  Lemma KN_ret : forall {A} (a : A), KN (retD a).
  Proof. intros A a n. apply dT_ret. auto. Qed.
  Lemma KN_bind : forall {A B} (m : MD A) (f : A -> MD B), KN m -> (forall a, KN (f a)) -> KN (bindD m f).
  Proof. intros A B m f Hm Hf n. eapply dT_bind; [exact (Hm n)| intros a; exact (Hf a n)]. Qed.
  Lemma KN_get : KN getD.
  Proof. intros n. apply dT_get. auto. Qed.
  Lemma KN_modify : forall f, (forall d : DS, d_nbits (f d) = d_nbits d) -> KN (modifyD f).
  Proof. intros f Hf n. apply dT_modify. intros d E. rewrite Hf. exact E. Qed.
  Lemma KN_pure : forall {A} (f : DS -> A * DS), (forall d, d_nbits (snd (f d)) = d_nbits d) -> KN (pureD f).
  Proof. intros A f Hf n. apply dT_pure. intros d E. rewrite Hf. exact E. Qed.
  Lemma KN_liftP : forall {A} (ma : Monad.M St A), KN (liftP ma).
  Proof. intros A ma n. apply dT_liftP. auto. Qed.
  Lemma KN_unr : forall {A}, KN (unrD (A:=A)).
  Proof. intros A n. apply dT_unr. Qed.
  Lemma KN_if : forall {A} (b : bool) (m1 m2 : MD A), KN m1 -> KN m2 -> KN (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
End Logic.

(** the side goals of [KN_modify] / [KN_pure]: a record update off the bit count, through the program's matches *)
Ltac kn_side :=
  intros; cbn beta iota zeta;
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match ?x with _ => _ end] => destruct x
         end; reflexivity.
Ltac kn_step :=
  first [ apply KN_ret | apply KN_bind; [| intros] | apply KN_get | apply KN_liftP | apply KN_unr | apply KN_if
        | apply KN_modify; kn_side | apply KN_pure; kn_side
        | lazymatch goal with |- KN (match ?x with _ => _ end) => destruct x end ].

Section Prims.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable L : dsl_limits.

  (* the cursor *)
  Lemma KN_u8 : KN (dsl_u8 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold dsl_u8. kn_step. Qed.
  Lemma KN_choice : forall n, KN (dsl_choice (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. unfold dsl_choice, DslPrimD.ret. repeat first [apply KN_u8 | kn_step]. Qed.

  (* the arena *)
  Lemma KN_zalloc : forall n, KN (dsl_zalloc (T:=zt) (H:=zobj) dmalloc L n).
  Proof. intros n. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify. repeat kn_step. Qed.

  (* the output *)
  Lemma KN_vnote_v : forall fold line, KN (dsl_vnote_v (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L fold line).
  Proof. intros fold line. unfold dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. repeat kn_step. Qed.
  Lemma KN_note : forall line, KN (dsl_note (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L line).
  Proof. intros line. apply KN_vnote_v. Qed.

  (* the handle reads *)
  Lemma KN_handle_at : forall slot, KN (handle_at (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) slot).
  Proof. intros slot. unfold handle_at. kn_step. Qed.
  Lemma KN_hget : forall kind, KN (dsl_hget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L kind).
  Proof. intros kind. unfold dsl_hget. repeat first [apply KN_choice | kn_step]. Qed.

  (* the zmodel lift and the destructors *)
  Lemma KN_replay : forall log, KN (replayD (T:=zt) (H:=zobj) dmalloc dfree log).
  Proof.
    induction log as [|[b req|t|b] log IH]; cbn [replayD]; unfold DslPrimD.ret, DslPrimD.modify.
    - kn_step.
    - repeat first [exact IH | kn_step].
    - exact IH.
    - repeat first [exact IH | kn_step].
  Qed.
  Lemma KN_zlift : forall {A} req garb (m : zhooks zghost -> SM zghost A),
    KN (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree req garb m).
  Proof.
    intros A req garb m. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply KN_bind; [apply KN_get| intros d]. destruct (m _ _) as [[a g]|bs k|code|k]; repeat first [apply KN_replay | kn_step].
  Qed.
  Lemma KN_kill : forall kind p n,
    KN (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) kind p n).
  Proof.
    intros kind p n. unfold z_killD, zkillD_def, zkillD_inf, DslPrimD.ret.
    destruct p as [[bs|bs|z ds|z st]|]; repeat first [apply KN_zlift | kn_step].
  Qed.

  (* the handle writes *)
  Lemma KN_hclear : forall slot, KN (dsl_hclear (St:=St) (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)) slot).
  Proof.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KN_bind; [apply KN_handle_at| intros e].
    apply KN_if; [apply KN_ret|].
    apply KN_bind; [apply KN_modify; kn_side| intros _].
    apply KN_kill.
  Qed.
  Lemma KN_hput : forall kind p n,
    KN (dsl_hput (St:=St) L (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)) kind p n).
  Proof.
    intros kind p n. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KN_bind; [apply KN_choice| intros slot].
    apply KN_bind; [apply KN_hclear| intros _].
    apply KN_bind; [apply KN_modify; kn_side| intros _].
    apply KN_ret.
  Qed.
End Prims.

Section WantDef.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  (** THE MODEL's want_def KEEPS THE BIT COUNT: for every n, from a state with [d_nbits d = n] every leaf has it *)
  Lemma KN_want_def : KN (want_def dmalloc dfree get_so set_so).
  Proof.
    unfold want_def, DslPrimD.ret, znote. cbv zeta.
    apply KN_bind; [apply KN_hget| intros g]. destruct g as [[slot e]|].
    - destruct (h_p e) as [[bs|bs|z ds|z st]|]; apply KN_ret.
    - apply KN_bind; [apply KN_zalloc| intros ok]. destruct (negb ok); [apply KN_ret|].
      repeat (apply KN_bind; [apply KN_choice| intros ?]).
      apply KN_bind; [apply KN_zlift| intros r]. destruct r as [os zr].
      apply KN_bind; [apply KN_note| intros ?].
      destruct os as [ds|]; [| apply KN_ret]. destruct (zr_rc zr =? Z_OK); [| apply KN_ret].
      apply KN_bind; [apply KN_hput| intros slot]. apply KN_ret.
  Qed.
End WantDef.
