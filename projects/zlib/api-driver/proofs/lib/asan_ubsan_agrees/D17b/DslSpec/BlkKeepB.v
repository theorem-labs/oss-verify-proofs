(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the staged form-A text                             re-pathed by tool (names moved under Orig: 2) *)
(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's word B2, step 1): the D-programs' store / fetch primitives keep [BlkDef.dblk]: the MIRROR of
   BudKeepB's four budget triples (dT_hget_val, dT_zlift_val, dT_hput_bnd, dT_hstore_bnd), same proofs with
   BlkKeepD's KR_dblk / dblk_set / dblk_eqh in the place of KR_dbud / dbud_set / dbud_eqh. BudKeepB's own kit
   (dT_pre_and, the KH / KR facts of the primitives) is reused as it stands.
   PART 1 OF THE PER-OP FAMILY: the four primitives. want_def and the per-op triples follow in this text's next
   edition (they need       's model rows: BlkApi, ZdRdiSymLoU).
   A NEW standalone text; no existing text is touched. No open proof and no assumed statement. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BlkKeepD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section BlkDefOps.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)).
  #[local] Abbreviation DBLK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk.

  Lemma dT_hget_blk : forall kind, dT dblk (DslPrimD.dsl_hget (St:=St) (ptr:=ptr) Lz kind)
    (fun g d => dblk d /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end).
  Proof.
    intros kind. unfold DslPrimD.dsl_hget. eapply dT_bind; [apply KR_dblk, KH_KR, KH_choice| intros start].
    apply dT_pure. intros d Bd. destruct (hscan _ _ _ _ _ _); cbn; auto.
  Qed.

  Lemma dT_zlift_blk : forall {A} req garb (m : zhooks zghost -> SM zghost A) (R : A -> Prop),
    (forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> R a) ->
    dT dblk (ZHooksD.zliftD dmalloc dfree req garb m) (fun a d => dblk d /\ R a).
  Proof.
    intros A req garb m R HR. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply dT_at. intros d0 B0.
    eapply (dT_bind _ _ _ (fun d1 d => d1 = d0 /\ d = d0)); [apply dT_get; intros d ->; split; reflexivity| intros d1].
    apply dT_at. intros d2 [-> ->].
    destruct (m _ _) as [[a g]|bs k|code|k] eqn:E; [| apply dT_unr ..].
    apply (dT_conseq _ dblk _ (fun a0 d => dblk d /\ R a0)); [| intros d Ed; subst d; exact B0| auto].
    eapply dT_bind; [apply (KR_dblk _ (KH_KR _ (KH_replay dmalloc dfree _)))| intros ?].
    eapply (dT_bind _ _ _ (fun _ => dblk)); [apply dT_modify; intros d Bd; eapply dblk_eqh; [exact Bd| reflexivity]| intros ?].
    apply dT_ret. intros d Bd. split; [exact Bd| exact (HR _ _ _ _ _ E)].
  Qed.

  Lemma dT_hput_blk : forall kind p n, (forall z ds, p = Some (ZO_def z ds) -> DBLK ds) ->
    dT dblk (DslPrimD.dsl_hput (St:=St) Lz KILLD kind p n) (fun _ => dblk).
  Proof.
    intros kind p n Hp. unfold DslPrimD.dsl_hput, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind; [apply KR_dblk, KH_KR, KH_choice| intros slot].
    eapply dT_bind; [apply KR_dblk, KR_hclear| intros ?].
    eapply (dT_bind _ _ _ (fun _ => dblk)); [| intros ?; apply dT_ret; auto].
    apply dT_modify. intros d Bd. apply dblk_set; [exact Bd|]. cbn. intros z ds E. exact (Hp z ds E).
  Qed.

  Lemma dT_hstore_blk : forall slot kind p n, (forall z ds, p = ZO_def z ds -> DBLK ds) ->
    dT dblk (hstore (St:=St) (ptr:=ptr) slot kind p n) (fun _ => dblk).
  Proof.
    intros slot kind p n Hp. unfold hstore, DslPrimD.modify. apply dT_modify. intros d Bd.
    apply dblk_set; [exact Bd|]. cbn. intros z ds E. injection E as E. exact (Hp z ds E).
  Qed.
End BlkDefOps.
