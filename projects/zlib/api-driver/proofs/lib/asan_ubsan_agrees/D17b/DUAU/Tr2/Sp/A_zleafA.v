(*                      (                     , extension asked of                   ;               row 184): r2 AU kit
   D17b/DUAU/Tr2/Sp/A_zleafA.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA: the 11-15       Both
   DUA/Sp/A_zleafA.v (tleafA_bind, tleafA_ebind, zliftD_leafA, implS_leaves, implMDA_leaves: a zlib call's model leaf kept
   beside implMDA's post), whole file, the 11-15 names and statements, by            's                  (TOOLS a6ae4f0b:
   port_r4 +             + retarget_r5; no image literal; namecheck / decscan / hexdec clean; dsl_step-class check 0).
   No statement changed. Cross-check (no import):          's ASan r2 A_zleafA efd7a186. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                   (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg | shared:ModelA). *)
(*        (          , zlib 1.4, LibRepA revision 8): the LEAF of a library call on the ASan layer, the twin of
   DU/RDriver_facts.implM_leaves + DU/Sp/U_zleaf.zliftD_leaf. [implMDA_leaves] adds to any implMDA post that the
   result is a leaf of the model's tree; [zliftD_leafA] turns the leaf of a [ZHooksD.zliftD dmalloc dfree .. mz] call
   (any allocator pair, any state) into the pure equation [mz (hooksD req garb) (mkG ..) = Prog.MRet (fst r, g)].
   With them a model lemma about [mz] applies at an A arm: DU/ZtKeepQ's CARq / CARw keeps for the hooked rows
   (inflateInit2, inflateCopy, inflateSetDictionary, inflate, inflateReset2), which the A statements' POSTs do not
   state. Self-contained: loads no DU layer text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** the leaves of a control tree: the results it can return *)
Fixpoint tleafA {R} (t : itree node R) (r : R) : Prop :=
  match t with
  | ITree.Ret r' => r' = r
  | ITree.Vis n k => exists rsp, tleafA (k rsp) r
  end.

Lemma tleafA_bind : forall {A B} (t : itree node A) (f : A -> itree node B) r,
  tleafA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind node t f) r -> exists x, tleafA t x /\ tleafA (f x) r.
Proof.
  intros A B t. induction t as [x|n k IH]; intros f r H; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind tleafA] in H.
  - exists x. split; [reflexivity| exact H].
  - destruct H as (rsp & H). destruct (IH rsp f r H) as (x & H1 & H2). exists x. split; [| exact H2]. exists rsp. exact H1.
Qed.
Lemma tleafA_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) y,
  tleafA (ebind t f) (Ok y) -> exists x, tleafA t (Ok x) /\ tleafA (f x) (Ok y).
Proof.
  intros A B t f y H. unfold ebind in H. destruct (tleafA_bind _ _ _ H) as ([|x] & H1 & H2); cbn in H2; [discriminate H2|].
  exists x. split; assumption.
Qed.

(** the call's result is the first component of the model function's MRet on the D-state's ghost (any allocator pair) *)
Lemma zliftD_leafA : forall {St ptr T H A : Type} (dmalloc : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M St (option ptr)) (dfree : ptr -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M St unit)
    (req garb : Z -> Z -> Z) (mz : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (d : dstate ptr T H) s r s',
  tleafA (ZHooksD.zliftD dmalloc dfree req garb mz d s) (Ok (r, s')) ->
  exists g, mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (fst r, g).
Proof.
  intros St ptr T H A dmalloc dfree req garb mz d s r s' HL. unfold ZHooksD.zliftD, bindD, getD, mbind, mret in HL. cbn [ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind fst snd] in HL.
  destruct (mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]| | | ] eqn:E;
    try (unfold unrD, munr in HL; cbn in HL; discriminate HL).
  exists g. unfold bindD, mbind in HL.
  destruct (tleafA_ebind _ _ _ HL) as ([[u1 d1] s1] & _ & H2). cbn [fst snd] in H2.
  destruct (tleafA_ebind _ _ _ H2) as ([[u2 d2] s2] & _ & H3). cbn [fst snd] in H3.
  unfold retD, mret in H3. cbn in H3. injection H3 as <- _. reflexivity.
Qed.

Section LeafA. Context {rc : runConstT}.

(** every result the ASan relation reaches is a leaf of the tree *)
Lemma implS_leaves : forall {R} (t : itree node R) RNG (Q : R -> footprint -> machine_state -> Prop) ms,
  implS psegs RNG t Q ms -> implS psegs RNG t (fun r RNG' ms' => Q r RNG' ms' /\ tleafA t r) ms.
Proof.
  induction t as [r|n k IH]; intros RNG Q ms H0; cbn in *.
  - eapply evtF_mono; [exact H0|]. intros ms' HQ. split; [exact HQ| reflexivity].
  - eapply evtF_mono; [exact H0|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp RNG' FS.
    eapply implF_mono; [apply IH; exact (Hk rsp RNG' FS)|]. intros r RNG'' ms' [HQ HL]. split; [exact HQ|]. exists rsp. exact HL.
Qed.

Lemma implMDA_leaves : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) (s : PStateA) (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  implMDA RNG c s Q ms ->
  implMDA RNG c s (fun a s' RNG' ms' => Q a s' RNG' ms' /\ tleafA (c s) (Ok (a, s'))) ms.
Proof.
  intros A RNG c s Q ms H0. unfold implMDA in *. eapply implF_mono; [apply implS_leaves; exact H0|].
  intros [|[a s']] RNG' ms' [HQ HL]; cbn in *; [exact HQ|]. split; assumption.
Qed.

End LeafA.
