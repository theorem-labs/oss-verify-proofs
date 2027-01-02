(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CMonad.v, SHA-256
   2925626b17f969965c86d207af72e9b4080a3e5fdaeed9e1ca971cda974bf298 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSim.v, SHA-256
   633b52462afa9615f8fafc34ef6a03edcf65248234ee51089474e1aab34d6d4f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Gap.v, SHA-256
   0b10be3b76999b34cfcff9afb3b1a01d5abba1371be34d3dae2fbcffc0a0d68d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CMonadX.v, SHA-256
   7dee7b21a2954089d8cd8a83d1f88093e217db9e2b49f1248dba54eefc4ce96f; 4 files joined in one, each a module with its old
   name; names of files that are joined now; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimAnd3More.v, SHA-256
   1ae5d58d8f449514be194e368fd78187652d375b737d41cbd1ca7ca1457c4d02,
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimProgAnd9More.v, SHA-256
   0631b4378705a9cfc20ef77f37649d9e3211520ccb4f85312864a97e46f0f405, and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RelimAnd2More.v, SHA-256
   65e1bad9be541b02ca3ffedb18007e439600f6eb1910c5c8241950c61ea17ce8; 9 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date;
   comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimAnd8More.v, SHA-256
   69089671d245336c138f9a8526044eed7b3a76bacef071ce7ba9126e60ce5166; with the module paths of this target. *)
(* 9 modules, each named after the file that it was; other files name them RSimAnd8More.<module>: CMonad, RSim,
   StepB, Gap, KLink, LB_Logic, MSafeP, CLogic, CMonadX. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality NArith.NArith
  Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.Specs LinuxProcessSem.Fs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree Nodes CTree Decode MmapComplete.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  Prelim
  STree MallocAnd3More KInv KStepAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Printf_piecesAnd4More.

Module CMonad.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem MemAnd3More.Exec ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import StdioAnd5More.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.


Fixpoint hmap {R R'} (g : R -> hist -> R') (t : itree node R) (h : hist) : itree node R' :=
  match t with
  | Ret r => Ret (g r h)
  | Vis n k => Vis n (fun rsp => hmap g (k rsp) (h ++ [HR rsp]))
  end.

Section HmapPaths.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable exit_ : node -> Model -> word -> Model -> Prop.

Lemma tpath_hmap : forall {R R'} (g : R -> hist -> R') (t : itree node R) h mo tr r' mo',
  tpath step (hmap g t h) mo tr r' mo' -> exists r h', r' = g r h' /\ tpath step t mo tr r mo'.
Proof.
  intros R R' g t. induction t as [r|n k IH]; intros h mo tr r' mo' Hp; cbn in Hp.
  - destruct Hp as (E1 & E2 & E3). exists r, h. split; [symmetry; exact E1|]. cbn. auto.
  - destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & E).
    destruct (IH rsp _ _ _ _ _ Hp) as (r & h' & Er & Hp'). exists r, h'. split; [exact Er|].
    cbn. exists rsp, mo1, evs, tr'. auto.
Qed.

Lemma tpath_hmap_inv : forall {R R'} (g : R -> hist -> R') (t : itree node R) h mo tr r mo',
  tpath step t mo tr r mo' -> exists h', tpath step (hmap g t h) mo tr (g r h') mo'.
Proof.
  intros R R' g t. induction t as [r0|n k IH]; intros h mo tr r mo' Hp; cbn in Hp.
  - destruct Hp as (E1 & E2 & E3). exists h. cbn. subst. auto.
  - destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & E).
    destruct (IH rsp (h ++ [HR rsp]) _ _ _ _ Hp) as (h' & Hp'). exists h'.
    cbn. exists rsp, mo1, evs, tr'. auto.
Qed.

Lemma texit_hmap : forall {R R'} (g : R -> hist -> R') (t : itree node R) h mo tr,
  texit step exit_ (hmap g t h) mo tr <-> texit step exit_ t mo tr.
Proof.
  intros R R' g t. induction t as [r|n k IH]; intros h mo tr; cbn; [tauto|].
  split.
  - intros [H|(rsp & mo1 & evs & tr' & Hst & Hx & E)]; [left; exact H|].
    right. exists rsp, mo1, evs, tr'. split; [exact Hst|]. split; [apply (IH rsp) in Hx; exact Hx| exact E].
  - intros [H|(rsp & mo1 & evs & tr' & Hst & Hx & E)]; [left; exact H|].
    right. exists rsp, mo1, evs, tr'. split; [exact Hst|]. split; [apply (IH rsp); exact Hx| exact E].
Qed.
End HmapPaths.


Section CMonad.
Context {St : Type}.

Definition MC (A : Type) : Type := St -> ctree node (exc (A * St)).

Definition cebind {A B} (c : ctree node (exc A)) (f : A -> ctree node (exc B)) : ctree node (exc B) :=
  cbind c (fun r => match r with Unr => CRet Unr | Ok a => f a end).

Definition cmret {A} (a : A) : MC A := fun s => CRet (Ok (a, s)).
Definition cmbind {A B} (m : MC A) (f : A -> MC B) : MC B := fun s => cebind (m s) (fun p => f (fst p) (snd p)).
Definition clift {A} (m : M St A) : MC A := fun s => cinj (m s).
Definition cchoice {A} (a b : MC A) : MC A := fun s => CChoice (a s) (b s).


Definition tagr {A} (r : exc (A * St)) (h : hist) : exc ((A * hist) * St) :=
  match r with Unr => Unr | Ok p => Ok ((fst p, h), snd p) end.

Fixpoint resX {A} (D : hist -> bool) (h : hist) (c : ctree node (exc (A * St))) : itree node (exc ((A * hist) * St)) :=
  match c with
  | CRet r => Ret (tagr r h)
  | CVis n k => Vis n (fun rsp => resX D (h ++ [HR rsp]) (k rsp))
  | CChoice a b => if D h then resX D (h ++ [HD true]) a else resX D (h ++ [HD false]) b
  end.

Definition RES {A} (D : hist -> bool) (h : hist) (m : MC A) : M St A := fun s => res D h (m s).
Definition RESX {A} (D : hist -> bool) (h : hist) (m : MC A) : M St (A * hist) := fun s => resX D h (m s).
Definition mtag {A} (m : M St A) (h : hist) : M St (A * hist) := fun s => hmap tagr (m s) h.

Lemma resX_cinj : forall {A} D (t : itree node (exc (A * St))) h, resX D h (cinj t) = hmap tagr t h.
Proof.
  intros A D t. induction t as [r|n k IH]; intros h; cbn; [reflexivity|].
  f_equal. apply functional_extensionality. intros rsp. apply IH.
Qed.

Lemma resX_cebind : forall {A B} D (c : ctree node (exc (A * St))) (f : A * St -> ctree node (exc (B * St))) h,
  resX D h (cebind c f) = ebind (resX D h c) (fun q => resX D (snd (fst q)) (f (fst (fst q), snd q))).
Proof.
  intros A B D c f. induction c as [r|n k IH|a IHa b IHb]; intros h.
  - destruct r as [|[x s]]; reflexivity.
  - cbn. f_equal. apply functional_extensionality. intros rsp. apply IH.
  - cbn. destruct (D h); [apply IHa| apply IHb].
Qed.

Lemma res_resX : forall {A} D (c : ctree node (exc (A * St))) h,
  res D h c = ebind (resX D h c) (fun q => Ret (Ok (fst (fst q), snd q))).
Proof.
  intros A D c. induction c as [r|n k IH|a IHa b IHb]; intros h.
  - destruct r as [|[x s]]; reflexivity.
  - cbn. f_equal. apply functional_extensionality. intros rsp. apply IH.
  - cbn. destruct (D h); [apply IHa| apply IHb].
Qed.

Lemma RESX_ret : forall {A} D h (a : A), RESX D h (cmret a) = mret (a, h).
Proof. intros. reflexivity. Qed.

Lemma RESX_lift : forall {A} D h (m : M St A), RESX D h (clift m) = mtag m h.
Proof. intros A D h m. apply functional_extensionality. intros s. unfold RESX, clift, mtag. apply resX_cinj. Qed.

Lemma RESX_bind : forall {A B} D h (m : MC A) (f : A -> MC B),
  RESX D h (cmbind m f) = mbind (RESX D h m) (fun ah => RESX D (snd ah) (f (fst ah))).
Proof.
  intros A B D h m f. apply functional_extensionality. intros s. unfold RESX, cmbind, mbind.
  rewrite resX_cebind. reflexivity.
Qed.

Lemma RESX_choice : forall {A} D h (a b : MC A),
  RESX D h (cchoice a b) = if D h then RESX D (h ++ [HD true]) a else RESX D (h ++ [HD false]) b.
Proof. intros A D h a b. apply functional_extensionality. intros s. unfold RESX, cchoice. cbn. destruct (D h); reflexivity. Qed.

Lemma RES_RESX : forall {A} D h (m : MC A), RES D h m = mbind (RESX D h m) (fun ah => mret (fst ah)).
Proof. intros A D h m. apply functional_extensionality. intros s. unfold RES, RESX, mbind, mret. apply res_resX. Qed.

Section Machine.
Variable segs : list Segment.

Definition implMC {A} (c : MC A) (s : St) (Q : A -> St -> machine_state -> Prop) (ms : machine_state) : Prop :=
  implC segs (at_node segs) (c s) (epost (fun p => Q (fst p) (snd p))) ms.

Lemma implMC_lift : forall {A} (m : M St A) s Q ms, implM segs m s Q ms -> implMC (clift m) s Q ms.
Proof. intros A m s Q ms H. unfold implMC, clift. apply implC_cinj. exact H. Qed.

Lemma implMC_ret : forall {A} (a : A) s Q ms, evt segs (Q a s) ms -> implMC (cmret a) s Q ms.
Proof. intros A a s Q ms H. exact H. Qed.

Lemma implMC_bind : forall {A B} (m : MC A) (f : A -> MC B) s Q1 Q ms,
  implMC m s Q1 ms ->
  (forall a s' ms', Q1 a s' ms' -> implMC (f a) s' Q ms') ->
  implMC (cmbind m f) s Q ms.
Proof.
  intros A B m f s Q1 Q ms Hm Hf. unfold implMC, cmbind, cebind in *.
  eapply implC_bind; [exact Hm|]. intros [|[a s']] ms' H; cbn in H |- *.
  - apply evt_done. exact I.
  - apply Hf. exact H.
Qed.

Lemma implMC_evt : forall {A} (c : MC A) s Q P ms,
  evt segs P ms -> (forall ms', P ms' -> implMC c s Q ms') -> implMC c s Q ms.
Proof. intros A c s Q P ms H K. unfold implMC in *. eapply implC_evt; eauto. Qed.

Lemma implMC_choice_l : forall {A} (a b : MC A) s Q ms, implMC a s Q ms -> implMC (cchoice a b) s Q ms.
Proof. intros A a b s Q ms H. unfold implMC, cchoice. apply implC_choice_l. exact H. Qed.
Lemma implMC_choice_r : forall {A} (a b : MC A) s Q ms, implMC b s Q ms -> implMC (cchoice a b) s Q ms.
Proof. intros A a b s Q ms H. unfold implMC, cchoice. apply implC_choice_r. exact H. Qed.

End Machine.
End CMonad.

Arguments MC St A : clear implicits.
End CMonad.

Module RSim.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import StdioAnd5More.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Local Notation M := StdioAnd5More.Monad.M.

Section Glob.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

Fixpoint tglob {R} (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => Phi n mo /\ forall rsp mo' evs, step n mo rsp mo' evs -> tglob (k rsp) mo'
  end.

Lemma tglob_bind_l : forall {A B} (t : itree node A) (f : A -> itree node B) mo,
  tglob (ITree.bind node t f) mo -> tglob t mo.
Proof.
  intros A B t. induction t as [r|n k IH]; intros f mo H; cbn in *; [exact I|].
  destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp mo' evs Hst. eapply IH. exact (Hk _ _ _ Hst).
Qed.

Lemma tglob_bind_r : forall {A B} (t : itree node A) (f : A -> itree node B) mo tr r mo',
  tglob (ITree.bind node t f) mo -> tpath step t mo tr r mo' -> tglob (f r) mo'.
Proof.
  intros A B t. induction t as [r0|n k IH]; intros f mo tr r mo' H Hp; cbn in *.
  - destruct Hp as (<- & -> & ->). exact H.
  - destruct H as [_ Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
    eapply IH; [exact (Hk _ _ _ Hst)| exact Hp].
Qed.

Lemma tglob_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo,
  tglob t mo -> (forall tr r mo', tpath step t mo tr r mo' -> tglob (f r) mo') -> tglob (ITree.bind node t f) mo.
Proof.
  intros A B t. induction t as [r0|n k IH]; intros f mo H Hf; cbn in *.
  - apply (Hf []). repeat split; reflexivity.
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp mo' evs Hst. apply IH; [exact (Hk _ _ _ Hst)|].
    intros tr r mo'' Hp. apply (Hf (evs ++ tr)). exists rsp, mo', evs, tr. auto.
Qed.

Lemma tglob_ebind_l : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo,
  tglob (ebind t f) mo -> tglob t mo.
Proof. intros A B t f mo H. unfold ebind in H. eapply tglob_bind_l. exact H. Qed.

Lemma tglob_ebind_r : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo tr a mo',
  tglob (ebind t f) mo -> tpath step t mo tr (Ok a) mo' -> tglob (f a) mo'.
Proof. intros A B t f mo tr a mo' H Hp. unfold ebind in H. exact (tglob_bind_r _ _ _ _ _ _ H Hp). Qed.

Lemma tglob_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo,
  tglob t mo -> (forall tr a mo', tpath step t mo tr (Ok a) mo' -> tglob (f a) mo') -> tglob (ebind t f) mo.
Proof.
  intros A B t f mo H Hf. unfold ebind. apply tglob_bind; [exact H|].
  intros tr [|a] mo' Hp; cbn; [exact I| exact (Hf _ _ _ Hp)].
Qed.

Lemma tglob_vis : forall {R} n (k : resp -> itree node R) mo,
  tglob (Vis n k) mo <-> (Phi n mo /\ forall rsp mo' evs, step n mo rsp mo' evs -> tglob (k rsp) mo').
Proof. intros; cbn; tauto. Qed.

End Glob.

Lemma tglob_trivial : forall step (Phi : node -> Model -> Prop) {R} (t : itree node R) mo,
  (forall n mo1, Phi n mo1) -> tglob step Phi t mo.
Proof.
  intros step Phi R t. induction t as [r|n k IH]; intros mo HP; cbn; [exact I|].
  split; [apply HP|]. intros; apply IH; exact HP.
Qed.


Section Stot.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable texit_ : forall R, itree node R -> Model -> list event -> Prop.

Definition STOT {A} (t : itree node (exc (A * St))) (mo : Model) (Post : A -> St -> Model -> Prop) : Prop :=
  (forall tr r mo', tpath step t mo tr r mo' -> tr = [] /\ exists a s', r = Ok (a, s') /\ Post a s' mo')
  /\ (forall tr, ~ texit_ _ t mo tr)
  /\ (exists r mo', tpath step t mo [] r mo').

Lemma STOT_mono {A} (t : itree node (exc (A * St))) mo (P P' : A -> St -> Model -> Prop) :
  STOT t mo P -> (forall a s mo1, P a s mo1 -> P' a s mo1) -> STOT t mo P'.
Proof.
  intros (S1 & S2 & S3) HP. split; [| split; [exact S2| exact S3]].
  intros tr r mo' Hp. destruct (S1 _ _ _ Hp) as (-> & a & s' & -> & H). split; [reflexivity|]. exists a, s'. auto.
Qed.
Lemma STOT_path {A} (t : itree node (exc (A * St))) mo (P : A -> St -> Model -> Prop) :
  STOT t mo P -> STOT t mo (fun a s' mo' => P a s' mo' /\ tpath step t mo [] (Ok (a, s')) mo').
Proof.
  intros (S1 & S2 & S3). split; [| split; [exact S2| exact S3]].
  intros tr r mo' Hp. destruct (S1 _ _ _ Hp) as (E & a & s' & Er & H). split; [exact E|]. exists a, s'. split; [exact Er|]. split; [exact H|].
  subst tr r. exact Hp.
Qed.
End Stot.

Arguments STOT {St} step texit_ {A} t mo Post.

Section StotRules.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable exit_ : node -> Model -> word -> Model -> Prop.
Local Notation STOT := (STOT step (fun R0 => texit (R:=R0) step exit_)).

Lemma STOT_ret {A} (a : A) (s : St) mo : STOT (mret a s) mo (fun a' s' mo' => a' = a /\ s' = s /\ mo' = mo).
Proof.
  split; [| split].
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). split; [reflexivity|]. exists a, s. auto.
  - intros tr Hx. exact Hx.
  - exists (Ok (a, s)), mo. cbn. auto.
Qed.

Lemma STOT_upd (f : St -> St) (s : St) mo : STOT (mupd f s) mo (fun _ s' mo' => s' = f s /\ mo' = mo).
Proof.
  split; [| split].
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). split; [reflexivity|]. exists tt, (f s). auto.
  - intros tr Hx. exact Hx.
  - exists (Ok (tt, f s)), mo. cbn. auto.
Qed.

Lemma STOT_get (s : St) mo : STOT (mget s) mo (fun a s' mo' => a = s /\ s' = s /\ mo' = mo).
Proof.
  split; [| split].
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). split; [reflexivity|]. exists s, s. auto.
  - intros tr Hx. exact Hx.
  - exists (Ok (s, s)), mo. cbn. auto.
Qed.

Lemma STOT_bind {A B} (m : M St A) (k : A -> M St B) (s : St) mo (P1 : A -> St -> Model -> Prop) (P : B -> St -> Model -> Prop) :
  STOT (m s) mo P1 -> (forall a s' mo', P1 a s' mo' -> STOT (k a s') mo' P) -> STOT (mbind m k s) mo P.
Proof.
  intros (S1 & S2 & (r0 & mo0 & S3)) Hk. split; [| split].
  - intros tr r mo' Hp. unfold mbind in Hp. apply tpath_ebind in Hp.
    destruct Hp as [[Hp ->]|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + destruct (S1 _ _ _ Hp) as (_ & a & s' & E & _). discriminate.
    + destruct (S1 _ _ _ Hp1) as (-> & a' & s'' & E & HP1). injection E as <- <-. cbn [fst snd] in Hp2.
      destruct (Hk _ _ _ HP1) as (K1 & _ & _). destruct (K1 _ _ _ Hp2) as (-> & b & s2 & -> & HP). split; [reflexivity|]. exists b, s2. auto.
  - intros tr Hx. unfold mbind in Hx. apply texit_ebind in Hx. destruct Hx as [Hx|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + exact (S2 _ Hx).
    + destruct (S1 _ _ _ Hp1) as (-> & a' & s'' & E & HP1). injection E as <- <-. cbn [fst snd] in Hx2.
      destruct (Hk _ _ _ HP1) as (_ & K2 & _). exact (K2 _ Hx2).
  - destruct (S1 _ _ _ S3) as (_ & a & s' & -> & HP1). destruct (Hk _ _ _ HP1) as (_ & _ & (r1 & mo1 & K3)).
    exists r1, mo1. unfold mbind. apply tpath_ebind. destruct r1 as [|[b s2]].
    + exfalso. destruct (Hk _ _ _ HP1) as (K1 & _ & _). destruct (K1 _ _ _ K3) as (_ & ? & ? & E & _). discriminate.
    + right. exists [], (a, s'), mo0, []. auto.
Qed.

Lemma STOT_sys {A} (n : node) (dec : resp -> option A) (s : St) mo (P : A -> St -> Model -> Prop) :
  (forall rsp mo' evs, step n mo rsp mo' evs -> evs = [] /\ exists a, dec rsp = Some a /\ P a s mo') ->
  (forall code mo', ~ exit_ n mo code mo') ->
  (exists rsp mo' evs, step n mo rsp mo' evs) ->
  STOT (msys n dec s) mo P.
Proof.
  intros Hst Hne (rsp0 & mo0 & evs0 & Hex). split; [| split].
  - intros tr r mo' Hp. unfold msys in Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hs & ->).
    destruct (Hst _ _ _ Hs) as (-> & a & -> & HP). split; [reflexivity|]. exists a, s. auto.
  - intros tr Hx. unfold msys in Hx. apply texit_enode in Hx. destruct Hx as (code & mo' & Hx & _). exact (Hne _ _ Hx).
  - destruct (Hst _ _ _ Hex) as (-> & a & Hd & _). exists (Ok (a, s)), mo0. unfold msys. apply tpath_enode. exists rsp0. rewrite Hd. auto.
Qed.
End StotRules.


Definition RES {A B Sa Sb} (Q : A -> B -> Sa -> Model -> Sb -> Model -> Prop)
    (ra : exc (A * Sa)) (moa : Model) (rb : exc (B * Sb)) (mob : Model) : Prop :=
  match ra, rb with
  | Ok (a, sa), Ok (b, sb) => Q a b sa moa sb mob
  | Unr, Unr => True
  | _, _ => False
  end.

Section Half.
Context {Sa Sb : Type}.
Variables (stepa stepb : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exita exitb : node -> Model -> word -> Model -> Prop).
Variables (Phia Phib : node -> Model -> Prop).

Local Notation rel := (Sa -> Model -> Sb -> Model -> Prop).
Local Notation Ga := (tglob stepa Phia).
Local Notation Gb := (tglob stepb Phib).

Definition hsim {A B} (R : rel) (ma : M Sa A) (mb : M Sb B) (Q : A -> B -> rel) : Prop :=
  forall sa moa sb mob, R sa moa sb mob -> Ga (ma sa) moa -> Gb (mb sb) mob ->
    (forall tr ra moa', tpath stepa (ma sa) moa tr ra moa' ->
       exists rb mob', tpath stepb (mb sb) mob tr rb mob' /\ RES Q ra moa' rb mob')
    /\ (forall tr, texit stepa exita (ma sa) moa tr -> texit stepb exitb (mb sb) mob tr).

Lemma hsim_conseq {A B} (R R' : rel) (ma : M Sa A) (mb : M Sb B) (Q Q' : A -> B -> rel) :
  hsim R ma mb Q ->
  (forall sa moa sb mob, R' sa moa sb mob -> R sa moa sb mob) ->
  (forall a b sa moa sb mob, Q a b sa moa sb mob -> Q' a b sa moa sb mob) ->
  hsim R' ma mb Q'.
Proof.
  intros H HR HQ sa moa sb mob HR' Ga0 Gb0. destruct (H sa moa sb mob (HR _ _ _ _ HR') Ga0 Gb0) as [HP HE]. split; [|exact HE].
  intros tr ra moa' Hp. destruct (HP tr ra moa' Hp) as (rb & mob' & Hpb & HRes).
  exists rb, mob'. split; [exact Hpb|]. destruct ra as [|[a sa']]; destruct rb as [|[b sb']]; cbn in *; auto.
Qed.

Lemma hsim_ret {A B} (R : rel) (a : A) (b : B) (Q : A -> B -> rel) :
  (forall sa moa sb mob, R sa moa sb mob -> Q a b sa moa sb mob) -> hsim R (mret a) (mret b) Q.
Proof.
  intros H sa moa sb mob HR _ _. split.
  - intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->).
    exists (Ok (b, sb)), mob. split; [cbn; repeat split; reflexivity|]. cbn. apply H. exact HR.
  - intros tr Hx. destruct Hx.
Qed.

Lemma hsim_munr {A B} (R : rel) (Q : A -> B -> rel) : hsim R (munr (A:=A)) (munr (A:=B)) Q.
Proof.
  intros sa moa sb mob HR _ _. split.
  - intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). exists Unr, mob. split; [cbn; repeat split; reflexivity| exact I].
  - intros tr Hx. destruct Hx.
Qed.

Lemma hsim_false {A B} (ma : M Sa A) (mb : M Sb B) Q : hsim (fun _ _ _ _ => False) ma mb Q.
Proof. intros sa moa sb mob []. Qed.

Lemma hsim_bind {A B A' B'} (R : rel) (ma : M Sa A) (mb : M Sb B) (Q1 : A -> B -> rel)
      (ka : A -> M Sa A') (kb : B -> M Sb B') (Q : A' -> B' -> rel) :
  hsim R ma mb Q1 -> (forall a b, hsim (Q1 a b) (ka a) (kb b) Q) ->
  hsim R (mbind ma ka) (mbind mb kb) Q.
Proof.
  intros H1 H2 sa moa sb mob HR Ga0 Gb0.
  pose proof (tglob_ebind_l stepa Phia _ _ _ Ga0) as Ga1. pose proof (tglob_ebind_l stepb Phib _ _ _ Gb0) as Gb1.
  destruct (H1 sa moa sb mob HR Ga1 Gb1) as [HP1 HE1]. split.
  - intros tr r moa'' Hp. unfold mbind in Hp. apply tpath_ebind in Hp.
    destruct Hp as [[Hp ->]|(tr1 & [a sa'] & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + destruct (HP1 _ _ _ Hp) as (rb & mob' & Hpb & HRes). destruct rb as [|[b sb']]; [|destruct HRes].
      exists Unr, mob'. split; [| exact I]. unfold mbind. apply tpath_ebind. left. auto.
    + destruct (HP1 _ _ _ Hp1) as (rb & mob1 & Hpb1 & HRes). destruct rb as [|[b sb']]; [destruct HRes|]. cbn in HRes. cbn [fst snd] in Hp2.
      pose proof (tglob_ebind_r stepa Phia _ _ _ _ _ _ Ga0 Hp1) as Ga2. pose proof (tglob_ebind_r stepb Phib _ _ _ _ _ _ Gb0 Hpb1) as Gb2.
      cbn [fst snd] in Ga2, Gb2.
      destruct (H2 a b sa' mo1 sb' mob1 HRes Ga2 Gb2) as [HP2 _].
      destruct (HP2 _ _ _ Hp2) as (rb & mob'' & Hpb2 & HRes2).
      exists rb, mob''. split; [| exact HRes2]. unfold mbind. apply tpath_ebind.
      destruct rb as [|[b' sb'']].
      * destruct r as [|[a' sa'']]; [|destruct HRes2].
        right. exists tr1, (b, sb'), mob1, tr2. auto.
      * right. exists tr1, (b, sb'), mob1, tr2. auto.
  - intros tr Hx. unfold mbind in Hx. apply texit_ebind in Hx. destruct Hx as [Hx|(tr1 & [a sa'] & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + unfold mbind. apply texit_ebind. left. exact (HE1 _ Hx).
    + destruct (HP1 _ _ _ Hp1) as (rb & mob1 & Hpb1 & HRes). destruct rb as [|[b sb']]; [destruct HRes|]. cbn in HRes. cbn [fst snd] in Hx2.
      pose proof (tglob_ebind_r stepa Phia _ _ _ _ _ _ Ga0 Hp1) as Ga2. pose proof (tglob_ebind_r stepb Phib _ _ _ _ _ _ Gb0 Hpb1) as Gb2.
      cbn [fst snd] in Ga2, Gb2.
      destruct (H2 a b sa' mo1 sb' mob1 HRes Ga2 Gb2) as [_ HE2].
      unfold mbind. apply texit_ebind. right. exists tr1, (b, sb'), mob1, tr2. auto.
Qed.

Lemma hsim_pure {A B} (R : rel) (phi : Prop) (ma : M Sa A) (mb : M Sb B) Q :
  (phi -> hsim R ma mb Q) -> hsim (fun sa moa sb mob => phi /\ R sa moa sb mob) ma mb Q.
Proof. intros H sa moa sb mob [Hphi HR]. exact (H Hphi sa moa sb mob HR). Qed.

Lemma hsim_exI {A B X} (R : X -> rel) (ma : M Sa A) (mb : M Sb B) Q :
  (forall x, hsim (R x) ma mb Q) -> hsim (fun sa moa sb mob => exists x, R x sa moa sb mob) ma mb Q.
Proof. intros H sa moa sb mob [x HR]. exact (H x sa moa sb mob HR). Qed.

Lemma hsim_pointwise {A B} (R : rel) (ma : M Sa A) (mb : M Sb B) Q :
  (forall sa moa sb mob, R sa moa sb mob ->
     hsim (fun sa' moa' sb' mob' => sa' = sa /\ moa' = moa /\ sb' = sb /\ mob' = mob) ma mb Q) ->
  hsim R ma mb Q.
Proof. intros H sa moa sb mob HR. apply (H sa moa sb mob HR). repeat split; reflexivity. Qed.

Lemma hsim_get (R : rel) :
  hsim R mget mget (fun a b sa moa sb mob => a = sa /\ b = sb /\ R sa moa sb mob).
Proof.
  intros sa moa sb mob HR _ _. split; [|intros tr []].
  intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->).
  exists (Ok (sb, sb)), mob. split; [cbn; repeat split; reflexivity|]. cbn. auto.
Qed.

Lemma hsim_upd (R : rel) (Q : unit -> unit -> rel) (fa : Sa -> Sa) (fb : Sb -> Sb) :
  (forall sa moa sb mob, R sa moa sb mob -> Q tt tt (fa sa) moa (fb sb) mob) ->
  hsim R (mupd fa) (mupd fb) Q.
Proof.
  intros H sa moa sb mob HR _ _. split; [|intros tr []].
  intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->).
  exists (Ok (tt, fb sb)), mob. split; [cbn; repeat split; reflexivity|]. cbn. apply H. exact HR.
Qed.

Lemma hsim_loop {X Y A B} (I : X -> Y -> rel) (Q : A -> B -> rel)
      (bodya : X -> M Sa (X + A)) (bodyb : Y -> M Sb (Y + B)) :
  (forall x y, hsim (I x y) (bodya x) (bodyb y)
     (fun r r' sa moa sb mob => match r, r' with
                                | inl x', inl y' => I x' y' sa moa sb mob
                                | inr a, inr b => Q a b sa moa sb mob
                                | _, _ => False
                                end)) ->
  forall fuel x y, hsim (I x y) (mloop fuel bodya x) (mloop fuel bodyb y) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros x y; cbn [mloop].
  - apply hsim_munr.
  - eapply hsim_bind; [apply Hb|]. intros [x'|a] [y'|b]; cbn beta.
    + apply IH.
    + apply hsim_false.
    + apply hsim_false.
    + apply hsim_ret. auto.
Qed.

Lemma hsim_silent {A B} (R : rel) (ma : M Sa A) (mb : M Sb B) (Q : A -> B -> rel) :
  (forall sa moa sb mob, R sa moa sb mob -> Ga (ma sa) moa -> Gb (mb sb) mob ->
     exists Pa Pb, STOT stepa (fun R0 => texit (R:=R0) stepa exita) (ma sa) moa Pa
               /\ STOT stepb (fun R0 => texit (R:=R0) stepb exitb) (mb sb) mob Pb
               /\ forall a sa' moa' b sb' mob', Pa a sa' moa' -> Pb b sb' mob' -> Q a b sa' moa' sb' mob') ->
  hsim R ma mb Q.
Proof.
  intros H sa moa sb mob HR Ga0 Gb0.
  destruct (H sa moa sb mob HR Ga0 Gb0) as (Pa & Pb & (A1 & A2 & A3) & (B1 & B2 & (rb & mob' & B3)) & HQ). split.
  - intros tr ra moa' Hp. destruct (A1 _ _ _ Hp) as (-> & a & sa' & -> & HPa).
    destruct (B1 _ _ _ B3) as (_ & b & sb' & -> & HPb).
    exists (Ok (b, sb')), mob'. split; [exact B3|]. cbn. apply HQ; assumption.
  - intros tr Hx. destruct (A2 _ Hx).
Qed.

Lemma hsim_node {A B} (na nb : node) (deca : resp -> option A) (decb : resp -> option B) (R : rel) (Q : A -> B -> rel) :
  (forall sa moa sb mob, R sa moa sb mob -> Phia na moa -> Phib nb mob ->
     (forall rspa moa' evs, stepa na moa rspa moa' evs ->
        exists rspb mob', stepb nb mob rspb mob' evs /\
          match deca rspa, decb rspb with
          | Some a, Some b => Q a b sa moa' sb mob'
          | None, None => True
          | _, _ => False
          end)
     /\ (forall code moa', exita na moa code moa' ->
        exists mob', exitb nb mob code mob' /\ m_fs mob' = m_fs moa')) ->
  hsim R (msys na deca) (msys nb decb) Q.
Proof.
  intros H sa moa sb mob HR Ga0 Gb0.
  unfold msys in Ga0, Gb0. unfold enode in Ga0, Gb0. apply tglob_vis in Ga0 as [Pa _]. apply tglob_vis in Gb0 as [Pb _].
  destruct (H _ _ _ _ HR Pa Pb) as [HS HX]. split.
  - intros tr ra moa' Hp. unfold msys in Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hst & ->).
    destruct (HS rsp moa' tr Hst) as (rspb & mob' & Hstb & HM).
    exists (match decb rspb with Some b => Ok (b, sb) | None => Unr end), mob'. split.
    + unfold msys. apply tpath_enode. exists rspb. split; [exact Hstb|]. destruct (decb rspb); reflexivity.
    + destruct (deca rsp) as [a|]; destruct (decb rspb) as [b|]; cbn; auto.
  - intros tr Hx. unfold msys in Hx. apply texit_enode in Hx. destruct Hx as (code & moa' & Hex & ->).
    destruct (HX code moa' Hex) as (mob' & Hexb & Efs).
    unfold msys. apply texit_enode. exists code, mob'. rewrite Efs. auto.
Qed.

End Half.


Section Both.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exit1 exit2 : node -> Model -> word -> Model -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).

Definition rel : Type := S1 -> Model -> S2 -> Model -> Prop.

Definition fl (R : rel) : S2 -> Model -> S1 -> Model -> Prop := fun s2 mo2 s1 mo1 => R s1 mo1 s2 mo2.
Definition flQ {A B} (Q : A -> B -> rel) : B -> A -> S2 -> Model -> S1 -> Model -> Prop := fun b a => fl (Q a b).

Local Notation hsim12 := (hsim step1 step2 exit1 exit2 Phi1 Phi2).
Local Notation hsim21 := (hsim step2 step1 exit2 exit1 Phi2 Phi1).

Definition rsim {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> rel) : Prop :=
  hsim12 R m1 m2 Q /\ hsim21 (fl R) m2 m1 (flQ Q).

Lemma rsim_conseq {A B} (R R' : rel) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> rel) :
  rsim R m1 m2 Q ->
  (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) ->
  (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) ->
  rsim R' m1 m2 Q'.
Proof.
  intros [H1 H2] HR HQ. split.
  - eapply hsim_conseq; [exact H1| exact HR| exact HQ].
  - eapply hsim_conseq; [exact H2| intros; apply HR; assumption| intros b a s2 mo2 s1 mo1; unfold flQ, fl; apply HQ].
Qed.

Lemma rsim_pre {A B} (R R' : rel) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> rel) :
  rsim R m1 m2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) -> rsim R' m1 m2 Q.
Proof. intros H HR. eapply rsim_conseq; eauto. Qed.

Lemma rsim_post {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> rel) :
  rsim R m1 m2 Q -> (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) -> rsim R m1 m2 Q'.
Proof. intros H HQ. eapply rsim_conseq; eauto. Qed.

Lemma rsim_ret {A B} (R : rel) (a : A) (b : B) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a b s1 mo1 s2 mo2) -> rsim R (mret a) (mret b) Q.
Proof. intros H. split; apply hsim_ret; [exact H| intros s2 mo2 s1 mo1; unfold flQ, fl; apply H]. Qed.

Lemma rsim_munr {A B} (R : rel) (Q : A -> B -> rel) : rsim R (munr (A:=A)) (munr (A:=B)) Q.
Proof. split; apply hsim_munr. Qed.

Lemma rsim_false {A B} (m1 : M S1 A) (m2 : M S2 B) Q : rsim (fun _ _ _ _ => False) m1 m2 Q.
Proof. split; [apply hsim_false| intros s2 mo2 s1 mo1 []]. Qed.

Lemma rsim_bind {A B A' B'} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q1 : A -> B -> rel)
      (k1 : A -> M S1 A') (k2 : B -> M S2 B') (Q : A' -> B' -> rel) :
  rsim R m1 m2 Q1 -> (forall a b, rsim (Q1 a b) (k1 a) (k2 b) Q) ->
  rsim R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros [H1 H1'] H2. split.
  - eapply hsim_bind; [exact H1|]. intros a b. exact (proj1 (H2 a b)).
  - eapply hsim_bind; [exact H1'|]. intros b a. exact (proj2 (H2 a b)).
Qed.

Lemma rsim_seq {A B A' B'} (R R1 : rel) (m1 : M S1 A) (m2 : M S2 B)
      (k1 : A -> M S1 A') (k2 : B -> M S2 B') (Q : A' -> B' -> rel) :
  rsim R m1 m2 (fun _ _ => R1) -> (forall a b, rsim R1 (k1 a) (k2 b) Q) ->
  rsim R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. eapply rsim_bind; [exact H1|]. intros a b. apply H2. Qed.

Lemma rsim_pure {A B} (R : rel) (phi : Prop) (m1 : M S1 A) (m2 : M S2 B) Q :
  (phi -> rsim R m1 m2 Q) -> rsim (fun s1 mo1 s2 mo2 => phi /\ R s1 mo1 s2 mo2) m1 m2 Q.
Proof.
  intros H. split.
  - apply hsim_pure. intros Hphi. exact (proj1 (H Hphi)).
  - intros s2 mo2 s1 mo1 [Hphi HR]. exact (proj2 (H Hphi) s2 mo2 s1 mo1 HR).
Qed.

Lemma rsim_bind_eq {A A' B'} (R : rel) (m1 : M S1 A) (m2 : M S2 A) (R1 : A -> rel)
      (k1 : A -> M S1 A') (k2 : A -> M S2 B') (Q : A' -> B' -> rel) :
  rsim R m1 m2 (fun a b s1 mo1 s2 mo2 => a = b /\ R1 a s1 mo1 s2 mo2) ->
  (forall a, rsim (R1 a) (k1 a) (k2 a) Q) ->
  rsim R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros H1 H2. eapply rsim_bind; [exact H1|]. intros a b.
  apply (rsim_pure (R1 a) (a = b)). intros <-. apply H2.
Qed.

Lemma rsim_exI {A B X} (R : X -> rel) (m1 : M S1 A) (m2 : M S2 B) Q :
  (forall x, rsim (R x) m1 m2 Q) -> rsim (fun s1 mo1 s2 mo2 => exists x, R x s1 mo1 s2 mo2) m1 m2 Q.
Proof.
  intros H. split.
  - apply hsim_exI. intros x. exact (proj1 (H x)).
  - intros s2 mo2 s1 mo1 [x HR]. exact (proj2 (H x) s2 mo2 s1 mo1 HR).
Qed.

Lemma rsim_pointwise {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) Q :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 ->
     rsim (fun s1' mo1' s2' mo2' => s1' = s1 /\ mo1' = mo1 /\ s2' = s2 /\ mo2' = mo2) m1 m2 Q) ->
  rsim R m1 m2 Q.
Proof.
  intros H. split.
  - intros s1 mo1 s2 mo2 HR. apply (proj1 (H s1 mo1 s2 mo2 HR)). repeat split; reflexivity.
  - apply hsim_pointwise. intros s2 mo2 s1 mo1 HR.
    eapply hsim_conseq; [exact (proj2 (H s1 mo1 s2 mo2 HR))| | intros; assumption].
    intros s2' mo2' s1' mo1' (-> & -> & -> & ->). unfold fl. repeat split; reflexivity.
Qed.

Lemma rsim_if {A B} (b : bool) (R : rel) (m1 m1' : M S1 A) (m2 m2' : M S2 B) Q :
  (b = true -> rsim R m1 m2 Q) -> (b = false -> rsim R m1' m2' Q) ->
  rsim R (if b then m1 else m1') (if b then m2 else m2') Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma rsim_get (R : rel) :
  rsim R mget mget (fun a b s1 mo1 s2 mo2 => a = s1 /\ b = s2 /\ R s1 mo1 s2 mo2).
Proof.
  split.
  - apply hsim_get.
  - eapply hsim_conseq; [apply hsim_get| intros; eassumption|].
    intros b a s2 mo2 s1 mo1 (-> & -> & HR). unfold flQ, fl. auto.
Qed.

Lemma rsim_upd (R : rel) (Q : unit -> unit -> rel) (f1 : S1 -> S1) (f2 : S2 -> S2) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q tt tt (f1 s1) mo1 (f2 s2) mo2) ->
  rsim R (mupd f1) (mupd f2) Q.
Proof. intros H. split; apply hsim_upd; [exact H| intros s2 mo2 s1 mo1; unfold flQ, fl; apply H]. Qed.

Lemma rsim_loop {X Y A B} (I : X -> Y -> rel) (Q : A -> B -> rel)
      (body1 : X -> M S1 (X + A)) (body2 : Y -> M S2 (Y + B)) :
  (forall x y, rsim (I x y) (body1 x) (body2 y)
     (fun r r' s1 mo1 s2 mo2 => match r, r' with
                                | inl x', inl y' => I x' y' s1 mo1 s2 mo2
                                | inr a, inr b => Q a b s1 mo1 s2 mo2
                                | _, _ => False
                                end)) ->
  forall fuel x y, rsim (I x y) (mloop fuel body1 x) (mloop fuel body2 y) Q.
Proof.
  intros Hb fuel x y. split.
  - apply (hsim_loop step1 step2 exit1 exit2 Phi1 Phi2 I Q). intros x' y'. exact (proj1 (Hb x' y')).
  - apply (hsim_loop step2 step1 exit2 exit1 Phi2 Phi1 (fun y0 x0 => fl (I x0 y0)) (flQ Q)).
    intros y' x'. eapply hsim_conseq; [exact (proj2 (Hb x' y'))| intros; assumption|].
    intros [y1|b] [x1|a] s2 mo2 s1 mo1; unfold flQ, fl; cbn; auto.
Qed.

Lemma rsim_silent {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
     exists P1 P2, STOT step1 (fun R0 => texit (R:=R0) step1 exit1) (m1 s1) mo1 P1
               /\ STOT step2 (fun R0 => texit (R:=R0) step2 exit2) (m2 s2) mo2 P2
               /\ forall a s1' mo1' b s2' mo2', P1 a s1' mo1' -> P2 b s2' mo2' -> Q a b s1' mo1' s2' mo2') ->
  rsim R m1 m2 Q.
Proof.
  intros H. split.
  - apply hsim_silent. exact H.
  - apply hsim_silent. intros s2 mo2 s1 mo1 HR G2 G1.
    destruct (H s1 mo1 s2 mo2 HR G1 G2) as (P1 & P2 & T1 & T2 & HQ).
    exists P2, P1. split; [exact T2|]. split; [exact T1|]. intros; unfold flQ, fl; apply HQ; assumption.
Qed.

Lemma rsim_node {A B} (n1 n2 : node) (dec1 : resp -> option A) (dec2 : resp -> option B) (R : rel) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Phi1 n1 mo1 -> Phi2 n2 mo2 ->
     (forall rsp1 mo1' evs, step1 n1 mo1 rsp1 mo1' evs ->
        exists rsp2 mo2', step2 n2 mo2 rsp2 mo2' evs /\
          match dec1 rsp1, dec2 rsp2 with
          | Some a, Some b => Q a b s1 mo1' s2 mo2'
          | None, None => True
          | _, _ => False
          end)
     /\ (forall rsp2 mo2' evs, step2 n2 mo2 rsp2 mo2' evs ->
        exists rsp1 mo1', step1 n1 mo1 rsp1 mo1' evs /\
          match dec1 rsp1, dec2 rsp2 with
          | Some a, Some b => Q a b s1 mo1' s2 mo2'
          | None, None => True
          | _, _ => False
          end)
     /\ (forall code mo1', exit1 n1 mo1 code mo1' -> exists mo2', exit2 n2 mo2 code mo2' /\ m_fs mo2' = m_fs mo1')
     /\ (forall code mo2', exit2 n2 mo2 code mo2' -> exists mo1', exit1 n1 mo1 code mo1' /\ m_fs mo1' = m_fs mo2')) ->
  rsim R (msys n1 dec1) (msys n2 dec2) Q.
Proof.
  intros H. split.
  - apply hsim_node. intros s1 mo1 s2 mo2 HR P1 P2. destruct (H _ _ _ _ HR P1 P2) as (A1 & _ & A3 & _). auto.
  - apply hsim_node. intros s2 mo2 s1 mo1 HR P2 P1. destruct (H _ _ _ _ HR P1 P2) as (_ & A2 & _ & A4). split; [|exact A4].
    intros rsp2 mo2' evs Hst. destruct (A2 _ _ _ Hst) as (rsp1 & mo1' & Hst1 & HM). exists rsp1, mo1'. split; [exact Hst1|].
    destruct (dec1 rsp1); destruct (dec2 rsp2); unfold flQ, fl; auto.
Qed.


Lemma rsim_ttrace {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) Q s1 mo1 s2 mo2 :
  rsim R m1 m2 Q -> R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
  (forall tr r mo', ~ tpath step1 (m1 s1) mo1 tr r mo') ->
  (forall tr, ttrace step1 exit1 (m1 s1) mo1 tr <-> ttrace step2 exit2 (m2 s2) mo2 tr)
  /\ (forall tr r mo', ~ tpath step2 (m2 s2) mo2 tr r mo').
Proof.
  intros [H12 H21] HR G1 G2 NL.
  destruct (H12 _ _ _ _ HR G1 G2) as [P12 E12]. destruct (H21 _ _ _ _ HR G2 G1) as [P21 E21].
  assert (NL2 : forall tr r mo', ~ tpath step2 (m2 s2) mo2 tr r mo').
  { intros tr r mo' Hp. destruct (P21 _ _ _ Hp) as (r1 & mo1' & Hp1 & _). exact (NL _ _ _ Hp1). }
  split; [| exact NL2].
  intros tr. rewrite !ttrace_split. split.
  - intros [Hx|(r & mo' & Hp)]; [left; exact (E12 _ Hx)| destruct (NL _ _ _ Hp)].
  - intros [Hx|(r & mo' & Hp)]; [left; exact (E21 _ Hx)| destruct (NL2 _ _ _ Hp)].
Qed.

End Both.

Arguments rel S1 S2 : clear implicits.
Arguments rsim {S1 S2} step1 step2 exit1 exit2 Phi1 Phi2 {A B} R m1 m2 Q.
End RSim.

Module StepB.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition nf_node (n : node) : Prop :=
  match n with NMmap _ _ _ _ | NMprotect _ _ _ => True | _ => False end.

Definition NF (n : node) (mo : Model) : Prop :=
  match n with
  | NMmap _ _ _ _ | NMprotect _ _ _ =>
      forall rsp mo' evs, nstep n mo rsp mo' evs -> errno_of (eff_ret rsp) = None
  | _ => True
  end.

Fixpoint tlive {R} (B : Z) (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => forall rsp mo' evs, nstep n mo rsp mo' evs -> vm_live_bytes (m_vmmaps mo') <= B /\ tlive B (k rsp) mo'
  end.

Fixpoint tnf {R} (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => NF n mo /\ forall rsp mo' evs, nstep n mo rsp mo' evs -> tnf (k rsp) mo'
  end.
End StepB.

Module Gap.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.MState.
Import MmapComplete.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition FLOOR : Z := 0x2aaaaaaab000.
Definition CEIL : Z := 0x7fff7f800000.

Lemma FLOOR_val : FLOOR = 0x2aaaaaaab000.
Proof. reflexivity. Qed.
Lemma CEIL_val : CEIL = 0x7fff7f800000.
Proof. reflexivity. Qed.

Lemma page_size_4096 : page_size = 4096.
Proof. reflexivity. Qed.

Definition glo (e : word * word) : Z := bv_unsigned (fst e).
Definition gsz (e : word * word) : Z := bv_unsigned (snd e).
Definition ghi (e : word * word) : Z := glo e + gsz e.

Definition in_band_b (e : word * word) : bool := (glo e <? CEIL) && (FLOOR <? ghi e).

Fixpoint sum_sz (l : list (word * word)) : Z :=
  match l with [] => 0 | e :: r => gsz e + sum_sz r end.

Lemma sum_sz_live_bytes : forall l, sum_sz l = live_bytes l.
Proof. induction l as [|[a n] l IH]; cbn; [reflexivity|]. unfold gsz. cbn. rewrite IH. reflexivity. Qed.

Lemma gsz_nonneg : forall e, 0 <= gsz e.
Proof. intros e. unfold gsz. apply bv_unsigned_in_range. Qed.

Lemma sum_sz_nonneg : forall l, 0 <= sum_sz l.
Proof. induction l as [|e l IH]; cbn; [lia|]. pose proof (gsz_nonneg e). lia. Qed.

Lemma sum_sz_filter_le : forall f l, sum_sz (List.filter f l) <= sum_sz l.
Proof. induction l as [|e l IH]; intros; cbn; [lia|]. pose proof (gsz_nonneg e). destruct (f e); cbn; lia. Qed.

Lemma length_filter_le {A} : forall (f : A -> bool) l, (length (List.filter f l) <= length l)%nat.
Proof. induction l as [|x l IH]; cbn; [lia|]. destruct (f x); cbn; lia. Qed.

Definition above (c : Z) (e : word * word) : bool := in_band_b e && (c <? ghi e).
Definition pot (nZ c : Z) (maps : list (word * word)) : Z :=
  Z.of_nat (length (List.filter (above c) maps)) * (nZ + 4095) + sum_sz (List.filter (above c) maps).

Lemma above_mono_pt : forall c c' e, c <= c' -> above c' e = true -> above c e = true.
Proof.
  intros c c' e Hc H. unfold above in *. apply andb_prop in H as [H1 H2]. rewrite H1. cbn.
  apply Z.ltb_lt in H2. apply Z.ltb_lt. lia.
Qed.

Lemma filter_above_mono : forall c c' maps, c <= c' ->
  (length (List.filter (above c') maps) <= length (List.filter (above c) maps))%nat
  /\ sum_sz (List.filter (above c') maps) <= sum_sz (List.filter (above c) maps).
Proof.
  intros c c' maps Hc. induction maps as [|e l [IH1 IH2]]; cbn; [split; lia|].
  pose proof (gsz_nonneg e).
  destruct (above c' e) eqn:E1; destruct (above c e) eqn:E2; cbn; try lia.
  rewrite (above_mono_pt c c' e Hc E1) in E2. discriminate.
Qed.

Lemma filter_above_drop : forall c c' maps e, c <= c' -> In e maps -> above c e = true -> ghi e <= c' ->
  (length (List.filter (above c') maps) + 1 <= length (List.filter (above c) maps))%nat
  /\ sum_sz (List.filter (above c') maps) + gsz e <= sum_sz (List.filter (above c) maps).
Proof.
  intros c c' maps e Hc Hin Ha Hhi. induction maps as [|x l IH]; [destruct Hin|].
  cbn. destruct Hin as [->|Hin].
  - rewrite Ha. assert (Hx : above c' e = false).
    { unfold above in *. apply andb_prop in Ha as [Hb _]. rewrite Hb. cbn. apply Z.ltb_ge. lia. }
    rewrite Hx. cbn. pose proof (filter_above_mono c c' l Hc) as [M1 M2]. lia.
  - specialize (IH Hin). destruct IH as [IH1 IH2]. pose proof (gsz_nonneg x).
    destruct (above c' x) eqn:E1; destruct (above c x) eqn:E2; cbn; try lia.
    rewrite (above_mono_pt c c' x Hc E1) in E2. discriminate.
Qed.

Lemma region_free_false_inv : forall maps lo n,
  region_free maps lo n = false -> exists e, In e maps /\ iv_overlap lo n (fst e) (snd e) = true.
Proof.
  induction maps as [|[a sz] l IH]; intros lo n H; cbn in H; [discriminate|].
  destruct (iv_overlap lo n a sz) eqn:E.
  - exists (a, sz). split; [left; reflexivity| exact E].
  - cbn in H. destruct (IH lo n H) as (e & Hin & He). exists e. split; [right; exact Hin| exact He].
Qed.

Lemma page_round_up_Z_bounds : forall z, z <= page_round_up_Z z <= z + 4095.
Proof.
  intros z. unfold page_round_up_Z. rewrite page_size_4096.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)). lia.
Qed.

Lemma page_round_up_Z_aligned' : forall z, page_round_up_Z z mod 4096 = 0.
Proof. intros z. unfold page_round_up_Z. rewrite page_size_4096. apply Z_mod_mult. Qed.

Lemma FLOOR_aligned : FLOOR mod 4096 = 0.
Proof. rewrite FLOOR_val. reflexivity. Qed.

Section Walk.
Variable h : VmMaps.
Variable nZ : Z.
Let maps := vm_reserved h ++ vm_maps h.
Hypothesis HnZ : 0 < nZ.
Hypothesis Htop : CEIL <= alloc_top h.

Lemma walk_step : forall c,
  c mod 4096 = 0 -> FLOOR <= c -> c + nZ + pot nZ c maps <= CEIL ->
  (exists a, MmapAndMprotect.Mmap.vm_find_base h nZ = Some a)
  \/ (exists e, In e maps /\ above c e = true /\ glo e < c + nZ).
Proof.
  intros c Hal Hfl Hinv. pose proof FLOOR_val as FV. pose proof CEIL_val as CV.
  assert (Hpot : 0 <= pot nZ c maps) by (unfold pot; pose proof (sum_sz_nonneg (List.filter (above c) maps)); nia).
  assert (Hc64 : 0 <= c < 2^64) by (unfold FLOOR, CEIL in *; lia).
  assert (HnZ64 : 0 <= nZ < 2^64) by (unfold FLOOR, CEIL in *; lia).
  destruct (region_free maps (Z_to_bv 64 c) (Z_to_bv 64 nZ)) eqn:Hfree.
  - left. apply (MmapComplete.vm_find_base_complete h nZ (Z_to_bv 64 c)); rewrite ?unsigned_lit by exact Hc64.
    + lia.
    + rewrite page_size_4096. exact Hal.
    + lia.
    + unfold CEIL in *. lia.
    + exact Hfree.
  - right. destruct (region_free_false_inv _ _ _ Hfree) as (e & Hin & Hov). exists e.
    unfold iv_overlap in Hov. rewrite !unsigned_lit in Hov by assumption. apply andb_prop in Hov as [O1 O2].
    apply Z.ltb_lt in O1. apply Z.ltb_lt in O2.
    split; [exact Hin|]. split; [| unfold glo; lia].
    unfold above, in_band_b, ghi, glo, gsz. unfold CEIL, FLOOR in *.
    rewrite (proj2 (Z.ltb_lt (bv_unsigned (fst e)) _)) by lia.
    rewrite (proj2 (Z.ltb_lt 0x2aaaaaaab000 _)) by lia.
    rewrite (proj2 (Z.ltb_lt c _)) by lia. reflexivity.
Qed.

Lemma walk : forall k c,
  (length (List.filter (above c) maps) <= k)%nat ->
  c mod 4096 = 0 -> FLOOR <= c -> c + nZ + pot nZ c maps <= CEIL ->
  exists a, MmapAndMprotect.Mmap.vm_find_base h nZ = Some a.
Proof.
  induction k as [|k IH]; intros c Hk Hal Hfl Hinv.
  - destruct (walk_step c Hal Hfl Hinv) as [Hok|(e & Hin & Hab & Hlo)]; [exact Hok|].
    exfalso. assert (HinF : In e (List.filter (above c) maps)) by (apply filter_In; auto).
    destruct (List.filter (above c) maps); [destruct HinF| cbn in Hk; lia].
  - destruct (walk_step c Hal Hfl Hinv) as [Hok|(e & Hin & Hab & Hlo)]; [exact Hok|].
    set (c' := page_round_up_Z (ghi e)).
    pose proof (page_round_up_Z_bounds (ghi e)) as [R1 R2]. fold c' in R1, R2.
    assert (Hhi : c < ghi e). { unfold above in Hab. apply andb_prop in Hab as [_ Hab]. apply Z.ltb_lt in Hab. exact Hab. }
    assert (Hcc : c <= c') by lia.
    destruct (filter_above_drop c c' maps e Hcc Hin Hab R1) as [D1 D2].
    apply (IH c').
    + lia.
    + apply page_round_up_Z_aligned'.
    + lia.
    + unfold pot in *. unfold ghi in *. pose proof (gsz_nonneg e).
      pose proof (sum_sz_nonneg (List.filter (above c') maps)). nia.
Qed.
End Walk.

Theorem vm_gap_available_intro : forall h nZ,
  0 < nZ -> CEIL <= alloc_top h ->
  let maps := vm_reserved h ++ vm_maps h in
  (Z.of_nat (length (List.filter in_band_b maps)) + 1) * (nZ + 4095) + live_bytes maps <= CEIL - FLOOR ->
  MmapAndMprotect.Mmap.vm_gap_available h nZ = true.
Proof.
  intros h nZ HnZ Htop maps Hb. unfold MmapAndMprotect.Mmap.vm_gap_available.
  assert (Hinv : FLOOR + nZ + pot nZ FLOOR maps <= CEIL).
  { unfold pot. rewrite <- sum_sz_live_bytes in Hb.
    assert (L1 : (length (List.filter (above FLOOR) maps) <= length (List.filter in_band_b maps))%nat).
    { unfold above. clear. induction maps as [|e l IH]; cbn; [lia|]. destruct (in_band_b e); cbn; [destruct (_ <? _); cbn; lia| lia]. }
    pose proof (sum_sz_filter_le (above FLOOR) maps). pose proof (sum_sz_nonneg maps).
    assert (M : Z.of_nat (length (List.filter (above FLOOR) maps)) * (nZ + 4095)
                <= Z.of_nat (length (List.filter in_band_b maps)) * (nZ + 4095)) by (apply Z.mul_le_mono_nonneg_r; lia).
    lia. }
  destruct (walk h nZ HnZ Htop (length (List.filter (above FLOOR) maps)) FLOOR (le_n _) FLOOR_aligned (Z.le_refl _) Hinv) as [a ->].
  reflexivity.
Qed.

Corollary vm_gap_available_intro_N : forall h nZ N R T,
  0 < nZ <= R -> CEIL <= alloc_top h ->
  let maps := vm_reserved h ++ vm_maps h in
  Z.of_nat (length (List.filter in_band_b maps)) <= N ->
  live_bytes maps <= T ->
  (N + 1) * (R + 4095) + T <= CEIL - FLOOR ->
  MmapAndMprotect.Mmap.vm_gap_available h nZ = true.
Proof.
  intros h nZ N R T HnZ Htop maps HN HT HB. apply vm_gap_available_intro; [lia| exact Htop|]. fold maps.
  set (L := Z.of_nat (length (List.filter in_band_b maps))) in *.
  assert (M1 : (L + 1) * (nZ + 4095) <= (N + 1) * (nZ + 4095)) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (M2 : (N + 1) * (nZ + 4095) <= (N + 1) * (R + 4095)) by (apply Z.mul_le_mono_nonneg_l; subst L; lia).
  lia.
Qed.
End Gap.

Module KLink.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad STree MallocAnd3More.Malloc KInv KStepAnd2More.PState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition wz (z : Z) : word := Z_to_bv 64 z.
Definition went (b n : Z) : word * word := (wz b, wz n).
Definition wwZ (e : word * word) : Z * Z := (bv_unsigned (fst e), bv_unsigned (snd e)).
Definition elo (e : word * word) : Z := bv_unsigned (fst e).
Definition ehi (e : word * word) : Z := bv_unsigned (fst e) + bv_unsigned (snd e).

Definition wcov (maps : list (word * word)) (lo hi : Z) : Prop :=
  forall x, lo <= x < hi -> exists e, In e maps /\ elo e <= x < ehi e.

Definition edisj (e1 e2 : word * word) : Prop := ehi e1 <= elo e2 \/ ehi e2 <= elo e1.
Inductive pwdisj : list (word * word) -> Prop :=
| pwdisj_nil : pwdisj []
| pwdisj_cons e l : (forall e', In e' l -> edisj e e') -> pwdisj l -> pwdisj (e :: l).
Definition vmwf (maps : list (word * word)) : Prop :=
  (forall e, In e maps -> elo e < ehi e <= 2^64) /\ pwdisj maps.

Definition brk_disj (L : mled) (b n : Z) : Prop :=
  forall b0 l0, ld_brkreg L = Some (b0, l0) -> b + n <= b0 + PGSZ \/ b0 + l0 <= b.

Record KL (L : mled) (pbrk : Z) (mo : Model) : Prop := mkKL {
  kl_minv : minv mo;
  kl_halt : m_halted mo = None;
  kl_wf : vmwf (vm_maps (m_vmmaps mo));
  (* the ledger is the image's reservations [R0] (what the heap's ghost [ld_resv] knows, below [start_brk]) followed by
     the vDSO pair [rx] ([State.init_reserved]): at most two entries and 20 pages, at or above [start_brk + 4 pages]. *)
  kl_resv : exists R0 rx, vm_reserved (m_vmmaps mo) = R0 ++ rx /\ ld_resv L = map wwZ R0
      /\ (forall e, In e R0 -> ehi e <= bv_unsigned (vm_start_brk (m_vmmaps mo)))
      /\ (forall e, In e rx -> bv_unsigned (vm_start_brk (m_vmmaps mo)) + 4 * PGSZ <= elo e)
      /\ (length rx <= 2)%nat /\ live_bytes rx <= 0x14000;
  kl_resv_top : forall e, In e (vm_reserved (m_vmmaps mo)) ->
      ehi e <= bv_unsigned (vm_start_brk (m_vmmaps mo))
      \/ bv_unsigned (vm_start_brk (m_vmmaps mo)) + 4 * PGSZ <= elo e;
  kl_start : 0 < bv_unsigned (vm_start_brk (m_vmmaps mo))
      /\ bv_unsigned (vm_start_brk (m_vmmaps mo)) mod PGSZ = 0
      /\ bv_unsigned (vm_start_brk (m_vmmaps mo)) <= bv_unsigned (vm_brk (m_vmmaps mo))
      /\ bv_unsigned (vm_start_brk (m_vmmaps mo)) + 4 * PGSZ <= ld_atop L;
  kl_groups : forall b l, In (b, l) (ld_groups L) ->
      0 < l < LEN_MAX /\ 0 < b /\ b mod PGSZ = 0 /\ b + mmap_len l <= ld_atop L
      /\ In (went b (mmap_len l)) (vm_maps (m_vmmaps mo)) /\ brk_disj L b (mmap_len l);
  kl_metas : forall b l k, In (b, l, k) (ld_metas L) ->
      0 < l < LEN_MAX /\ 0 < b /\ b mod PGSZ = 0 /\ b + mmap_len l <= ld_atop L
      /\ 0 <= k /\ (1 + k) * PGSZ <= mmap_len l
      /\ In (went b (mmap_len l)) (vm_maps (m_vmmaps mo)) /\ brk_disj L b (mmap_len l)
      /\ (forall q, 1 + k <= q -> (q + 1) * PGSZ <= mmap_len l ->
            exists e, In e (vm_noaccess (m_vmmaps mo)) /\ elo e <= b + q * PGSZ /\ b + q * PGSZ + PGSZ <= ehi e);
  kl_distinct : List.NoDup (map fst (ld_groups L) ++ map (fun m => fst (fst m)) (ld_metas L));
  kl_brkreg : forall b l, ld_brkreg L = Some (b, l) ->
      0 < b /\ b mod PGSZ = 0 /\ 2 * PGSZ <= l /\ l mod PGSZ = 0 /\ b + l <= ld_atop L
      /\ wcov (vm_maps (m_vmmaps mo)) (b + PGSZ) (b + l);
  kl_phase : match ld_brk L with
      | BPUntried => vm_brk (m_vmmaps mo) = vm_start_brk (m_vmmaps mo) /\ ld_brkreg L = None
      | BPQueried cur => cur = bv_unsigned (vm_start_brk (m_vmmaps mo))
          /\ bv_unsigned (vm_brk (m_vmmaps mo)) = cur /\ pbrk = cur /\ ld_brkreg L = None
      | BPGuard cur => cur = bv_unsigned (vm_start_brk (m_vmmaps mo))
          /\ bv_unsigned (vm_brk (m_vmmaps mo)) = cur + 2 * PGSZ /\ pbrk = cur + 2 * PGSZ
          /\ ld_brkreg L = None /\ cur + 2 * PGSZ <= ld_atop L
          /\ (exists e, In e (vm_maps (m_vmmaps mo)) /\ elo e <= cur /\ cur + 2 * PGSZ <= ehi e)
          /\ (forall b l, In (b, l) (ld_groups L) -> b + mmap_len l <= cur \/ cur + 2 * PGSZ <= b)
          /\ (forall b l k, In (b, l, k) (ld_metas L) -> b + mmap_len l <= cur \/ cur + 2 * PGSZ <= b)
      | BPLive => exists b l, ld_brkreg L = Some (b, l) /\ bv_unsigned (vm_brk (m_vmmaps mo)) = b + l /\ pbrk = b + l
      | BPDead => True
      end;
  kl_atop : ld_atop L = alloc_top (m_vmmaps mo);
  (* every mapping is free of the reserved ledger (placement grants only [region_free (vm_reserved ++ vm_maps)] ranges),
     and the vDSO pair [check_mprotect] tests is part of that ledger. Together: a range inside a mapping misses the
     pair. *)
  kl_mres : forall e, In e (vm_maps (m_vmmaps mo)) -> region_free (vm_reserved (m_vmmaps mo)) (fst e) (snd e) = true;
  kl_vin : incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo)) }.

Lemma live_bytes_app_kl : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a n] l1 IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.

Lemma reserved_top_ge_kl : forall l e, In e l -> ehi e <= reserved_top l.
Proof.
  induction l as [|[a sz] l IH]; intros e Hin; [destruct Hin|].
  cbn [reserved_top]. destruct Hin as [<-|Hin]; unfold ehi; cbn [fst snd]; [lia|]. specialize (IH e Hin). unfold ehi in IH. lia.
Qed.

Lemma vdso_reserved_size : forall kb top,
  (length (vdso_reserved kb top) <= 2)%nat /\ live_bytes (vdso_reserved kb top) <= 0x14000.
Proof.
  intros kb top. pose proof (vdso_text_pages_pos kb). pose proof (vdso_text_pages_le kb).
  unfold vdso_reserved. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; cbn [length live_bytes]; [lia|].
  rewrite !bv_unsigned_Z_to_bv_u64 by (unfold two_pow_64, vdso_vvar_pages, page_size in *; lia).
  unfold vdso_vvar_pages, page_size. lia.
Qed.

(* The ledger [init_model] starts from: the image's reservations, then the vDSO
   pair under [min mbase (sp - stack_max_size)], far above any brk start. *)
Lemma KL_resv_init : forall segs brk0 mbase sp lim inp,
  valid_brk segs brk0 -> reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase -> sp_window_lo <= bv_unsigned sp ->
  let h := m_vmmaps (init_model (segments_reserved segs) brk0 mbase sp lim inp) in
  (exists R0 rx, vm_reserved h = R0 ++ rx /\ map wwZ (segments_reserved segs) = map wwZ R0
      /\ (forall e, In e R0 -> ehi e <= bv_unsigned (vm_start_brk h))
      /\ (forall e, In e rx -> bv_unsigned (vm_start_brk h) + 4 * PGSZ <= elo e)
      /\ (length rx <= 2)%nat /\ live_bytes rx <= 0x14000)
  /\ (forall e, In e (vm_reserved h) ->
        ehi e <= bv_unsigned (vm_start_brk h) \/ bv_unsigned (vm_start_brk h) + 4 * PGSZ <= elo e)
  /\ live_bytes (vm_reserved h) <= live_bytes (segments_reserved segs) + 0x14000.
Proof.
  intros segs brk0 mbase sp lim inp (Hlo & Hhi & Hal) Hlow Hmb Hsp h.
  set (T := page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size))).
  assert (ER : vm_reserved h = segments_reserved segs ++ vdso_reserved (in_kernel inp) T)
    by (subst h T; rewrite m_vmmaps_init_model; reflexivity).
  assert (ESB : vm_start_brk h = brk0) by (subst h; rewrite m_vmmaps_init_model; reflexivity).
  pose proof (vdso_len_bounds (in_kernel inp)) as VL.
  pose proof (bv_unsigned_in_range 64 mbase) as RM. unfold bv_modulus in RM. cbn in RM.
  assert (HT : Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size) - 4096 < T
               <= Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)).
  { subst T. unfold page_round_down_Z, page_size. Z.div_mod_to_equations. lia. }
  assert (HX : forall e, In e (vdso_reserved (in_kernel inp) T) -> bv_unsigned brk0 + 4 * PGSZ <= elo e).
  { intros [a n] Hin. destruct (vdso_reserved_above (in_kernel inp) T a n ltac:(unfold two_pow_64; lia) Hin) as [A1 _].
    unfold elo. cbn [fst]. unfold mmap_base_min, sp_window_lo, PGSZ, page_size, stack_max_size in *. lia. }
  assert (HR : forall e, In e (segments_reserved segs) -> ehi e <= bv_unsigned brk0)
    by (intros e He; pose proof (reserved_top_ge_kl _ _ He); lia).
  destruct (vdso_reserved_size (in_kernel inp) T) as [LN LB].
  rewrite ER, ESB. split; [|split].
  - exists (segments_reserved segs), (vdso_reserved (in_kernel inp) T).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HR|]. split; [exact HX|]. split; assumption.
  - intros e He. apply in_app_or in He as [He|He]; [left; exact (HR e He)| right; exact (HX e He)].
  - rewrite live_bytes_app_kl. lia.
Qed.

Lemma KL_vin_init : forall reserved brk0 mbase sp lim inp,
  incl (vdso_reserved (m_kernel (init_model reserved brk0 mbase sp lim inp))
                      (vdso_top (m_vmmaps (init_model reserved brk0 mbase sp lim inp))))
       (vm_reserved (m_vmmaps (init_model reserved brk0 mbase sp lim inp))).
Proof.
  intros. rewrite vm_reserved_init_model.
  assert (EK : m_kernel (init_model reserved brk0 mbase sp lim inp) = in_kernel inp) by reflexivity.
  rewrite EK. intros x Hx. apply in_or_app. right. exact Hx.
Qed.

(* with_vdso keeps every field KL reads (maps, kernel, halt state); minv does not read the vDSO field. The run starts at
   with_vdso of init_model (TopLevel mo0). *)
Lemma KL_with_vdso : forall L pbrk v mo, KL L pbrk mo -> KL L pbrk (with_vdso v mo).
Proof. intros L pbrk v mo K. destruct K. constructor; assumption. Qed.

(* KL at the launch, from KL_resv_init and KL_vin_init. The one launch proof of this library's ledger:
   Spec/LB_WNtfAnd7More.ModelInv GI_init and Spec/LB_WMallocAnd3More.LB_Init QI_init both apply it. R is the ledger's
   reserved list, given as an equation so that callers can pass Lib/RegsEquivAnd2More.Image reservedZ (which unfolds to
   map wwZ). *)
Lemma KL_init : forall segs brk0 mbase sp lim inp R atop pbrk,
  R = map wwZ (segments_reserved segs) ->
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->
  atop = bv_unsigned sp - stack_max_size ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase ->
  in_channel_reader inp = true ->
  KL (led_init R atop) pbrk (init_model (segments_reserved segs) brk0 mbase sp lim inp).
Proof.
  intros segs brk0 mbase sp lim inp R atop pbrk ER Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr.
  pose proof Hvb as (Hlo & Hhi & Hal).
  pose proof alloc_ceiling_lo_val as Hclo.
  destruct (KL_resv_init segs brk0 mbase sp lim inp Hvb Hlow Hmb (proj1 Hsp)) as (Kres & Ktop & _).
  pose proof (KL_vin_init (segments_reserved segs) brk0 mbase sp lim inp) as Kvin.
  assert (Esb : vm_start_brk (m_vmmaps (init_model (segments_reserved segs) brk0 mbase sp lim inp)) = brk0) by reflexivity.
  assert (Ebk : vm_brk (m_vmmaps (init_model (segments_reserved segs) brk0 mbase sp lim inp)) = brk0) by reflexivity.
  assert (Emp : vm_maps (m_vmmaps (init_model (segments_reserved segs) brk0 mbase sp lim inp)) = []) by reflexivity.
  assert (Esp : vm_init_sp (m_vmmaps (init_model (segments_reserved segs) brk0 mbase sp lim inp)) = sp) by reflexivity.
  constructor.
  - apply minv_init; [exact Hsp| exact Hrdr].
  - reflexivity.
  - rewrite Emp. split; [intros e []| apply pwdisj_nil].
  - destruct Kres as (R0 & rx & E1 & E2 & E3 & E4 & E5 & E6). exists R0, rx.
    split; [exact E1|]. split; [cbn [ld_resv led_init]; rewrite ER; exact E2|].
    split; [exact E3|]. split; [exact E4|]. split; [exact E5| exact E6].
  - exact Ktop.
  - cbn [ld_atop led_init]. rewrite Esb, Ebk. unfold PGSZ in *. unfold page_size in Hal.
    unfold alloc_ceiling_lo, sp_window_lo, stack_max_size in *. lia.
  - intros b l [].
  - intros b l k [].
  - apply List.NoDup_nil.
  - intros b l H. discriminate.
  - cbn [ld_brk led_init ld_brkreg]. split; [rewrite Esb, Ebk; reflexivity| reflexivity].
  - cbn [ld_atop led_init]. unfold alloc_top. rewrite Esp. exact Eatop.
  - intros e He. rewrite Emp in He. destruct He.
  - exact Kvin.
Qed.

Definition frame_ok (G : PState -> Model -> Prop) : Prop :=
  forall s s' mo mo', ps_fa s' = ps_fa s -> ps_so s' = ps_so s -> vm_only mo mo' -> G s mo -> G s' mo'.


Definition ev_step_post (L : mled) (e : ev) (G : PState -> Model -> Prop) (s0 : PState)
  : Z -> PState -> Model -> Prop :=
  fun z s mo => answer_ok L e z = true /\ KL (event_post L e z) (ps_brk s) mo /\ G s mo
                /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0.


Lemma vm_only_init_sp : forall m m', vm_only m m' -> vm_init_sp (m_vmmaps m') = vm_init_sp (m_vmmaps m).
Proof. intros m m' (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma alloc_top_of_init_sp : forall h h', vm_init_sp h' = vm_init_sp h -> alloc_top h' = alloc_top h.
Proof. intros h h' H. unfold alloc_top. rewrite H. reflexivity. Qed.

Lemma KL_atop_range : forall L pbrk mo, KL L pbrk mo -> alloc_ceiling_lo <= ld_atop L <= alloc_ceiling.
Proof. intros L pbrk mo HK. rewrite (kl_atop _ _ _ HK). apply minv_alloc_top. exact (kl_minv _ _ _ HK). Qed.
Lemma KL_atop_lt : forall L pbrk mo, KL L pbrk mo -> 0 < ld_atop L < 2^63.
Proof. intros L pbrk mo HK. pose proof (KL_atop_range _ _ _ HK). rewrite alloc_ceiling_val, alloc_ceiling_lo_val in *. lia. Qed.
End KLink.

Module LB_Logic.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import StdioAnd5More.Monad StdioAnd5More.MSafe StepB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition live (mo : Model) : Z := vm_live_bytes (m_vmmaps mo).


Fixpoint twl {R} (B : Z) (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => NF n mo /\ forall rsp mo' evs, nstep n mo rsp mo' evs -> live mo' <= B /\ twl B (k rsp) mo' P
  end.

Lemma twl_mono : forall {R} B (t : itree node R) mo (P P' : R -> Model -> Prop),
  twl B t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twl B t mo P'.
Proof.
  intros R B t. induction t as [r|n k IH]; intros mo P P' H HP; cbn -[NF] in *.
  - apply HP. exact H.
  - destruct H as [HN H]. split; [exact HN|].
    intros rsp mo' evs Hst. destruct (H rsp mo' evs Hst) as [HB Hk]. split; [exact HB|]. eapply IH; eauto.
Qed.

Lemma twl_bind : forall {A R} B (t : itree node A) (f : A -> itree node R) mo (P : R -> Model -> Prop),
  twl B t mo (fun a mo1 => twl B (f a) mo1 P) -> twl B (ITree.bind node t f) mo P.
Proof.
  intros A R B t. induction t as [r|n k IH]; intros f mo P H; cbn -[NF] in *.
  - exact H.
  - destruct H as [HN H]. split; [exact HN|].
    intros rsp mo' evs Hst. destruct (H rsp mo' evs Hst) as [HB Hk]. split; [exact HB|]. apply IH. exact Hk.
Qed.

Lemma twl_tlive : forall {R} B (t : itree node R) mo P, twl B t mo P -> tlive B t mo.
Proof.
  intros R B t. induction t as [r|n k IH]; intros mo P H; cbn -[NF] in *; [exact I|].
  destruct H as [_ H].
  intros rsp mo' evs Hst. destruct (H rsp mo' evs Hst) as [HB Hk]. split; [exact HB|]. eapply IH. exact Hk.
Qed.

Lemma twl_tnf : forall {R} B (t : itree node R) mo P, twl B t mo P -> tnf t mo.
Proof.
  intros R B t. induction t as [r|n k IH]; intros mo P H; cbn -[NF] in *; [exact I|].
  destruct H as [HN H]. split; [exact HN|].
  intros rsp mo' evs Hst. destruct (H rsp mo' evs Hst) as [HB Hk]. eapply IH. exact Hk.
Qed.

Definition etwl {A} (B : Z) (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twl B t mo (fun r mo1 => match r with Unr => True | Ok a => Q a mo1 end).

Lemma etwl_mono : forall {A} B (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwl B t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwl B t mo Q'.
Proof.
  intros A B t mo Q Q' H HQ. unfold etwl in *. eapply twl_mono; [exact H|]. intros [|a] mo1; cbn; auto.
Qed.

Lemma etwl_ebind : forall {A C} B (t : itree node (exc A)) (f : A -> itree node (exc C)) mo Q,
  etwl B t mo (fun a mo1 => etwl B (f a) mo1 Q) -> etwl B (ebind t f) mo Q.
Proof.
  intros A C B t f mo Q H. unfold etwl, ebind in *. apply twl_bind.
  eapply twl_mono; [exact H|]. intros [|a] mo1 Ha; cbn; [exact I| exact Ha].
Qed.

Lemma etwl_tlive : forall {A} B (t : itree node (exc A)) mo Q, etwl B t mo Q -> tlive B t mo.
Proof. intros A B t mo Q H. eapply twl_tlive. exact H. Qed.

Lemma etwl_tnf : forall {A} B (t : itree node (exc A)) mo Q, etwl B t mo Q -> tnf t mo.
Proof. intros A B t mo Q H. eapply twl_tnf. exact H. Qed.

Section MSpecL.
Context {St : Type}.
Variable B : Z.

Definition mspecL {A} (P : assn St) (m : M St A) (Q : A -> assn St) : Prop :=
  forall s mo, P s mo -> etwl B (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

Lemma mspecL_ret {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecL P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspecL_bind {A C} (m : M St A) (f : A -> M St C) (P : assn St) (Q1 : A -> assn St) (Q : C -> assn St) :
  mspecL P m Q1 -> (forall a, mspecL (Q1 a) (f a) Q) -> mspecL P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind. apply etwl_ebind.
  eapply etwl_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspecL_conseq {A} (m : M St A) (P P' : assn St) (Q Q' : A -> assn St) :
  mspecL P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecL P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply etwl_mono; [exact (Hm s mo (HP _ _ HP'))|]. intros [a s1] mo1; cbn; auto.
Qed.

Lemma mspecL_pre {A} (m : M St A) (P P' : assn St) (Q : A -> assn St) :
  mspecL P m Q -> (forall s mo, P' s mo -> P s mo) -> mspecL P' m Q.
Proof. intros Hm HP. eapply mspecL_conseq; eauto. Qed.

Lemma mspecL_post {A} (m : M St A) (P : assn St) (Q Q' : A -> assn St) :
  mspecL P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecL P m Q'.
Proof. intros Hm HQ. eapply mspecL_conseq; eauto. Qed.

Lemma mspecL_munr {A} (P : assn St) (Q : A -> assn St) : mspecL P munr Q.
Proof. intros s mo _. exact I. Qed.

Lemma mspecL_get (P : assn St) : mspecL P mget (fun s' s mo => s' = s /\ P s mo).
Proof. intros s mo HP. cbn. auto. Qed.

Lemma mspecL_upd' (P : assn St) (Q : unit -> assn St) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspecL P (mupd f) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspecL_sys {A} (n : node) (dec : resp -> option A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> NF n mo) ->
  (forall s mo, P s mo ->
     forall rsp mo' evs, nstep n mo rsp mo' evs -> live mo' <= B /\ forall a, dec rsp = Some a -> Q a s mo') ->
  mspecL P (msys n dec) Q.
Proof.
  intros HN H s mo HP. unfold msys, enode. cbn -[NF]. split; [exact (HN s mo HP)|]. intros rsp mo' evs Hst.
  destruct (H s mo HP rsp mo' evs Hst) as [HB HQ]. split; [exact HB|].
  destruct (dec rsp) as [a|]; cbn; [apply HQ; reflexivity| exact I].
Qed.

Lemma mspecL_if {A} (b : bool) (m1 m2 : M St A) (P : assn St) Q :
  (b = true -> mspecL P m1 Q) -> (b = false -> mspecL P m2 Q) -> mspecL P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma mspecL_if_pre {A} (b : bool) (m1 m2 : M St A) (P : assn St) Q :
  mspecL (fun s mo => P s mo /\ b = true) m1 Q -> mspecL (fun s mo => P s mo /\ b = false) m2 Q ->
  mspecL P (if b then m1 else m2) Q.
Proof. intros H1 H2 s mo HP. destruct b; [apply H1|apply H2]; auto. Qed.

Lemma mspecL_exI {A X} (P : X -> assn St) (m : M St A) (Q : A -> assn St) :
  (forall x, mspecL (P x) m Q) -> mspecL (fun s mo => exists x, P x s mo) m Q.
Proof. intros H s mo [x HP]. exact (H x s mo HP). Qed.

Lemma mspecL_pure {A} (P : assn St) (phi : Prop) (m : M St A) (Q : A -> assn St) :
  (phi -> mspecL P m Q) -> mspecL (fun s mo => P s mo /\ phi) m Q.
Proof. intros H s mo [HP Hphi]. exact (H Hphi s mo HP). Qed.

Lemma mspecL_pure_l {A} (P : assn St) (phi : Prop) (m : M St A) (Q : A -> assn St) :
  (phi -> mspecL P m Q) -> mspecL (fun s mo => phi /\ P s mo) m Q.
Proof. intros H s mo [Hphi HP]. exact (H Hphi s mo HP). Qed.

Lemma mspecL_pointwise {A} (P : assn St) (m : M St A) (Q : A -> assn St) :
  (forall s mo, P s mo -> mspecL (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mspecL P m Q.
Proof. intros H s mo HP. apply (H s mo HP). auto. Qed.

Lemma mspecL_loop {X R} (body : X -> M St (X + R)) (I : X -> assn St) (Q : R -> assn St) :
  (forall x, mspecL (I x) (body x) (fun r s mo => match r with inl x' => I x' s mo | inr v => Q v s mo end)) ->
  forall fuel x, mspecL (I x) (mloop fuel body x) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros x; cbn [mloop].
  - apply mspecL_munr.
  - eapply mspecL_bind; [apply Hb|]. intros [x'|v]; cbn; [apply IH|]. apply mspecL_ret. auto.
Qed.

Lemma mspecL_seq {A C} (m : M St A) (f : A -> M St C) (P R : assn St) (Q : C -> assn St) :
  mspecL P m (fun _ => R) -> (forall a, mspecL R (f a) Q) -> mspecL P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspecL_bind; [exact Hm|]. intros a. apply Hf. Qed.

Lemma mspecL_program {A} (P : assn St) (m : M St A) (Q : A -> assn St) s mo :
  mspecL P m Q -> P s mo ->
  forall {C} (f : A * St -> itree node (exc C)),
  (forall a s' mo', Q a s' mo' -> etwl B (f (a, s')) mo' (fun _ _ => True)) ->
  tlive B (ebind (m s) f) mo /\ tnf (ebind (m s) f) mo.
Proof.
  intros Hm HP C f Hf.
  assert (E : etwl B (ebind (m s) f) mo (fun _ _ => True)).
  { apply etwl_ebind. eapply etwl_mono; [exact (Hm s mo HP)|]. intros [a s'] mo' HQ. cbn in HQ. apply Hf. exact HQ. }
  split; [eapply etwl_tlive; exact E| eapply etwl_tnf; exact E].
Qed.

End MSpecL.

Arguments mspecL {St} B {A} P m Q.
End LB_Logic.

Module MSafeP.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import StdioAnd5More.Monad StdioAnd5More.MSafe StepB.
Import Printf_piecesAnd4More.Keeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.


Definition nstepP (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  nstep n mo rsp mo' evs /\ (nf_node n -> errno_of (eff_ret rsp) = None).

Lemma nstepP_of_NF : forall n mo rsp mo' evs, NF n mo -> nstep n mo rsp mo' evs -> nstepP n mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs HN Hst. split; [exact Hst|]. intros Hn.
  destruct n; cbn in Hn; try contradiction; exact (HN _ _ _ Hst).
Qed.


Fixpoint twfP {R} (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => nsafe n mo /\ forall rsp mo' evs, nstepP n mo rsp mo' evs -> twfP (k rsp) mo' P
  end.

Lemma twf_twfP : forall {R} (t : itree node R) mo P, twf t mo P -> twfP t mo P.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P H; cbn in *; [exact H|].
  destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs [Hst _]. apply IH. eapply Hk. exact Hst.
Qed.

Lemma twfP_transfer : forall {R} (t : itree node R) mo P, twfP t mo P -> tnf t mo -> twf t mo P.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P H HN; cbn in *; [exact H|].
  destruct H as [Hs Hk]. destruct HN as [HNF HNk]. split; [exact Hs|]. intros rsp mo' evs Hst.
  apply IH; [| exact (HNk _ _ _ Hst)]. apply (Hk rsp mo' evs). apply nstepP_of_NF; assumption.
Qed.

Lemma twfP_mono : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twfP t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twfP t mo P'.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH; eauto.
Qed.

Lemma twfP_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo (P : B -> Model -> Prop),
  twfP t mo (fun a mo1 => twfP (f a) mo1 P) -> twfP (ITree.bind node t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH]; intros f mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. eapply Hk; eauto.
Qed.

Definition etwfP {A} (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twfP t mo (fun r mo1 => match r with Unr => False | Ok a => Q a mo1 end).

Lemma etwf_etwfP : forall {A} (t : itree node (exc A)) mo Q, etwf t mo Q -> etwfP t mo Q.
Proof. intros A t mo Q H. apply twf_twfP. exact H. Qed.

Lemma etwfP_mono : forall {A} (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwfP t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwfP t mo Q'.
Proof.
  intros A t mo Q Q' H HQ. unfold etwfP in *. eapply twfP_mono; [exact H|].
  intros [|a] mo1; cbn; auto.
Qed.

Lemma etwfP_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo Q,
  etwfP t mo (fun a mo1 => etwfP (f a) mo1 Q) -> etwfP (ebind t f) mo Q.
Proof.
  intros A B t f mo Q H. unfold etwfP, ebind in *. apply twfP_bind.
  eapply twfP_mono; [exact H|]. intros [|a] mo1 Ha; cbn; [destruct Ha| exact Ha].
Qed.

Lemma etwfP_leaves : forall {A} (t : itree node (exc A)) mo,
  etwfP t mo (fun _ _ => False) -> tnf t mo -> leaves_unreachable_m nstep t mo /\ tsafe nstep nsafe t mo.
Proof.
  intros A t mo H HN. apply etwf_leaves. unfold etwf. eapply twfP_transfer; [exact H| exact HN].
Qed.


Section MSpecP.
Context {St : Type}.

Definition mspecP {A} (P : assn St) (m : M St A) (Q : A -> assn St) : Prop :=
  forall s mo, P s mo -> etwfP (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

Lemma mspec_mspecP {A} (P : assn St) (m : M St A) (Q : A -> assn St) : mspec P m Q -> mspecP P m Q.
Proof. intros H s mo HP. apply etwf_etwfP. exact (H s mo HP). Qed.

Lemma mspecP_ret {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecP P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspecP_bind {A B} (m : M St A) (f : A -> M St B) (P : assn St) (Q1 : A -> assn St) (Q : B -> assn St) :
  mspecP P m Q1 -> (forall a, mspecP (Q1 a) (f a) Q) -> mspecP P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind. apply etwfP_ebind.
  eapply etwfP_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspecP_conseq {A} (m : M St A) (P P' : assn St) (Q Q' : A -> assn St) :
  mspecP P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecP P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply etwfP_mono; [exact (Hm s mo (HP _ _ HP'))|].
  intros [a s1] mo1; cbn; auto.
Qed.

Lemma mspecP_post {A} (m : M St A) (P : assn St) (Q Q' : A -> assn St) :
  mspecP P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecP P m Q'.
Proof. intros Hm HQ. eapply mspecP_conseq; eauto. Qed.

Lemma mspecP_sys {A} (n : node) (dec : resp -> option A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo ->
     nsafe n mo /\
     forall rsp mo' evs, nstep n mo rsp mo' evs -> exists a, dec rsp = Some a /\ Q a s mo') ->
  mspecP P (msys n dec) Q.
Proof.
  intros H s mo HP. destruct (H s mo HP) as [Hs Hk]. unfold msys. cbn. split; [exact Hs|].
  intros rsp mo' evs [Hst _]. destruct (Hk rsp mo' evs Hst) as (a & -> & HQ). exact HQ.
Qed.

Lemma mspecP_exI {A X} (P : X -> assn St) (m : M St A) (Q : A -> assn St) :
  (forall x, mspecP (P x) m Q) -> mspecP (fun s mo => exists x, P x s mo) m Q.
Proof. intros H s mo [x HP]. exact (H x s mo HP). Qed.

Lemma mspecP_pure {A} (P : assn St) (phi : Prop) (m : M St A) (Q : A -> assn St) :
  (phi -> mspecP P m Q) -> mspecP (fun s mo => P s mo /\ phi) m Q.
Proof. intros H s mo [HP Hphi]. exact (H Hphi s mo HP). Qed.

Lemma mspecP_seq {A B} (m : M St A) (f : A -> M St B) (P R : assn St) (Q : B -> assn St) :
  mspecP P m (fun _ => R) -> (forall a, mspecP R (f a) Q) -> mspecP P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspecP_bind; [exact Hm|]. intros a. apply Hf. Qed.

Lemma mspecP_program {A} (P : assn St) (m : M St A) s mo :
  mspecP P m (fun _ _ _ => False) -> P s mo ->
  forall {B} (f : A * St -> itree node (exc B)),
  tnf (ebind (m s) f) mo ->
  leaves_unreachable_m nstep (ebind (m s) f) mo /\ tsafe nstep nsafe (ebind (m s) f) mo.
Proof.
  intros Hm HP B f HN. apply etwfP_leaves; [| exact HN]. apply etwfP_ebind.
  eapply etwfP_mono; [exact (Hm s mo HP)|]. intros [a s'] mo' [].
Qed.

End MSpecP.

Arguments mspecP {St A} P m Q.
End MSafeP.

Module CLogic.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe MSafeP StepB LB_Logic CMonad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Lemma twfP_hmap : forall {R R'} (g : R -> hist -> R') (t : itree node R) h mo (P' : R' -> Model -> Prop),
  twfP t mo (fun r mo1 => forall h', P' (g r h') mo1) -> twfP (hmap g t h) mo P'.
Proof.
  intros R R' g t. induction t as [r|n k IH]; intros h mo P' H; cbn in *.
  - apply H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. eapply Hk; eauto.
Qed.

Lemma twl_hmap : forall {R R'} B (g : R -> hist -> R') (t : itree node R) h mo (P' : R' -> Model -> Prop),
  twl B t mo (fun r mo1 => forall h', P' (g r h') mo1) -> twl B (hmap g t h) mo P'.
Proof.
  intros R R' B g t. induction t as [r|n k IH]; intros h mo P' H; cbn -[NF] in *.
  - apply H.
  - destruct H as [HN Hk]. split; [exact HN|]. intros rsp mo' evs Hst.
    destruct (Hk rsp mo' evs Hst) as [HB Hk']. split; [exact HB|]. apply IH. exact Hk'.
Qed.

Section CSpecP.
Context {St : Type}.
Local Notation assn := (assn St).

Lemma mspecP_mtag {A} (P : assn) (m : M St A) (Q : A -> assn) h :
  mspecP P m Q -> mspecP P (mtag m h) (fun ah => Q (fst ah)).
Proof.
  intros H s mo HP. unfold mtag, etwfP. apply twfP_hmap. eapply twfP_mono; [exact (H s mo HP)|].
  intros [|[a s1]] mo1 H1 h'; cbn in *; exact H1.
Qed.

Definition cspecP {A} (P : assn) (mc : MC St A) (Q : A -> assn) : Prop :=
  forall D h, mspecP P (RESX D h mc) (fun ah => Q (fst ah)).

Lemma cspecP_lift {A} (P : assn) (m : M St A) (Q : A -> assn) : mspecP P m Q -> cspecP P (clift m) Q.
Proof. intros H D h. rewrite RESX_lift. apply mspecP_mtag. exact H. Qed.

Lemma cspecP_ret {A} (a : A) (P : assn) (Q : A -> assn) : (forall s mo, P s mo -> Q a s mo) -> cspecP P (cmret a) Q.
Proof. intros H D h. rewrite RESX_ret. apply mspecP_ret. exact H. Qed.

Lemma cspecP_bind {A B} (mc : MC St A) (fc : A -> MC St B) (P : assn) (Q1 : A -> assn) (Q : B -> assn) :
  cspecP P mc Q1 -> (forall a, cspecP (Q1 a) (fc a) Q) -> cspecP P (cmbind mc fc) Q.
Proof. intros H1 H2 D h. rewrite RESX_bind. eapply mspecP_bind; [apply H1|]. intros ah. apply H2. Qed.

Lemma cspecP_seq {A B} (mc : MC St A) (fc : A -> MC St B) (P R : assn) (Q : B -> assn) :
  cspecP P mc (fun _ => R) -> (forall a, cspecP R (fc a) Q) -> cspecP P (cmbind mc fc) Q.
Proof. intros H1 H2. eapply cspecP_bind; [exact H1| exact H2]. Qed.

Lemma cspecP_choice {A} (a b : MC St A) (P : assn) (Q : A -> assn) : cspecP P a Q -> cspecP P b Q -> cspecP P (cchoice a b) Q.
Proof. intros Ha Hb D h. rewrite RESX_choice. destruct (D h); [apply Ha| apply Hb]. Qed.

Lemma cspecP_if {A} (b : bool) (m1 m2 : MC St A) (P : assn) Q :
  (b = true -> cspecP P m1 Q) -> (b = false -> cspecP P m2 Q) -> cspecP P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.

Lemma cspecP_pure {A} (P : assn) (phi : Prop) (mc : MC St A) (Q : A -> assn) :
  (phi -> cspecP P mc Q) -> cspecP (fun s mo => P s mo /\ phi) mc Q.
Proof. intros H D h. apply mspecP_pure. intros Hphi. apply (H Hphi). Qed.

Lemma cspecP_RES {A} (P : assn) (mc : MC St A) (Q : A -> assn) : cspecP P mc Q -> forall D h, mspecP P (RES D h mc) Q.
Proof.
  intros H D h. rewrite RES_RESX. eapply mspecP_bind; [apply H|]. intros ah. apply mspecP_ret. intros s mo HQ. exact HQ.
Qed.
End CSpecP.

Section CSpecL.
Context {St : Type}.
Variable B : Z.
Local Notation assn := (assn St).
Local Notation mspecL := (mspecL B).

Lemma mspecL_mtag {A} (P : assn) (m : M St A) (Q : A -> assn) h :
  mspecL P m Q -> mspecL P (mtag m h) (fun ah => Q (fst ah)).
Proof.
  intros H s mo HP. unfold mtag, etwl. apply twl_hmap. eapply twl_mono; [exact (H s mo HP)|].
  intros [|[a s1]] mo1 H1 h'; cbn in *; exact H1.
Qed.

Definition cspecL {A} (P : assn) (mc : MC St A) (Q : A -> assn) : Prop :=
  forall D h, mspecL P (RESX D h mc) (fun ah => Q (fst ah)).

Lemma cspecL_lift {A} (P : assn) (m : M St A) (Q : A -> assn) : mspecL P m Q -> cspecL P (clift m) Q.
Proof. intros H D h. rewrite RESX_lift. apply mspecL_mtag. exact H. Qed.

Lemma cspecL_ret {A} (a : A) (P : assn) (Q : A -> assn) : (forall s mo, P s mo -> Q a s mo) -> cspecL P (cmret a) Q.
Proof. intros H D h. rewrite RESX_ret. apply mspecL_ret. exact H. Qed.

Lemma cspecL_bind {A C} (mc : MC St A) (fc : A -> MC St C) (P : assn) (Q1 : A -> assn) (Q : C -> assn) :
  cspecL P mc Q1 -> (forall a, cspecL (Q1 a) (fc a) Q) -> cspecL P (cmbind mc fc) Q.
Proof. intros H1 H2 D h. rewrite RESX_bind. eapply mspecL_bind; [apply H1|]. intros ah. apply H2. Qed.

Lemma cspecL_seq {A C} (mc : MC St A) (fc : A -> MC St C) (P R : assn) (Q : C -> assn) :
  cspecL P mc (fun _ => R) -> (forall a, cspecL R (fc a) Q) -> cspecL P (cmbind mc fc) Q.
Proof. intros H1 H2. eapply cspecL_bind; [exact H1| exact H2]. Qed.

Lemma cspecL_choice {A} (a b : MC St A) (P : assn) (Q : A -> assn) : cspecL P a Q -> cspecL P b Q -> cspecL P (cchoice a b) Q.
Proof. intros Ha Hb D h. rewrite RESX_choice. destruct (D h); [apply Ha| apply Hb]. Qed.

Lemma cspecL_conseq {A} (mc : MC St A) (P P' : assn) (Q Q' : A -> assn) :
  cspecL P mc Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> cspecL P' mc Q'.
Proof. intros H HP HQ D h. eapply mspecL_conseq; [apply H| exact HP|]. intros ah s mo. apply HQ. Qed.

Lemma cspecL_pre {A} (mc : MC St A) (P P' : assn) (Q : A -> assn) :
  cspecL P mc Q -> (forall s mo, P' s mo -> P s mo) -> cspecL P' mc Q.
Proof. intros H HP. eapply cspecL_conseq; [exact H| exact HP| auto]. Qed.

Lemma cspecL_if {A} (b : bool) (m1 m2 : MC St A) (P : assn) Q :
  (b = true -> cspecL P m1 Q) -> (b = false -> cspecL P m2 Q) -> cspecL P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.

Lemma cspecL_exI {A X} (P : X -> assn) (mc : MC St A) (Q : A -> assn) :
  (forall x, cspecL (P x) mc Q) -> cspecL (fun s mo => exists x, P x s mo) mc Q.
Proof. intros H D h. apply mspecL_exI. intros x. apply H. Qed.

Lemma cspecL_pure {A} (P : assn) (phi : Prop) (mc : MC St A) (Q : A -> assn) :
  (phi -> cspecL P mc Q) -> cspecL (fun s mo => P s mo /\ phi) mc Q.
Proof. intros H D h. apply mspecL_pure. intros Hphi. apply (H Hphi). Qed.

Lemma cspecL_pure_l {A} (P : assn) (phi : Prop) (mc : MC St A) (Q : A -> assn) :
  (phi -> cspecL P mc Q) -> cspecL (fun s mo => phi /\ P s mo) mc Q.
Proof. intros H D h. apply mspecL_pure_l. intros Hphi. apply (H Hphi). Qed.

Lemma cspecL_pointwise {A} (P : assn) (mc : MC St A) (Q : A -> assn) :
  (forall s mo, P s mo -> cspecL (fun s' mo' => s' = s /\ mo' = mo) mc Q) -> cspecL P mc Q.
Proof. intros H D h. apply mspecL_pointwise. intros s mo HP. apply (H s mo HP). Qed.

Lemma cspecL_RES {A} (P : assn) (mc : MC St A) (Q : A -> assn) : cspecL P mc Q -> forall D h, mspecL P (RES D h mc) Q.
Proof.
  intros H D h. rewrite RES_RESX. eapply mspecL_bind; [apply H|]. intros ah. apply mspecL_ret. intros s mo HQ. exact HQ.
Qed.
End CSpecL.
End CLogic.

Module CMonadX.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem MemAnd3More.Exec ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import StdioAnd5More.Monad CMonad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Section ImplCX.
Variable segs : list Segment.
Local Notation implC := (implC segs (at_node segs)).

Lemma implC_bind_cong : forall {A B} (c : ctree node A) (k1 k2 : A -> ctree node B) (Q : B -> machine_state -> Prop) ms,
  (forall r ms', implC (k1 r) Q ms' -> implC (k2 r) Q ms') ->
  implC (cbind c k1) Q ms -> implC (cbind c k2) Q ms.
Proof.
  intros A B c. induction c as [r|n k IH|a IHa b IHb]; intros k1 k2 Q ms HK H; cbn [cbind] in *.
  - apply HK. exact H.
  - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. eapply IH; [exact HK| apply Hk].
  - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hl|Hr]; [left; eapply IHa; eauto| right; eapply IHb; eauto].
Qed.

Lemma implC_bind_assoc : forall {A B C} (c : ctree node A) (g : A -> ctree node B) (f : B -> ctree node C) Q ms,
  implC (cbind c (fun x => cbind (g x) f)) Q ms -> implC (cbind (cbind c g) f) Q ms.
Proof.
  intros A B C c. induction c as [r|n k IH|a IHa b IHb]; intros g f Q ms H; cbn [cbind] in *.
  - exact H.
  - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
  - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hl|Hr]; [left; apply IHa; exact Hl| right; apply IHb; exact Hr].
Qed.

Lemma cinj_bind : forall {A B} (t : itree node A) (k : A -> itree node B),
  cinj (ITree.bind node t k) = cbind (cinj t) (fun r => cinj (k r)).
Proof.
  intros A B t k. induction t as [r|n k0 IH]; cbn; [reflexivity|].
  f_equal. apply functional_extensionality. intros rsp. apply IH.
Qed.
End ImplCX.

Section ImplMCX.
Context {St : Type}.
Variable segs : list Segment.

Lemma implMC_from_evt : forall {A} (c : MC St A) s Q ms,
  evt segs (fun ms' => implMC segs c s Q ms') ms -> implMC segs c s Q ms.
Proof. intros A c s Q ms H. eapply implMC_evt; [exact H|]. intros ms' H'. exact H'. Qed.

Lemma implMC_lift_bind : forall {A B} (m : M St A) (f : A -> MC St B) s Q1 Q ms,
  implM segs m s Q1 ms ->
  (forall a s' ms', Q1 a s' ms' -> implMC segs (f a) s' Q ms') ->
  implMC segs (cmbind (clift m) f) s Q ms.
Proof. intros A B m f s Q1 Q ms Hm Hf. eapply implMC_bind; [apply implMC_lift; exact Hm| exact Hf]. Qed.

Lemma implMC_bind_assoc : forall {A B C} (m : MC St A) (g : A -> MC St B) (f : B -> MC St C) s Q ms,
  implMC segs (cmbind m (fun a => cmbind (g a) f)) s Q ms ->
  implMC segs (cmbind (cmbind m g) f) s Q ms.
Proof.
  intros A B C m g f s Q ms H. unfold implMC, cmbind, cebind in *.
  apply implC_bind_assoc. eapply implC_bind_cong; [| exact H].
  intros [|[a s']] ms'; cbn [cbind fst snd]; intros H'; exact H'.
Qed.

Lemma clift_mbind : forall {A B} (m : M St A) (f : A -> M St B),
  clift (mbind m f) = cmbind (clift m) (fun a => clift (f a)).
Proof.
  intros A B m f. apply functional_extensionality. intros s. unfold clift, mbind, cmbind, cebind, ebind.
  rewrite cinj_bind. f_equal. apply functional_extensionality. intros [|[a s']]; reflexivity.
Qed.

Lemma clift_fold_bind : forall {A B} (m : M St A) (f : A -> M St B) (g : A -> MC St B),
  (forall a, g a = clift (f a)) -> cmbind (clift m) g = clift (mbind m f).
Proof.
  intros A B m f g H. rewrite clift_mbind. f_equal. apply functional_extensionality. exact H.
Qed.

Lemma implMC_liftretb : forall {A B} (a : A) (f : A -> MC St B) (s : St) Q ms,
  implMC segs (f a) s Q ms -> implMC segs (cmbind (clift (mret a)) f) s Q ms.
Proof. intros A B a f s Q ms H. exact H. Qed.

Lemma implMC_lift_bind_assoc : forall {A B C} (m : M St A) (g : A -> M St B) (f : B -> MC St C) s Q ms,
  implMC segs (cmbind (clift m) (fun a => cmbind (clift (g a)) f)) s Q ms ->
  implMC segs (cmbind (clift (mbind m g)) f) s Q ms.
Proof. intros A B C m g f s Q ms H. rewrite clift_mbind. apply implMC_bind_assoc. exact H. Qed.

End ImplMCX.

Ltac clift_eq := repeat first [ reflexivity | apply clift_fold_bind; intros ? ].
End CMonadX.
