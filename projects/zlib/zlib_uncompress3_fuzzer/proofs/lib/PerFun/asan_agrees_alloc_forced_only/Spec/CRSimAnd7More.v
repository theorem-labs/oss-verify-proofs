(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AdapterC.v, SHA-256
   3e0b7f5f448e27063cfd4eb5278a5e61cc64b2705a52bcf499f684a046027921 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/DriverC.v, SHA-256
   53cdf80b2a42924986a0b8de4d522c2457bd346f1e61289fd29749c7bac08de2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/HarnessC.v, SHA-256
   6c9a9e52336e365c9a3185aa93588b6ea10be1d86add029af877a22d9102afdd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ProgC.v, SHA-256
   abd965706dee6699c84a58c5b7666c579c51117c0e821d3d2f2cf44b87020b82 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CRSim.v, SHA-256
   2522d4d8b9b4b45abd192c05ab25f0fd7c6a0d2eaad68aa4848b137470b44017 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSim.v, SHA-256
   633b52462afa9615f8fafc34ef6a03edcf65248234ee51089474e1aab34d6d4f and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Inv.v, SHA-256
   5fb46a2ffb1ca6a426c64317e6b6acd89bca7c4ae90f6d2ec7176a2e01d14a8f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ProgAC.v, SHA-256
   1a785e2264a2da099110cc9206a018db95bfd706733e14727896c34ee2a760c6; 7 files joined in one, each a module with its old
   name; a proof that uses no section variable clears them; the library's path; names of files that are joined now; the
   rules over a tree whose choices are left open; lemmas name the section variables that they use; the items that hold
   data of asan_agrees_alloc_forced_only/Spec/LB_Inv.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CRSimAnd6More.v, SHA-256
   da205c985f907c9b16f4c40a129c7d6165d901ec84e921cf8e3cc4d14f9100b5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/TargetSafeC.v, SHA-256
   fd538fc0e22ef86cfb6772d1394daedeb9cb8cfe2260a9230f5414c9a79840df; 8 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CRSimAnd7More.v, SHA-256
   5312dc40cc36e414d9f683b123b209938f4c2f08f7c55b087004992e22682138; with the module paths of this target. *)
(* 8 modules, each named after the file that it was; other files name them CRSimAnd7More.<module>: AdapterC, DriverC,
   HarnessC, ProgC, CRSim, LB_Inv_data, TargetSafeC, ProgAC. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool ZArith.ZArith NArith.NArith Lists.List Bool.Bool
  micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  CTree
  MachineSteps_MStateAndPropExec MemAnd3More Decode RegsEquivAnd2More InitMem CTreeGame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  RSimAnd8More AsanProgDepsAnd2More Harness STree MallocAnd3More ClientAndClientDecide Prog LB_Inv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.

Module AdapterC.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import Prelim StdioAnd5More.Monad RSimAnd8More.CMonad AsanProgDepsAnd2More.Adapter.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section AdapterC.
Context {St ptr : Type}.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable fuzz_one : list Z -> MC St Z.
Variable emit : Z -> M St unit.

Definition bad_upd (b rc : Z) : Z := if (rc =? 0) || (rc =? -1) then b else 1.

Lemma bad_upd_01 : forall b rc, 0 <= b <= 1 -> 0 <= bad_upd b rc <= 1.
Proof using. clear. intros b rc Hb. unfold bad_upd. destruct ((rc =? 0) || (rc =? -1)); lia. Qed.

Fixpoint run_calls (n : nat) (payload : list Z) (b : Z) : MC St Z :=
  match n with
  | O => cmret b
  | S n' => cmbind (fuzz_one payload) (fun rc' => cmbind (clift (emit rc')) (fun _ => run_calls n' payload (bad_upd b rc')))
  end.

Definition payload_copy (payload : list Z) : M St (option (option ptr)) :=
  let payload_len := zlength payload in
  if payload_len =? 0 then mret (Some None)
  else r <- drv_malloc payload_len ;;
       mret (match r with None => None | Some p => Some (Some p) end).

Definition target_run (cfg : Z) (payload : list Z) : MC St Z :=
  let calls := 1 + Z.land cfg 3 in
  cmbind (clift (payload_copy payload))
         (fun a => match a with
                   | None => cmret 2
                   | Some owned =>
                       cmbind (run_calls (Z.to_nat calls) payload 0)
                              (fun b => cmbind (clift (match owned with Some p => drv_free p | None => mret tt end))
                                               (fun _ => cmret (if b =? 0 then 0 else 78)))
                   end).

End AdapterC.
End AdapterC.

Module DriverC.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import Prelim StdioAnd5More.Monad RSimAnd8More.CMonad StdioAnd5More.Stdio StdioAnd5More.Driver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section DriverC.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> M St unit.
Variable run : Z -> list Z -> MC St Z.
Variable alloc_count : M St Z.

Definition main_model (argv : list (list Z)) : MC St Z :=
  if negb (Z.of_nat (length argv) =? 2) then
    clift (io_diag io (DUsage (nth 0 argv [])) ;;; mret 2)
  else
    cmbind (clift (read_all io drv_malloc drv_free read_stage (nth 1 argv [])))
      (fun ra =>
         match ra with
         | RdExit => cmret 2
         | RdDone buf content =>
             let len := zlength content in
             if len <? HDR_MIN then clift (io_diag io DShortHdr ;;; drv_free buf ;;; mret 2)
             else
               let cfg_word := le16 content in
               let count_allocs := Z.testbit cfg_word 15 in
               let config_len := Z.land cfg_word 0x7fff in
               if len <? HDR_MIN + config_len then clift (io_diag io DCfgOverrun ;;; drv_free buf ;;; mret 2)
               else
                 let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
                 let payload := skipn (Z.to_nat (6 + config_len)) content in
                 let cfg := if 0 <? config_len then znth content 2 else 0 in
                 cmbind (clift (alloc_init bitmap)) (fun _ =>
                 cmbind (run cfg payload) (fun status =>
                 cmbind (clift (if count_allocs then
                                  n <- alloc_count ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                                else mret status)) (fun status' =>
                 cmbind (clift (drv_free buf)) (fun _ =>
                 cmret status'))))
         end).

Definition exit_model (code : Z) : MC St Empty_set := clift (StdioAnd5More.Driver.exit_model io code).

End DriverC.
End DriverC.

Module HarnessC.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import Prelim StdioAnd5More.Monad RSimAnd8More.CMonad
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section HarnessC.
Context {St ptr : Type}.
Variable malloc : Z -> M St (option ptr).
Variable free : ptr -> M St unit.
Variables pre opt : list Z.

Definition fuzz_with (ps : list ptr) : M St Z := ps' <- alloc_all malloc opt ps ;; free_all free ps' ;;; mret 0.
Definition fuzz_without (ps : list ptr) : M St Z := free_all free ps ;;; mret 0.

Definition fuzz_one (data : list Z) : MC St Z :=
  cmbind (clift (alloc_all malloc pre []))
         (fun ps => if (length ps <? length pre)%nat
                    then clift (fuzz_without ps)
                    else cchoice (clift (fuzz_with ps)) (clift (fuzz_without ps))).

End HarnessC.
End HarnessC.

Module ProgC.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem MemAnd3More.Exec ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image
  InitMem CTree.
Import Prelim StdioAnd5More.Monad RSimAnd8More.CMonad STree MallocAnd3More.Malloc StdioAnd5More.Stdio
  ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness HarnessC
  AsanProgDepsAnd2More.Adapter AdapterC StdioAnd5More.Driver DriverC
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation MCP := (MC PState).

Definition fuzz_oneC : list Z -> MCP Z := HarnessC.fuzz_one raw_malloc raw_free ClientAndClientDecide.Client.CLIENT_PRE
  ClientAndClientDecide.Client.CLIENT_OPT.
Definition runC (cfg : Z) (payload : list Z) : MCP Z :=
  AdapterC.target_run raw_malloc raw_free fuzz_oneC (io_emit io) cfg payload.

Definition prog_withC (rs : Z) (argv : list (list Z)) : MCP Empty_set :=
  cmbind (clift startup) (fun _ =>
  cmbind (DriverC.main_model io raw_malloc raw_free rs alloc_init runC alloc_count argv) (fun code =>
  DriverC.exit_model io code)).

Definition prog_withD (D : hist -> bool) (rs : Z) (argv : list (list Z)) : StdioAnd5More.Monad.M PState Empty_set :=
  RES D [] (prog_withC rs argv).

Definition progD_itree (D : hist -> bool) (segs : list Segment) (rs : Z) (argv : list (list byte)) (atop : Z) : itree node (exc unit) :=
  ebind (prog_withD D rs (argv_Z argv) (ps_init (reservedZ segs) atop))
        (fun p => match fst p : Empty_set with end).

Definition progD (D : hist -> bool) (segs : list Segment) (rs : Z) (inp : ProcInput) (en : ExecEntry) : itree node (exc unit) :=
  progD_itree D segs rs (in_argv inp) (entry_atop en).

Definition progC_tree (segs : list Segment) (rs : Z) (inp : ProcInput) (en : ExecEntry) : ctree node (exc unit) :=
  cebind (prog_withC rs (argv_Z (in_argv inp)) (ps_init (reservedZ segs) (entry_atop en)))
         (fun p => match fst p : Empty_set with end).

Lemma res_after_empty : forall {S} D (c : ctree node (exc (Empty_set * S))) h
    (f : Empty_set * S -> ctree node (exc unit)) (g : Empty_set * S -> itree node (exc unit)),
  res D h (cebind c f) = ebind (res D h c) g.
Proof.
  intros S D c. induction c as [r|n k IH|a IHa b IHb]; intros h f g.
  - destruct r as [|[[] ?]]. reflexivity.
  - cbn. f_equal. apply FunctionalExtensionality.functional_extensionality. intros rsp. apply IH.
  - cbn. destruct (D h); [apply IHa| apply IHb].
Qed.

Lemma res_progC_tree : forall D segs rs inp en, res D [] (progC_tree segs rs inp en) = progD D segs rs inp en.
Proof. intros. unfold progC_tree, progD, progD_itree, prog_withD, RES. apply res_after_empty. Qed.
End ProgC.

Module CRSim.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree
  CTreeGame.
Import Prelim StdioAnd5More.Monad RSimAnd8More.RSim RSimAnd8More.CMonad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Local Notation M := StdioAnd5More.Monad.M.

Lemma tglob_hmap : forall step Phi {R R'} (g : R -> hist -> R') (t : itree node R) h mo,
  tglob step Phi (hmap g t h) mo <-> tglob step Phi t mo.
Proof.
  intros step Phi R R' g t. induction t as [r|n k IH]; intros h mo; cbn; [tauto|].
  split; intros [Hn Hk]; (split; [exact Hn|]); intros rsp mo' evs Hst.
  - exact (proj1 (IH rsp (h ++ [HR rsp]) mo') (Hk _ _ _ Hst)).
  - exact (proj2 (IH rsp (h ++ [HR rsp]) mo') (Hk _ _ _ Hst)).
Qed.

Section GStot.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable exit_ : node -> Model -> word -> Model -> Prop.
Variable Phi : node -> Model -> Prop.
Local Notation STOT := (STOT step (fun R0 => texit (R:=R0) step exit_)).

Definition gstot {A} (m : M St A) (s : St) (mo : Model) (P : A -> St -> Model -> Prop) : Prop :=
  tglob step Phi (m s) mo -> STOT (m s) mo P.

Lemma gstot_ret {A} (a : A) s mo (P : A -> St -> Model -> Prop) : P a s mo -> gstot (mret a) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H _. eapply STOT_mono; [apply STOT_ret|]. intros a' s' mo' (-> & -> & ->). exact H. Qed.

Lemma gstot_mono {A} (m : M St A) s mo (P P' : A -> St -> Model -> Prop) :
  gstot m s mo P -> (forall a s' mo', P a s' mo' -> P' a s' mo') -> gstot m s mo P'.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). intros H HP G. eapply STOT_mono; [exact (H G)| exact HP]. Qed.

Lemma gstot_bind {A B} (m : M St A) (k : A -> M St B) s mo (P1 : A -> St -> Model -> Prop) (P : B -> St -> Model -> Prop) :
  gstot m s mo P1 -> (forall a s' mo', P1 a s' mo' -> gstot (k a) s' mo' P) -> gstot (mbind m k) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H1 H2 G. unfold mbind in G.
  eapply STOT_bind.
  - apply STOT_path. apply H1. exact (tglob_ebind_l _ _ _ _ _ G).
  - intros a s' mo' [HP1 Hp]. apply (H2 a s' mo' HP1).
    exact (tglob_ebind_r step Phi (m s) (fun p => k (fst p) (snd p)) mo [] (a, s') mo' G Hp).
Qed.

Lemma gstot_mtag {A} (m : M St A) h s mo (P : A -> St -> Model -> Prop) :
  gstot m s mo P -> gstot (mtag m h) s mo (fun ah => P (fst ah)).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H G. unfold mtag in *. apply tglob_hmap in G. destruct (H G) as (S1 & S2 & (r0 & mo0 & S3)). split; [| split].
  - intros tr r' mo' Hp. apply tpath_hmap in Hp. destruct Hp as (r & h' & -> & Hp).
    destruct (S1 _ _ _ Hp) as (-> & a & s' & -> & HP). split; [reflexivity|]. exists (a, h'), s'. split; [reflexivity| exact HP].
  - intros tr Hx. apply texit_hmap in Hx. exact (S2 _ Hx).
  - destruct (tpath_hmap_inv step tagr (m s) h mo [] r0 mo0 S3) as (h' & Hp). exists (tagr r0 h'), mo0. exact Hp.
Qed.

Definition dcgstot {A} (mc : MC St A) (s : St) (mo : Model) (P : A -> St -> Model -> Prop) : Prop :=
  forall D h, gstot (RESX D h mc) s mo (fun ah => P (fst ah)).

Lemma dcgstot_lift {A} (m : M St A) s mo P : gstot m s mo P -> dcgstot (clift m) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). intros H D h. rewrite RESX_lift. apply gstot_mtag. exact H. Qed.

Lemma dcgstot_bind {A B} (mc : MC St A) (fc : A -> MC St B) s mo (P1 : A -> St -> Model -> Prop) (P : B -> St -> Model
  -> Prop) :
  dcgstot mc s mo P1 -> (forall a s' mo', P1 a s' mo' -> dcgstot (fc a) s' mo' P) -> dcgstot (cmbind mc fc) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H1 H2 D h. rewrite RESX_bind. eapply gstot_bind; [apply H1|].
  intros ah s' mo' HP1. apply (H2 (fst ah) s' mo' HP1).
Qed.

Lemma dcgstot_choice {A} (a b : MC St A) s mo P : dcgstot a s mo P -> dcgstot b s mo P -> dcgstot (cchoice a b) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros Ha Hb D h. rewrite RESX_choice. destruct (D h); [apply Ha| apply Hb]. Qed.

End GStot.

Section CBoth.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exit1 exit2 : node -> Model -> word -> Model -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Local Notation rel := (rel S1 S2).
Local Notation rsim := (rsim step1 step2 exit1 exit2 Phi1 Phi2).

Lemma hsim_mtag {Sa Sb A B} stepa stepb exita exitb Phia Phib
      (R : Sa -> Model -> Sb -> Model -> Prop) (ma : M Sa A) (mb : M Sb B) (Q : A -> B -> Sa -> Model -> Sb -> Model -> Prop) ha hb :
  hsim stepa stepb exita exitb Phia Phib R ma mb Q ->
  hsim stepa stepb exita exitb Phia Phib R (mtag ma ha) (mtag mb hb) (fun ah bh => Q (fst ah) (fst bh)).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H sa moa sb mob HR Ga Gb. unfold mtag in *.
  apply tglob_hmap in Ga. apply tglob_hmap in Gb.
  destruct (H sa moa sb mob HR Ga Gb) as [HP HE]. split.
  - intros tr ra' moa' Hp. apply tpath_hmap in Hp. destruct Hp as (ra & h' & -> & Hp).
    destruct (HP _ _ _ Hp) as (rb & mob' & Hpb & HRes).
    destruct (tpath_hmap_inv stepb tagr (mb sb) hb mob tr rb mob' Hpb) as (h2' & Hpb').
    exists (tagr rb h2'), mob'. split; [exact Hpb'|].
    destruct ra as [|[a sa']]; destruct rb as [|[b sb']]; cbn in *; auto.
  - intros tr Hx. apply texit_hmap in Hx. apply texit_hmap. exact (HE _ Hx).
Qed.

Lemma rsim_mtag {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> rel) h1 h2 :
  rsim R m1 m2 Q -> rsim R (mtag m1 h1) (mtag m2 h2) (fun ah bh => Q (fst ah) (fst bh)).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros [H12 H21]. split.
  - apply hsim_mtag. exact H12.
  - eapply hsim_conseq; [apply (hsim_mtag _ _ _ _ _ _ _ _ _ _ h2 h1 H21)| intros; assumption|].
    intros bh ah s2 mo2 s1 mo1 HQ. exact HQ.
Qed.

Definition dcrsim {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) : Prop :=
  forall D1 h1 D2 h2, rsim R (RESX D1 h1 mc1) (RESX D2 h2 mc2) (fun ah bh => Q (fst ah) (fst bh)).

Lemma dcrsim_lift {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> rel) :
  rsim R m1 m2 Q -> dcrsim R (clift m1) (clift m2) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H D1 h1 D2 h2. rewrite !RESX_lift. apply rsim_mtag. exact H. Qed.

Lemma dcrsim_ret {A B} (R : rel) (a : A) (b : B) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a b s1 mo1 s2 mo2) -> dcrsim R (cmret a) (cmret b) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H D1 h1 D2 h2. rewrite !RESX_ret. apply rsim_ret. exact H. Qed.

Lemma dcrsim_bind {A B A' B'} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q1 : A -> B -> rel)
      (f1 : A -> MC S1 A') (f2 : B -> MC S2 B') (Q : A' -> B' -> rel) :
  dcrsim R mc1 mc2 Q1 -> (forall a b, dcrsim (Q1 a b) (f1 a) (f2 b) Q) -> dcrsim R (cmbind mc1 f1) (cmbind mc2 f2) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H1 H2 D1 h1 D2 h2. rewrite !RESX_bind. eapply rsim_bind; [apply H1|]. intros ah bh. apply H2.
Qed.

Lemma dcrsim_conseq {A B} (R R' : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q Q' : A -> B -> rel) :
  dcrsim R mc1 mc2 Q ->
  (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) ->
  (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) ->
  dcrsim R' mc1 mc2 Q'.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H HR HQ D1 h1 D2 h2. eapply rsim_conseq; [apply H| exact HR|]. intros ah bh. apply HQ. Qed.

Lemma dcrsim_false {A B} (mc1 : MC S1 A) (mc2 : MC S2 B) Q : dcrsim (fun _ _ _ _ => False) mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). intros D1 h1 D2 h2. apply rsim_false. Qed.

Lemma dcrsim_pure {A B} (R : rel) (phi : Prop) (mc1 : MC S1 A) (mc2 : MC S2 B) Q :
  (phi -> dcrsim R mc1 mc2 Q) -> dcrsim (fun s1 mo1 s2 mo2 => phi /\ R s1 mo1 s2 mo2) mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H D1 h1 D2 h2. apply rsim_pure. intros Hphi. apply (H Hphi). Qed.

Lemma dcrsim_exI {A B X} (R : X -> rel) (mc1 : MC S1 A) (mc2 : MC S2 B) Q :
  (forall x, dcrsim (R x) mc1 mc2 Q) -> dcrsim (fun s1 mo1 s2 mo2 => exists x, R x s1 mo1 s2 mo2) mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). intros H D1 h1 D2 h2. apply rsim_exI. intros x. apply H. Qed.

Lemma dcrsim_silent {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 ->
     exists P1 P2, dcgstot step1 exit1 Phi1 mc1 s1 mo1 P1 /\ dcgstot step2 exit2 Phi2 mc2 s2 mo2 P2
               /\ forall a s1' mo1' b s2' mo2', P1 a s1' mo1' -> P2 b s2' mo2' -> Q a b s1' mo1' s2' mo2') ->
  dcrsim R mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H D1 h1 D2 h2. apply rsim_silent. intros s1 mo1 s2 mo2 HR G1 G2.
  destruct (H s1 mo1 s2 mo2 HR) as (P1 & P2 & T1 & T2 & HQ).
  exists (fun ah => P1 (fst ah)), (fun bh => P2 (fst bh)).
  split; [exact (T1 D1 h1 G1)|]. split; [exact (T2 D2 h2 G2)|].
  intros ah s1' mo1' bh s2' mo2' HP1 HP2. apply HQ; assumption.
Qed.

Lemma dcrsim_RES {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) :
  dcrsim R mc1 mc2 Q -> forall D1 h1 D2 h2, rsim R (RES D1 h1 mc1) (RES D2 h2 mc2) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H D1 h1 D2 h2. rewrite !RES_RESX. eapply rsim_bind; [apply H|].
  intros ah bh. apply rsim_ret. intros s1 mo1 s2 mo2 HQ. exact HQ.
Qed.

End CBoth.

(** ** The same rules with the choices left open

    [dcrsim] above closes each side's choices with a function ([RESX D]) and speaks of the traces of the two trees that
    are left.  [gcrsim] speaks of the choice trees themselves ([Lib/CTreeGame.v]): a trace that one side has for SOME
    branch at its choices is a trace of the other side for EVERY branch at its choices.  [crsim] is both. *)

Local Notation TT := (fun _ _ => True).

Lemma call_tglob : forall step Phi {R} (t : itree node R) mo, call step Phi TT (cinj t) mo -> tglob step Phi t mo.
Proof.
  intros step Phi R t mo H. apply call_cinj in H. revert mo H. induction t as [r | n k IH]; intros mo H; [exact I |].
  destruct H as [Hn Hk]. split; [exact Hn |]. intros rsp mo' evs Hst. exact (IH rsp mo' (Hk _ _ _ Hst)).
Qed.

Section GTot.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable exit_ : node -> Model -> word -> Model -> Prop.
Variable Phi : node -> Model -> Prop.

(** No event, no exit, and a value that meets [P], for every branch. *)
Definition gcgstot {A} (mc : MC St A) (s : St) (mo : Model) (P : A -> St -> Model -> Prop) : Prop :=
  call step Phi TT (mc s) mo ->
  (forall tr K, angel step exit_ (mc s) mo tr K -> exists a s' mo', P a s' mo' /\ K (Ok (a, s')) mo' tr)
  /\ (forall tr K, (forall a s' mo', P a s' mo' -> K (Ok (a, s')) mo' tr) -> demon step exit_ (mc s) mo tr K).

Lemma gcgstot_lift {A} (m : M St A) s mo P : gstot step exit_ Phi m s mo P -> gcgstot (clift m) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H HC. apply call_tglob in HC. destruct (H HC) as (S1 & S2 & (r0 & mo0 & S3)). split.
  - intros tr K Ha. apply angel_cinj in Ha. destruct Ha as [Hx | (tr1 & r & mo' & tr2 & Hp & HK & ->)]; [destruct (S2 _
    Hx) |].
    destruct (S1 _ _ _ Hp) as (-> & a & s' & -> & HP). exists a, s', mo'. split; [exact HP | exact HK].
  - intros tr K HK. apply demon_cinj. right. destruct (S1 _ _ _ S3) as (_ & a & s' & -> & HP).
    exists [], (Ok (a, s')), mo0, tr. split; [exact S3 |]. split; [exact (HK _ _ _ HP) | reflexivity].
Qed.

Lemma gcgstot_bind {A B} (mc : MC St A) (fc : A -> MC St B) s mo (P1 : A -> St -> Model -> Prop) (P : B -> St -> Model
  -> Prop) :
  gcgstot mc s mo P1 -> (forall a s' mo', P1 a s' mo' -> gcgstot (fc a) s' mo' P) -> gcgstot (cmbind mc fc) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H1 H2 HC. unfold cmbind, cebind in HC |- *. apply call_cbind in HC.
  destruct (H1 (call_mono _ _ _ _ _ _ _ HC (fun _ _ H => H) (fun _ _ _ => I))) as [A1 D1]. split.
  - intros tr K Ha. apply angel_cbind in Ha.
    pose proof (angel_all _ _ _ _ _ _ _ _ HC Ha) as Ha'. apply A1 in Ha'.
    destruct Ha' as (a & s' & mo' & HP1 & HG & Hf). cbn in HG, Hf. exact (proj1 (H2 a s' mo' HP1 HG) tr K Hf).
  - intros tr K HK. apply demon_cbind. eapply demon_all; [exact HC |]. apply D1.
    intros a s' mo' HP1 HG. cbn in HG |- *. exact (proj2 (H2 a s' mo' HP1 HG) tr K HK).
Qed.

Lemma gcgstot_choice {A} (a b : MC St A) s mo P : gcgstot a s mo P -> gcgstot b s mo P -> gcgstot (cchoice a b) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros Ha Hb [HCa HCb]. destruct (Ha HCa) as [A1 D1]. destruct (Hb HCb) as [A2 D2]. split.
  - intros tr K [H | H]; [exact (A1 tr K H) | exact (A2 tr K H)].
  - intros tr K HK. split; [exact (D1 tr K HK) | exact (D2 tr K HK)].
Qed.

Definition cgstot {A} (mc : MC St A) (s : St) (mo : Model) (P : A -> St -> Model -> Prop) : Prop :=
  dcgstot step exit_ Phi mc s mo P /\ gcgstot mc s mo P.

Lemma cgstot_lift {A} (m : M St A) s mo P : gstot step exit_ Phi m s mo P -> cgstot (clift m) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H. split; [apply dcgstot_lift | apply gcgstot_lift]; exact H. Qed.
Lemma cgstot_bind {A B} (mc : MC St A) (fc : A -> MC St B) s mo (P1 : A -> St -> Model -> Prop) (P : B -> St -> Model -> Prop) :
  cgstot mc s mo P1 -> (forall a s' mo', P1 a s' mo' -> cgstot (fc a) s' mo' P) -> cgstot (cmbind mc fc) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros [H1 G1] H2. split.
  - eapply dcgstot_bind; [exact H1 |]. intros a s' mo' HP. exact (proj1 (H2 _ _ _ HP)).
  - eapply gcgstot_bind; [exact G1 |]. intros a s' mo' HP. exact (proj2 (H2 _ _ _ HP)).
Qed.
Lemma cgstot_choice {A} (a b : MC St A) s mo P : cgstot a s mo P -> cgstot b s mo P -> cgstot (cchoice a b) s mo P.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros [Ha Ga] [Hb Gb]. split; [apply dcgstot_choice | apply gcgstot_choice]; assumption. Qed.
End GTot.

Section GHalf.
Context {Sa Sb : Type}.
Variables (stepa stepb : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exita exitb : node -> Model -> word -> Model -> Prop).
Variables (Phia Phib : node -> Model -> Prop).
Local Notation rl := (Sa -> Model -> Sb -> Model -> Prop).

Definition ghsim {A B} (R : rl) (ma : MC Sa A) (mb : MC Sb B) (Q : A -> B -> rl) : Prop :=
  forall sa moa sb mob, R sa moa sb mob -> call stepa Phia TT (ma sa) moa -> call stepb Phib TT (mb sb) mob ->
  forall tr (Ka : exc (A * Sa) -> Model -> list event -> Prop) (Kb : exc (B * Sb) -> Model -> list event -> Prop),
    (forall moa' mob' tr', Ka Unr moa' tr' -> Kb Unr mob' tr') ->
    (forall a sa' moa' b sb' mob' tr', Q a b sa' moa' sb' mob' -> Ka (Ok (a, sa')) moa' tr' -> Kb (Ok (b, sb')) mob'
      tr') ->
    angel stepa exita (ma sa) moa tr Ka -> demon stepb exitb (mb sb) mob tr Kb.

Lemma ghsim_lift {A B} (R : rl) (ma : M Sa A) (mb : M Sb B) (Q : A -> B -> rl) :
  hsim stepa stepb exita exitb Phia Phib R ma mb Q -> ghsim R (clift ma) (clift mb) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H sa moa sb mob HR Ga Gb tr Ka Kb HU HK Ha. apply call_tglob in Ga. apply call_tglob in Gb.
  destruct (H sa moa sb mob HR Ga Gb) as [HP HE]. apply angel_cinj in Ha. apply demon_cinj.
  destruct Ha as [Hx | (tr1 & ra & moa' & tr2 & Hp & HKa & ->)]; [left; exact (HE _ Hx) |]. right.
  destruct (HP _ _ _ Hp) as (rb & mob' & Hpb & HRes). exists tr1, rb, mob', tr2. split; [exact Hpb |]. split; [|
    reflexivity].
  destruct ra as [| [a sa']]; destruct rb as [| [b sb']]; cbn in HRes; try destruct HRes.
  - exact (HU _ _ _ HKa).
  - exact (HK _ _ _ _ _ _ _ HRes HKa).
Qed.

Lemma ghsim_ret {A B} (R : rl) (a : A) (b : B) (Q : A -> B -> rl) :
  (forall sa moa sb mob, R sa moa sb mob -> Q a b sa moa sb mob) -> ghsim R (cmret a) (cmret b) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H sa moa sb mob HR _ _ tr Ka Kb _ HK Ha. exact (HK _ _ _ _ _ _ _ (H _ _ _ _ HR) Ha). Qed.

Lemma ghsim_bind {A B A' B'} (R : rl) (ma : MC Sa A) (mb : MC Sb B) (Q1 : A -> B -> rl)
      (fa : A -> MC Sa A') (fb : B -> MC Sb B') (Q : A' -> B' -> rl) :
  ghsim R ma mb Q1 -> (forall a b, ghsim (Q1 a b) (fa a) (fb b) Q) -> ghsim R (cmbind ma fa) (cmbind mb fb) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H1 H2 sa moa sb mob HR Ga Gb tr Ka Kb HU HK Ha. unfold cmbind, cebind in Ga, Gb, Ha |- *.
  apply call_cbind in Ga. apply call_cbind in Gb. apply angel_cbind in Ha. apply demon_cbind.
  pose proof (angel_all _ _ _ _ _ _ _ _ Ga Ha) as Ha'. eapply demon_all; [exact Gb |]. revert Ha'.
  apply (H1 sa moa sb mob HR (call_mono _ _ _ _ _ _ _ Ga (fun _ _ H => H) (fun _ _ _ => I))
                             (call_mono _ _ _ _ _ _ _ Gb (fun _ _ H => H) (fun _ _ _ => I))).
  - intros moa' mob' tr' [_ Hk] _. exact (HU _ _ _ Hk).
  - intros a sa' moa' b sb' mob' tr' HQ [HGa Hk] HGb. exact (H2 a b sa' moa' sb' mob' HQ HGa HGb tr' Ka Kb HU HK Hk).
Qed.

Lemma ghsim_conseq {A B} (R R' : rl) (ma : MC Sa A) (mb : MC Sb B) (Q Q' : A -> B -> rl) :
  ghsim R ma mb Q ->
  (forall sa moa sb mob, R' sa moa sb mob -> R sa moa sb mob) ->
  (forall a b sa moa sb mob, Q a b sa moa sb mob -> Q' a b sa moa sb mob) -> ghsim R' ma mb Q'.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H HR HQ sa moa sb mob HR' Ga Gb tr Ka Kb HU HK Ha.
  exact (H sa moa sb mob (HR _ _ _ _ HR') Ga Gb tr Ka Kb HU (fun a sa' moa' b sb' mob' tr' q => HK a sa' moa' b sb' mob'
    tr' (HQ _ _ _ _ _ _ q)) Ha).
Qed.

Lemma ghsim_silent {A B} (R : rl) (ma : MC Sa A) (mb : MC Sb B) (Q : A -> B -> rl) :
  (forall sa moa sb mob, R sa moa sb mob ->
     exists Pa Pb, gcgstot stepa exita Phia ma sa moa Pa /\ gcgstot stepb exitb Phib mb sb mob Pb
               /\ forall a sa' moa' b sb' mob', Pa a sa' moa' -> Pb b sb' mob' -> Q a b sa' moa' sb' mob') ->
  ghsim R ma mb Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H sa moa sb mob HR Ga Gb tr Ka Kb HU HK Ha. destruct (H _ _ _ _ HR) as (Pa & Pb & Ta & Tb & HQ).
  destruct (proj1 (Ta Ga) tr Ka Ha) as (a & sa' & moa' & HPa & HKa).
  apply (proj2 (Tb Gb)). intros b sb' mob' HPb. exact (HK _ _ _ _ _ _ _ (HQ _ _ _ _ _ _ HPa HPb) HKa).
Qed.
End GHalf.

Section GBoth.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exit1 exit2 : node -> Model -> word -> Model -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Local Notation rel := (rel S1 S2).
Local Notation rsim := (rsim step1 step2 exit1 exit2 Phi1 Phi2).
Local Notation dcrsim := (dcrsim step1 step2 exit1 exit2 Phi1 Phi2).

Definition gcrsim {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) : Prop :=
  ghsim step1 step2 exit1 exit2 Phi1 Phi2 R mc1 mc2 Q
  /\ ghsim step2 step1 exit2 exit1 Phi2 Phi1 (fl R) mc2 mc1 (flQ Q).

Definition crsim {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) : Prop :=
  dcrsim R mc1 mc2 Q /\ gcrsim R mc1 mc2 Q.

Lemma crsim_lift {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> rel) :
  rsim R m1 m2 Q -> crsim R (clift m1) (clift m2) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H. split; [apply dcrsim_lift; exact H |]. destruct H as [H12 H21]. split; apply ghsim_lift; assumption. Qed.

Lemma crsim_ret {A B} (R : rel) (a : A) (b : B) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a b s1 mo1 s2 mo2) -> crsim R (cmret a) (cmret b) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H. split; [apply dcrsim_ret; exact H |].
  split; apply ghsim_ret; [exact H | intros s2 mo2 s1 mo1; unfold flQ, fl; apply H].
Qed.

Lemma crsim_bind {A B A' B'} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q1 : A -> B -> rel)
      (f1 : A -> MC S1 A') (f2 : B -> MC S2 B') (Q : A' -> B' -> rel) :
  crsim R mc1 mc2 Q1 -> (forall a b, crsim (Q1 a b) (f1 a) (f2 b) Q) -> crsim R (cmbind mc1 f1) (cmbind mc2 f2) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros [H1 [G12 G21]] H2. split; [eapply dcrsim_bind; [exact H1 | intros a b; exact (proj1 (H2 a b))] |]. split.
  - eapply ghsim_bind; [exact G12 | intros a b; exact (proj1 (proj2 (H2 a b)))].
  - eapply ghsim_bind; [exact G21 | intros b a; exact (proj2 (proj2 (H2 a b)))].
Qed.

Lemma crsim_conseq {A B} (R R' : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q Q' : A -> B -> rel) :
  crsim R mc1 mc2 Q ->
  (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) ->
  (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) ->
  crsim R' mc1 mc2 Q'.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros [H [G12 G21]] HR HQ. split; [eapply dcrsim_conseq; eassumption |]. split.
  - eapply ghsim_conseq; [exact G12 | exact HR | exact HQ].
  - eapply ghsim_conseq; [exact G21 | intros; apply HR; assumption | intros b a s2 mo2 s1 mo1; unfold flQ, fl; apply
    HQ].
Qed.

Lemma crsim_pre {A B} (R R' : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) :
  crsim R mc1 mc2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) -> crsim R' mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). intros H HR. eapply crsim_conseq; [exact H| exact HR| auto]. Qed.

Lemma crsim_false {A B} (mc1 : MC S1 A) (mc2 : MC S2 B) Q : crsim (fun _ _ _ _ => False) mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). split; [apply dcrsim_false |]. split; intros sa moa sb mob []. Qed.

Lemma crsim_pure {A B} (R : rel) (phi : Prop) (mc1 : MC S1 A) (mc2 : MC S2 B) Q :
  (phi -> crsim R mc1 mc2 Q) -> crsim (fun s1 mo1 s2 mo2 => phi /\ R s1 mo1 s2 mo2) mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H. split; [apply dcrsim_pure; intros Hphi; exact (proj1 (H Hphi)) |]. split.
  - intros s1 mo1 s2 mo2 [Hphi HR]. exact (proj1 (proj2 (H Hphi)) s1 mo1 s2 mo2 HR).
  - intros s2 mo2 s1 mo1 [Hphi HR]. exact (proj2 (proj2 (H Hphi)) s2 mo2 s1 mo1 HR).
Qed.

Lemma crsim_exI {A B X} (R : X -> rel) (mc1 : MC S1 A) (mc2 : MC S2 B) Q :
  (forall x, crsim (R x) mc1 mc2 Q) -> crsim (fun s1 mo1 s2 mo2 => exists x, R x s1 mo1 s2 mo2) mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H. split; [apply dcrsim_exI; intros x; exact (proj1 (H x)) |]. split.
  - intros s1 mo1 s2 mo2 [x HR]. exact (proj1 (proj2 (H x)) s1 mo1 s2 mo2 HR).
  - intros s2 mo2 s1 mo1 [x HR]. exact (proj2 (proj2 (H x)) s2 mo2 s1 mo1 HR).
Qed.

Lemma crsim_silent {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 ->
     exists P1 P2, cgstot step1 exit1 Phi1 mc1 s1 mo1 P1 /\ cgstot step2 exit2 Phi2 mc2 s2 mo2 P2
               /\ forall a s1' mo1' b s2' mo2', P1 a s1' mo1' -> P2 b s2' mo2' -> Q a b s1' mo1' s2' mo2') ->
  crsim R mc1 mc2 Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros H. split; [| split].
  - apply dcrsim_silent. intros s1 mo1 s2 mo2 HR. destruct (H _ _ _ _ HR) as (P1 & P2 & [T1 _] & [T2 _] & HQ).
    exists P1, P2. auto.
  - apply ghsim_silent. intros s1 mo1 s2 mo2 HR. destruct (H _ _ _ _ HR) as (P1 & P2 & [_ T1] & [_ T2] & HQ).
    exists P1, P2. auto.
  - apply ghsim_silent. intros s2 mo2 s1 mo1 HR. destruct (H _ _ _ _ HR) as (P1 & P2 & [_ T1] & [_ T2] & HQ).
    exists P2, P1. split; [exact T2 |]. split; [exact T1 |]. intros b s2' mo2' a s1' mo1' HP2 HP1. exact (HQ _ _ _ _ _ _
      HP1 HP2).
Qed.

Lemma crsim_RES {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) :
  crsim R mc1 mc2 Q -> forall D1 h1 D2 h2, rsim R (RES D1 h1 mc1) (RES D2 h2 mc2) Q.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []). intros [H _]. apply dcrsim_RES. exact H. Qed.

(** The two programs from related states: a trace of one for some branches is a trace of the other for all. *)
Theorem crsim_game {A B} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 B) (Q : A -> B -> rel) s1 mo1 s2 mo2 :
  crsim R mc1 mc2 Q -> R s1 mo1 s2 mo2 ->
  call step1 Phi1 TT (mc1 s1) mo1 -> call step2 Phi2 TT (mc2 s2) mo2 ->
  forall tr, (angel step1 exit1 (mc1 s1) mo1 tr Kend -> demon step2 exit2 (mc2 s2) mo2 tr Kend)
          /\ (angel step2 exit2 (mc2 s2) mo2 tr Kend -> demon step1 exit1 (mc1 s1) mo1 tr Kend).
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros [_ [G12 G21]] HR C1 C2 tr. split.
  - apply (G12 s1 mo1 s2 mo2 HR C1 C2); intros; assumption.
  - apply (G21 s2 mo2 s1 mo1 HR C2 C1); intros; assumption.
Qed.
End GBoth.
End CRSim.

Module LB_Inv_data.
(* 1 module: data of the program that stood in LB_Inv (LB_Inv). *)

Module LB_Inv.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc MI_Inv_general.MI_Inv MallocAnd3More.LB_Tables.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Section INVQ.
Variable X : extras.
Variable st : mstate.
Variable BL : list blk.
Let R := MR st.
Let cx := s_ctx st.
Record SINV : Prop := mkSINV {
  qb_cls : forall k, In k BL -> exists m i, s_slots st !! bslot k = Some (m, i)
      /\ (m_sizeclass (R m) < 48 -> bsize k < MMAP_THRESHOLD
            /\ (size_to_class (bsize k) = m_sizeclass (R m) \/ size_to_class (bsize k) = m_sizeclass (R m) - 1))
      /\ (m_sizeclass (R m) = 63 -> MMAP_THRESHOLD <= bsize k /\ m_maplen (R m) * 4096 = round_up_pg (bsize k + IB + UNIT));
  qb_mis : forall c, LB_Inv.MIS st BL c <= 13;
  qg_map : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (R m) < 48 -> m_maplen (R m) <> 0 ->
      m_maplen (R m) * 4096 <= cnt_of (R m) * S_ (m_sizeclass (R m)) + 4111;
  qg_std : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> LB_Inv.stdg st m = true ->
      (m_maplen (R m) = 0 <-> std_nested (m_sizeclass (R m)) = true)
      /\ (m_maplen (R m) = 0 -> exists p i, s_slots st !! b = Some (p, i) /\ m_sizeclass (R p) = bighost (m_sizeclass (R m)))
      /\ (m_maplen (R m) <> 0 -> m_maplen (R m) * 4096 = std_len (m_sizeclass (R m)));
  qg_small : forall c, 0 <= c < 48 -> LB_Inv.nsc st c < 160;
  qg_63 : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (R m) = 63 ->
      In (slot_start' (R m) 0) (map bslot BL);
  qg_host : forall b m ai p i, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_maplen (R m) = 0 ->
      s_slots st !! b = Some (p, i) -> m_sizeclass (R p) <= 23;
  qm_leak : forall m mr, s_metas st !! m = Some mr -> m_mem mr = None -> m_next mr <> None \/ In m (x_idle X);
  qm_pages : 101 * LB_Inv.apages st <= LB_Inv.ncarved st + c_avail_meta_count cx;
  qm_brk : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 2) <=
    LB_Inv.ncarved st;
  qm_len : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKMeta ->
      exists j, 1 <= j <= c_meta_alloc_shift cx /\ r_len r = 2 ^ j * PGSZ;
  qm_dist : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 ->
      r_kind r1 = RKMeta -> r_kind r2 = RKMeta -> rid1 <> rid2 -> r_len r1 <> r_len r2;
  qm_shift : 1 <= c_meta_alloc_shift cx -> 101 * (2 ^ c_meta_alloc_shift cx - 1) <= 2 * LB_Inv.ncarved st + 101
}.
End INVQ.
End LB_Inv.
End LB_Inv_data.

Module TargetSafeC.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe RSimAnd8More.MSafeP RSimAnd8More.CMonad RSimAnd8More.CLogic
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness HarnessC
  AsanProgDepsAnd2More.Adapter AdapterC StdioAnd5More.Driver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section TargetSafeC.
Context {St ptr : Type}.
Variable raw_malloc : Z -> M St (option ptr).
Variable raw_free : ptr -> M St unit.
Variable emit : Z -> M St unit.
Variable own : list ptr -> assn St.
Variables pre opt : list Z.

Hypothesis Hm : forall X n, 0 <= n ->
  mspec (own X) (raw_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hf : forall X p, mspec (own (p :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hemit : forall X v, mspec (own X) (emit v) (fun _ => own X).

Lemma alloc_all_spec : forall ns acc X, Forall (fun n => 0 <= n) ns ->
  mspec (own (acc ++ X)) (alloc_all raw_malloc ns acc) (fun ps => own (ps ++ X)).
Proof.
  induction ns as [|n ns IH]; intros acc X Hns; cbn [alloc_all].
  - apply mspec_ret. intros s mo H; exact H.
  - inversion Hns as [|n' ns' Hn Hns' E]; subst.
    eapply mspec_bind; [apply Hm; exact Hn|].
    intros [p|]; cbn beta iota.
    + apply mspec_pure. intros _. apply (IH (p :: acc) X Hns').
    + apply mspec_ret. intros s mo H; exact H.
Qed.

Lemma free_all_spec : forall ps X, mspec (own (ps ++ X)) (free_all raw_free ps) (fun _ => own X).
Proof.
  induction ps as [|p ps IH]; intros X; cbn [free_all app].
  - apply mspec_ret. intros s mo H; exact H.
  - eapply mspec_seq; [apply Hf|]. intros _. apply IH.
Qed.

Lemma fuzz_without_spec : forall ps X, mspec (own (ps ++ X)) (fuzz_without raw_free ps) (fun _ => own X).
Proof.
  intros ps X. unfold fuzz_without. eapply mspec_seq; [apply free_all_spec|]. intros _. apply mspec_ret. intros s mo H; exact H.
Qed.

Lemma fuzz_with_spec : forall ps X, Forall (fun n => 0 <= n) opt ->
  mspec (own (ps ++ X)) (fuzz_with raw_malloc raw_free opt ps) (fun _ => own X).
Proof.
  intros ps X Hopt. unfold fuzz_with. eapply mspec_bind; [apply (alloc_all_spec opt ps X Hopt)|]. intros ps'.
  eapply mspec_seq; [apply free_all_spec|]. intros _. apply mspec_ret. intros s mo H; exact H.
Qed.

Hypothesis Hpre : Forall (fun n => 0 <= n) pre.
Hypothesis Hopt : Forall (fun n => 0 <= n) opt.
Local Notation fuzz_one := (HarnessC.fuzz_one raw_malloc raw_free pre opt).

Lemma fuzz_one_spec : forall X data, cspecP (own X) (fuzz_one data) (fun _ => own X).
Proof.
  intros X data. unfold HarnessC.fuzz_one.
  eapply cspecP_bind; [apply cspecP_lift, mspec_mspecP; apply (alloc_all_spec pre [] X Hpre)|]. intros ps.
  apply cspecP_if; intros _.
  - apply cspecP_lift, mspec_mspecP. apply fuzz_without_spec.
  - apply cspecP_choice; apply cspecP_lift, mspec_mspecP; [apply fuzz_with_spec; exact Hopt| apply fuzz_without_spec].
Qed.

Lemma run_calls_spec : forall X n payload rc,
  cspecP (own X) (AdapterC.run_calls fuzz_one emit n payload rc) (fun _ => own X).
Proof.
  intros X n. induction n as [|n IH]; intros payload rc; cbn [AdapterC.run_calls].
  - apply cspecP_ret. intros s mo H; exact H.
  - eapply cspecP_seq; [apply fuzz_one_spec|]. intros rc'.
    eapply cspecP_seq; [apply cspecP_lift, mspec_mspecP; apply Hemit|]. intros _. apply IH.
Qed.

Lemma payload_copy_spec : forall X payload,
  mspec (own X) (AdapterC.payload_copy raw_malloc payload)
        (fun a s mo => match a with
                       | None => own X s mo
                       | Some None => own X s mo
                       | Some (Some p) => own (p :: X) s mo
                       end).
Proof.
  intros X payload. unfold AdapterC.payload_copy.
  apply mspec_if; intros _; [apply mspec_ret; intros s mo H; exact H|].
  eapply mspec_bind; [apply Hm; unfold zlength; lia|].
  intros [p|]; apply mspec_ret; cbn; [intros s mo [H _]; exact H| intros s mo H; exact H].
Qed.

Theorem target_run_spec : forall X cfg payload,
  cspecP (own X) (AdapterC.target_run raw_malloc raw_free fuzz_one emit cfg payload) (fun _ => own X).
Proof.
  intros X cfg payload. unfold AdapterC.target_run.
  eapply cspecP_bind; [apply cspecP_lift, mspec_mspecP; apply payload_copy_spec|].
  intros [[p|]|]; cbn beta iota.
  - eapply cspecP_seq; [apply run_calls_spec|]. intros rc.
    eapply cspecP_seq; [apply cspecP_lift, mspec_mspecP; apply Hf|]. intros _. apply cspecP_ret. intros s mo H; exact H.
  - eapply cspecP_seq; [apply run_calls_spec|]. intros rc.
    eapply cspecP_seq; [apply cspecP_lift, mspec_mspecP; apply mspec_ret; intros s mo H; exact H|]. intros _.
    apply cspecP_ret. intros s mo H; exact H.
  - apply cspecP_ret. intros s mo H; exact H.
Qed.

End TargetSafeC.
End TargetSafeC.

Module ProgAC.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import Prelim StdioAnd5More.Monad RSimAnd8More.CMonad StdioAnd5More.Stdio ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness HarnessC
  AsanProgDepsAnd2More.Adapter AdapterC StdioAnd5More.Driver DriverC AsanProgDepsAnd2More.ProgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section ProgAC.
Variable A : AAlloc.
Local Notation MCA := (MC (ASt A)).

Definition fuzz_oneAC : list Z -> MCA Z := HarnessC.fuzz_one (amalloc A) (afree A)
  ClientAndClientDecide.Client.CLIENT_PRE ClientAndClientDecide.Client.CLIENT_OPT.
Definition runAC (cfg : Z) (payload : list Z) : MCA Z :=
  AdapterC.target_run (amalloc A) (afree A) fuzz_oneAC (io_emit (ioA A)) cfg payload.

Definition progA_mainC (rs : Z) (argv : list (list Z)) : MCA Empty_set :=
  cmbind (DriverC.main_model (ioA A) (amalloc A) (afree A) rs (alloc_initA A) runAC (alloc_countA A) argv) (fun code =>
  DriverC.exit_model (ioA A) code).

Definition progA_mainD (D : hist -> bool) (rs : Z) (argv : list (list Z)) : StdioAnd5More.Monad.M (ASt A) Empty_set :=
  RES D [] (progA_mainC rs argv).
Definition progA_treeD (D : hist -> bool) (s0 : ASt A) (rs : Z) (argv : list (list Z)) : itree node (exc unit) :=
  ebind (progA_mainD D rs argv s0) (fun p => match fst p : Empty_set with end).

End ProgAC.
End ProgAC.
