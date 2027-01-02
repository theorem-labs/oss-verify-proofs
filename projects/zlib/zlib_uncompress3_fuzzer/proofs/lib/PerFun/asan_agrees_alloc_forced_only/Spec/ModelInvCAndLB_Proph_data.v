(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Proph.v, SHA-256
   37f3f452081adc5796fe895ef2f92ba8de85f9f362bb2f528c7678265b784228 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInvC.v, SHA-256
   7b79d6c4eb6e20d0e150d4947cd8740db9a458ca37c5fce8ef17f9c520f8b0e5; 2 files joined in one, each a module with its old
   name; the items that hold data of asan_agrees_alloc_forced_only/Spec/LB_Proph.v; the library's path; comments added
   or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInvCAndLB_Proph_data.v,
   SHA-256 f0f8b8bc371fe816706bdb64f269a6cd0c715f387816d17a6c127849036f8996; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them ModelInvCAndLB_Proph_data.<module>:
   LB_Proph_data, ModelInvC. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation ZArith.ZArith
  NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require LB_Inv
  LB_WSlotAnd7More Prelim StdioAnd5More RSimAnd8More STree MallocAnd3More KStepAnd2More ClientAndClientDecide Harness
  CRSimAnd7More AsanProgDepsAnd2More Prog KInv KEv LB_WNtfAnd7More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  RegsEquivAnd2More CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.

Module LB_Proph_data.
(* 1 module: data of the program that stood in LB_WSlotAnd7More.LB_Proph (LB_Proph). *)

Module LB_Proph.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation LB_Inv LB_WSlotAnd7More.LB_Raw LB_WSlotAnd7More.LB_PCaps.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma PHI_Pamb_eq : PHI LB_WSlotAnd7More.LB_Proph.Pamb = 231057408.
Proof. vm_compute. reflexivity. Qed.
Lemma PHI_Penv : PHI LB_WSlotAnd7More.LB_Proph.Penv + RBIG <= LBUDGET.
Proof. unfold LB_WSlotAnd7More.LB_Proph.Penv. rewrite PHI_Pamb_eq. unfold RBIG, W, LBUDGET. cbn. lia. Qed.
Lemma PHI_Pamb : PHI LB_WSlotAnd7More.LB_Proph.Pamb <= LBUDGET.
Proof. pose proof PHI_Penv. unfold LB_WSlotAnd7More.LB_Proph.Penv, RBIG, W in *. lia. Qed.
End LB_Proph.
End LB_Proph_data.

Module ModelInvC.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image
  CTree.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe RSimAnd8More.MSafeP RSimAnd8More.CMonad RSimAnd8More.CLogic
  STree MallocAnd3More.Malloc StdioAnd5More.Stdio KStepAnd2More.PState ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
    CRSimAnd7More.HarnessC
  AsanProgDepsAnd2More.Adapter CRSimAnd7More.AdapterC StdioAnd5More.Driver CRSimAnd7More.DriverC
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog CRSimAnd7More.ProgC
    KInv
  RSimAnd8More.KLink KEv CRSimAnd7More.TargetSafeC LB_WNtfAnd7More.ModelInv.
Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section DriverSpecC.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> StdioAnd5More.Monad.M St (option ptr).
Variable drv_free : ptr -> StdioAnd5More.Monad.M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> StdioAnd5More.Monad.M St unit.
Variable run : Z -> list Z -> MC St Z.
Variable alloc_count : StdioAnd5More.Monad.M St Z.
Variable own : list ptr -> assn St.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspec (own X) (drv_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p, mspec (own (p :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, diag_ok d -> mspec (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspec (own X) (io_exit io) (fun _ => own X).
Hypothesis Hinit : forall X bm, mspec (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspec (own X) alloc_count (fun _ => own X).
Hypothesis Hrun : forall X cfg payload, zlength payload <= MAX_INPUT -> cspecP (own X) (run cfg payload) (fun _ => own X).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> own X s mo'.

Local Ltac liftP := apply cspecP_lift, mspec_mspecP.

Lemma main_model_specC : forall X argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  cspecP (own X) (CRSimAnd7More.DriverC.main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv)
         (fun _ s mo => exists X', own X' s mo).
Proof.
  intros X argv Hargv. unfold CRSimAnd7More.DriverC.main_model.
  assert (Hnth : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength, ARG_MAX_LEN; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply cspecP_if; intros _.
  { liftP. eapply mspec_seq; [apply Hdiag; cbn; apply Hnth|]. intros _. apply mspec_ret. intros s mo Ho. exists X; exact Ho. }
  eapply cspecP_bind; [liftP; eapply (read_all_spec io drv_malloc drv_free read_stage own); eauto|].
  intros [|buf content]; cbn beta iota; [apply cspecP_ret; intros s mo H; exact H|].
  apply cspecP_pure. intros Hlen.
  apply cspecP_if; intros _.
  { liftP. eapply mspec_seq; [apply Hdiag; exact I|]. intros _. eapply mspec_seq; [apply Hdf|]. intros _. apply mspec_ret. intros s mo Ho; exists X; exact Ho. }
  apply cspecP_if; intros _.
  { liftP. eapply mspec_seq; [apply Hdiag; exact I|]. intros _. eapply mspec_seq; [apply Hdf|]. intros _. apply mspec_ret. intros s mo Ho; exists X; exact Ho. }
  eapply cspecP_seq; [liftP; apply Hinit|]. intros _.
  eapply cspecP_seq; [apply Hrun; pose proof (zlength_skipn_le (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content); lia|]. intros status.
  eapply cspecP_seq with (R := own (buf :: X)).
  { liftP. destruct (Z.testbit _ 15); [|apply mspec_ret; intros s mo H; exact H].
    eapply mspec_seq; [apply Hcount|]. intros n. apply mspec_ret. intros s mo H; exact H. }
  intros status'. eapply cspecP_seq; [liftP; apply Hdf|]. intros _. apply cspecP_ret. intros s mo Ho. exists X. exact Ho.
Qed.

Lemma exit_model_specC : forall code,
  cspecP (fun s mo => exists X, own X s mo) (CRSimAnd7More.DriverC.exit_model io code) (fun _ _ _ => False).
Proof.
  intros code. unfold CRSimAnd7More.DriverC.exit_model. apply cspecP_lift.
  eapply (exit_model_spec io own); eauto.
Qed.
End DriverSpecC.


Lemma client_pre_nonneg : Forall (fun n => 0 <= n) ClientAndClientDecide.Client.CLIENT_PRE.
Proof. unfold ClientAndClientDecide.Client.CLIENT_PRE, ClientAndClientDecide.Client.STATE_SIZE. repeat constructor; lia.
  Qed.
Lemma client_opt_nonneg : Forall (fun n => 0 <= n) ClientAndClientDecide.Client.CLIENT_OPT.
Proof. unfold ClientAndClientDecide.Client.CLIENT_OPT, ClientAndClientDecide.Client.WINDOW_SIZE. repeat constructor;
  lia. Qed.

Lemma runC_GI : forall X cfg payload, cspecP (GI X) (runC cfg payload) (fun _ => GI X).
Proof.
  intros X cfg payload. unfold runC, fuzz_oneC.
  apply (target_run_spec raw_malloc raw_free (io_emit io) GI ClientAndClientDecide.Client.CLIENT_PRE
    ClientAndClientDecide.Client.CLIENT_OPT).
  - apply raw_malloc_GI. - apply raw_free_GI.
  - intros X' v. apply s_emit_GI.
  - exact client_pre_nonneg. - exact client_opt_nonneg.
Qed.

Theorem prog_withC_GIP : forall rs argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  cspecP (GI []) (prog_withC rs argv) (fun _ _ _ => False).
Proof.
  intros rs argv Hargv. unfold prog_withC.
  eapply cspecP_seq; [apply cspecP_lift, mspec_mspecP; apply startup_GI|]. intros _.
  eapply cspecP_bind.
  - eapply (main_model_specC io raw_malloc raw_free rs alloc_init runC alloc_count GI);
      first [ exact Hargv | apply raw_malloc_GI | apply raw_free_GI | apply GI_perm
            | (intros; apply s_diag_GI; assumption) | apply stdout_exit_flush_GI
            | apply alloc_init_GI | apply alloc_count_GI | (intros; apply runC_GI) | apply GI_minv | apply GI_fds ].
  - intros code. eapply (exit_model_specC io GI); first [apply stdout_exit_flush_GI | apply GI_minv | apply GI_fds].
Qed.

Corollary prog_withD_GIP : forall D rs argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  mspecP (GI []) (prog_withD D rs argv) (fun _ _ _ => False).
Proof. intros D rs argv Hargv. unfold prog_withD. apply cspecP_RES. apply prog_withC_GIP. exact Hargv. Qed.
End ModelInvC.
