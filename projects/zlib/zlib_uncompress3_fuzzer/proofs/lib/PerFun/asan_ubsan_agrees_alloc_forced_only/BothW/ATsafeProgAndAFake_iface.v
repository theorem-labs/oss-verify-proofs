(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeProg.v, SHA-256
   16b56c341a473425848f961401fb207c5424a78faeeeddc72a5d964ef30ec6fe; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeProg.v, SHA-256
   7ea710bcdd6ba8e361bba09171b46daf67af2b25331c3b74aab5774c06ee1587 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeCoreAndAFake_iface.v,
   SHA-256 ea22ad2d413a649bd6d33a4050268102d204166dd93aa534c0cf8dacf4e64ec5; 2 modules of those files joined in this
   one; lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeProgAndAFake_iface.v,
   SHA-256 3dcd7cc71ccb53be80bc230f8fa0697f763932e289e49bf3483b81f05e2feff6; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them ATsafeProgAndAFake_iface.<module>:
   ATsafeProg, AFake_iface. *)
From Stdlib Require Strings.String ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec ITree Nodes Decode CTree ZifyLit Tac MachineStepsAndNumberGoals
  MachineSteps_FastStepsAndStepDiet MemAnd3More Cells RegsEquivAnd2More Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require AcctCore
  StepFAndExecF ITreeA AsanMachineSteps_MmapAnswers NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree Harness AsanProgDepsAnd2More RSimAnd8More RSimProgAnd5More MI_Inv LB_Inv CRSimAnd7More AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Printf_piecesAnd4More STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  AProtoAnd2More ATsafeCore CProtoAnd2More BImg ABase BothRuntimeState FakeCellsAndAFake_iface_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module ATsafeProg.
Import Stdlib.Strings.String.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore StepFAndExecF.ExecF ITreeA.
Import AsanMachineSteps_MmapAnswers.ModelX.
Import AsanMachineSteps_MmapAnswers.MmXfer.
Import NodesAAndSysStepF.NodesA.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.MPaths STree StdioAnd5More.Stdio
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver RSimAnd8More.StepB RSimProgAnd5More.EquivShared
  RSimProgAnd5More.EquivProg RSimAnd8More.RSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  RSimProgAnd5More.SizeHist RSimProgAnd5More.RSimProg.
Import Printf_piecesAnd4More.Keeps.
Import AProtoAnd2More.AProto.
Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ATsafeCore.
Import CTree.
Import RSimAnd8More.CMonad.
Import CProtoAnd2More.CLogicA.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation M := StdioAnd5More.Monad.M.
Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Section CANSEC1. Context {rc : runConstT}.
Section Prog.
Context {St : Type}.
Variable NMAX : nat.
Local Notation TSM := (TSM NMAX (St:=St)).
Local Notation preT := (preT (St:=St)).
Local Notation postM := (postM (St:=St)).


Lemma TSM_bind' {X Y} (P : preT) (m : M St X) (f : X -> M St Y) (Q1 : postM X) (Q : postM Y) :
  TSM P m Q1 -> (forall x, TSM (Q1 x) (f x) Q) -> TSM P (mbind m f) Q.
Proof. intros Hm Hf. eapply TSM_bind; [exact Hm|]. intros x. eapply TSM_pre; [apply Hf|]. intros RNG A s mo [_ H]; exact H. Qed.

Lemma TSM_seq {X Y} (P P1 : preT) (m : M St X) (f : X -> M St Y) (Q : postM Y) :
  TSM P m (fun _ => P1) -> (forall x, TSM P1 (f x) Q) -> TSM P (mbind m f) Q.
Proof. intros Hm Hf. eapply TSM_bind'; [exact Hm| exact Hf]. Qed.

Lemma TSM_ret' {X} (x : X) (P : preT) :
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo) -> TSM P (mret x) (fun _ => P).
Proof. intros HA. apply TSM_ret. intros RNG A s mo Hp. split; [apply (HA _ _ _ _ Hp)| exact Hp]. Qed.

Lemma TSM_false {X} (m : M St X) (Q : postM X) : TSM (fun _ _ _ _ => False) m Q.
Proof. intros RNG A s mo []. Qed.

Lemma TSM_pointwise {X} (P : preT) (m : M St X) (Q : postM X) :
  (forall RNG0 A0 s0 mo0, P RNG0 A0 s0 mo0 -> TSM (fun RNG A s mo => RNG = RNG0 /\ A = A0 /\ s = s0 /\ mo = mo0) m Q) -> TSM P m Q.
Proof. intros H RNG A s mo Hp. apply (H _ _ _ _ Hp). repeat split; reflexivity. Qed.

Lemma TSM_pure' {X} (phi : Prop) (Pr : preT) (m : M St X) (Q : postM X) :
  (phi -> TSM Pr m Q) -> TSM (fun RNG A s mo => phi /\ Pr RNG A s mo) m Q.
Proof. intros H RNG A s mo [Hphi Hp]. apply (H Hphi). exact Hp. Qed.

Lemma TSM_pure_r0 {X} (phi : Prop) (Pr : preT) (m : M St X) (Q : postM X) :
  TSM Pr m Q -> TSM (fun RNG A s mo => Pr RNG A s mo /\ phi) m Q.
Proof. intros H RNG A s mo [Hp _]. apply H. exact Hp. Qed.
Lemma TSM_pure_r {X} (phi : Prop) (Pr : preT) (m : M St X) (Q : postM X) :
  (phi -> TSM Pr m Q) -> TSM (fun RNG A s mo => Pr RNG A s mo /\ phi) m Q.
Proof. intros H RNG A s mo [Hp Hphi]. apply (H Hphi). exact Hp. Qed.

Lemma TSM_if' {X} (b : bool) (Pr : preT) (m1 m2 : M St X) (Q : postM X) :
  (b = true -> TSM Pr m1 Q) -> (b = false -> TSM Pr m2 Q) -> TSM Pr (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.

Context {P : Type}.
Variable JX : list (P * Z) -> Z -> preT.
Hypothesis JX_acct : forall Y v RNG A s mo, JX Y v RNG A s mo -> acct_ok NMAX RNG A mo.
Hypothesis JX_perm : forall Y Y' v RNG A s mo, Permutation Y Y' -> JX Y v RNG A s mo -> JX Y' v RNG A s mo.
Hypothesis JX_credit : forall Y v v' RNG A s mo, 0 <= v' <= v -> JX Y v RNG A s mo -> JX Y v' RNG A s mo.
Hypothesis JX_nonneg : forall Y v RNG A s mo, JX Y v RNG A s mo -> 0 <= v.
Hypothesis JX_io : forall n Y v RNG A s mo rsp mo' evs, io_node n -> nstep n mo rsp mo' evs -> JX Y v RNG A s mo -> JX Y v RNG A s mo'.
Variable QOV : Z.
Hypothesis HQOV : 0 <= QOV.
Variables (NREQ : nat) (RMAX : Z).

Local Notation sizes := (map (@snd P Z)).
Local Notation names := (map (@fst P Z)).

Definition TSJ {X} (Y : list (P * Z)) (v : Z) (m : M St X) : Prop := TSM (JX Y v) m (fun _ => JX Y v).

Lemma TSJ_ret {X} Y v (x : X) : TSJ Y v (mret x).
Proof. apply TSM_ret'. apply JX_acct. Qed.

Lemma TSJ_munr {X} Y v : TSJ Y v (munr (A:=X)).
Proof. unfold TSJ. apply TSM_munr. apply JX_acct. Qed.

Lemma TSJ_bind {X Y0} Y v (m : M St X) (f : X -> M St Y0) : TSJ Y v m -> (forall x, TSJ Y v (f x)) -> TSJ Y v (mbind m f).
Proof. intros Hm Hf. unfold TSJ. eapply TSM_seq; [exact Hm| exact Hf]. Qed.

Lemma TSJ_if {X} (b : bool) Y v (m1 m2 : M St X) : TSJ Y v m1 -> TSJ Y v m2 -> TSJ Y v (if b then m1 else m2).
Proof. intros H1 H2. destruct b; assumption. Qed.

Lemma TSJ_msys_io {X} Y v n (dec : resp -> option X) : io_node n -> TSJ Y v (msys n dec).
Proof.
  intros Hio. unfold TSJ. apply TSM_msys_io; [exact Hio| apply JX_acct|].
  intros RNG A s mo rsp mo' evs x HJ Hst _. eapply JX_io; eauto.
Qed.

Section Stdio.
Variables (get : St -> stdout_st) (set : stdout_st -> St -> St).
Hypothesis JX_so : forall Y v RNG A s mo w, JX Y v RNG A s mo -> JX Y v RNG A (set w s) mo.

Lemma rd_so_ok : forall Y v, TSJ Y v (rd_so get).
Proof.
  intros Y v. unfold rd_so, TSJ. eapply TSM_bind'; [apply TSM_get; apply JX_acct|]. intros so.
  apply TSM_ret. intros RNG A s mo [_ H]. split; [eapply JX_acct; exact H| exact H].
Qed.

Lemma upd_so_ok : forall Y v f, TSJ Y v (upd_so get set f).
Proof.
  intros Y v f. unfold upd_so, TSJ. eapply TSM_post; [apply TSM_upd; apply JX_acct|].
  cbv beta. intros [] RNG A s mo _ (s0 & -> & H). apply JX_so. exact H.
Qed.

Lemma stdio_write_loop_ok : forall Y v fuel fd iov, TSJ Y v (stdio_write_loop fuel fd iov).
Proof.
  intros Y v fuel. induction fuel as [|fuel IH]; intros fd iov; cbn [stdio_write_loop].
  - apply TSJ_munr.
  - eapply TSJ_bind; [apply TSJ_msys_io; exact I|]. intros cnt. apply TSJ_if; [apply TSJ_ret| apply IH].
Qed.

Lemma stdio_write_ok : forall Y v fd buf s, TSJ Y v (stdio_write fd buf s).
Proof. intros. unfold stdio_write. apply TSJ_if; [apply TSJ_munr| apply stdio_write_loop_ok]. Qed.

Lemma stdout_stdio_write_ok : forall Y v s, TSJ Y v (stdout_stdio_write get set s).
Proof.
  intros. unfold stdout_stdio_write. eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  eapply TSJ_bind; [apply stdio_write_ok|]. intros _. apply upd_so_ok.
Qed.

Lemma stdout_writefn_ok : forall Y v s, TSJ Y v (stdout_writefn get set s).
Proof.
  intros. unfold stdout_writefn. eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  eapply TSJ_bind; [| intros _; apply stdout_stdio_write_ok].
  apply TSJ_if; [| apply TSJ_ret].
  eapply TSJ_bind; [apply upd_so_ok|]. intros _.
  eapply TSJ_bind; [apply TSJ_msys_io; exact I|]. intros [e|w]; [apply upd_so_ok| apply TSJ_munr].
Qed.

Lemma stdout_towrite_ok : forall Y v, TSJ Y v (stdout_towrite get set).
Proof. intros. unfold stdout_towrite. apply upd_so_ok. Qed.

Lemma stdout_fwritex_ok : forall Y v s, TSJ Y v (stdout_fwritex get set s).
Proof.
  intros. unfold stdout_fwritex. eapply TSJ_bind; [apply stdout_towrite_ok|]. intros _.
  eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  apply TSJ_if; [apply stdout_writefn_ok|]. apply TSJ_if; [| apply upd_so_ok].
  eapply TSJ_bind; [apply TSJ_if; [apply stdout_writefn_ok| apply TSJ_ret]|]. intros _. apply upd_so_ok.
Qed.

Lemma out_pieces_ok : forall Y v ps, TSJ Y v (out_pieces get set ps).
Proof.
  intros Y v ps. induction ps as [|p ps IH]; cbn [out_pieces]; [apply TSJ_ret|].
  eapply TSJ_bind; [apply stdout_fwritex_ok|]. intros _. exact IH.
Qed.

Lemma stdout_vprintf_ok : forall Y v ps, TSJ Y v (stdout_vprintf get set ps).
Proof. intros. unfold stdout_vprintf. eapply TSJ_bind; [apply stdout_towrite_ok|]. intros _. apply out_pieces_ok. Qed.

Lemma stdout_exit_flush_ok : forall Y v, TSJ Y v (stdout_exit_flush get set).
Proof.
  intros. unfold stdout_exit_flush. eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  apply TSJ_if; [apply stdout_writefn_ok| apply TSJ_ret].
Qed.

Lemma stderr_pieces_ok : forall Y v ps buf, TSJ Y v (stderr_pieces (St:=St) buf ps).
Proof.
  intros Y v ps. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply TSJ_ret|].
  apply TSJ_if; [| apply IH]. eapply TSJ_bind; [apply stdio_write_ok|]. intros _. apply IH.
Qed.

Lemma stderr_fprintf_ok : forall Y v ps, TSJ Y v (stderr_fprintf (St:=St) ps).
Proof. intros. unfold stderr_fprintf. eapply TSJ_bind; [apply stderr_pieces_ok|]. intros buf. apply stdio_write_ok. Qed.

Lemma stderr_fwrite_ok : forall Y v s, TSJ Y v (stderr_fwrite (St:=St) s).
Proof. intros. unfold stderr_fwrite. apply TSJ_if; [apply stdio_write_ok| apply TSJ_ret]. Qed.

Lemma s_diag_ok : forall Y v d, TSJ Y v (s_diag d).
Proof. intros Y v d. destruct d; cbn [s_diag]; first [apply stderr_fprintf_ok | apply stderr_fwrite_ok]. Qed.

Lemma s_emit_ok : forall Y v z, TSJ Y v (s_emit get set z).
Proof. intros. unfold s_emit. apply stdout_vprintf_ok. Qed.
End Stdio.

Lemma open_ok : forall Y v path, TSJ Y v (msys (NOpen path) dec_open).
Proof. intros. apply TSJ_msys_io. exact I. Qed.

Lemma close_ok : forall Y v fd, TSJ Y v (msys (NClose fd) dec_close).
Proof. intros. apply TSJ_msys_io. exact I. Qed.

Lemma read_ok : forall Y v fd buf cnt, 0 <= cnt < 2^64 ->
  TSM (JX Y v) (msys (NRead fd buf cnt) (dec_read buf cnt))
      (fun a RNG A s mo => JX Y v RNG A s mo /\ match a with RdData bs => zlength bs <= cnt | RdErr _ => True end).
Proof.
  intros Y v fd buf cnt Hcnt. apply TSM_msys_io; [exact I| apply JX_acct|].
  intros RNG A s mo rsp mo' evs x HJ Hst Hdec. split; [eapply (JX_io (NRead fd buf cnt)); eauto; exact I|].
  destruct (dec_read_Some buf cnt rsp x ltac:(lia) Hdec) as [ci Hx]. destruct x as [e|bs]; [exact I|].
  unfold zlength. lia.
Qed.

Lemma exit_node_ok : forall Y v c (Q : postM Empty_set), TSM (JX Y v) (msys (NExit c) dec_exit) Q.
Proof.
  intros Y v c Q RNG A s mo HJ. unfold msys, enode.
  apply TS_io; [exact I| eapply JX_acct; exact HJ|].
  intros rsp mo' evs Hst _. cbn [nstep] in Hst. destruct Hst.
Qed.

Section Target.
Variables (malloc : Z -> M St (option P)) (free : P -> M St unit) (emit : Z -> M St unit).

Hypothesis Um : forall Y v n, 0 <= n <= REQMAX -> HISTOK (n :: sizes Y) ->
  TSM (fun RNG A s mo => JX Y v RNG A s mo /\ n + QOV <= v) (malloc n)
      (fun r RNG A s mo => exists q, r = Some q /\ JX ((q, n) :: Y) (v - n - QOV) RNG A s mo /\ n < 2^63).
Hypothesis Uf : forall Y v p n, TSM (JX ((p, n) :: Y) v) (free p) (fun _ => JX Y v).
Hypothesis Uemit : forall Y v z, TSJ Y v (emit z).

Lemma malloc_seq {X} Y v n (k : option P -> M St X) (Q : postM X) :
  0 <= n <= REQMAX -> HISTOK (n :: sizes Y) ->
  (forall q, n < 2^63 -> TSM (JX ((q, n) :: Y) (v - n - QOV)) (k (Some q)) Q) ->
  TSM (fun RNG A s mo => JX Y v RNG A s mo /\ n + QOV <= v) (mbind (malloc n) k) Q.
Proof.
  intros Hn HH Hk. eapply TSM_bind'; [apply Um; [exact Hn| exact HH]|].
  intros [q|]; cbv beta.
  - apply (TSM_pure _ _ (n < 2^63)); [intros RNG A s mo (q' & _ & _ & Hlt); exact Hlt|]. intros Hlt.
    eapply TSM_pre; [apply Hk; exact Hlt|]. intros RNG A s mo (q' & E & HJ & _). injection E as ->. exact HJ.
  - eapply TSM_pre; [apply TSM_false|]. intros RNG A s mo (q' & E & _). discriminate E.
Qed.

Lemma free_seq {X} Y v p n (k : unit -> M St X) (Q : postM X) :
  TSM (JX Y v) (k tt) Q -> TSM (JX ((p, n) :: Y) v) (mbind (free p) k) Q.
Proof. intros Hk. eapply TSM_seq; [apply Uf|]. intros []. exact Hk. Qed.

Definition olist (sb : option (P * Z)) : list (P * Z) := match sb with Some b => [b] | None => [] end.

Variable script : list Z -> list Z.
Hypothesis Hscript : forall data, (length (script data) <= NREQ)%nat /\ Forall (fun n => 0 <= n <= RMAX) (script data).
Hypothesis HNREQ : (NREQ <= 2)%nat.
Hypothesis HRMAX : 0 <= RMAX <= REQMAX.

Definition FUZZ_COST : Z := Z.of_nat NREQ * (RMAX + QOV).
Lemma FUZZ_COST_nonneg : 0 <= FUZZ_COST. Proof. unfold FUZZ_COST. clear - HQOV HRMAX. nia. Qed.

Lemma alloc_all_ok : forall ns T X v,
  Forall (fun n => 0 <= n <= RMAX) ns -> (length T + length X + length ns <= 4)%nat ->
  Z.of_nat (length ns) * (RMAX + QOV) <= v ->
  TSM (JX (T ++ X) v) (alloc_all malloc ns (names T))
      (fun ps RNG A s mo => exists T', ps = names T' /\ (length T' <= length T + length ns)%nat
                                      /\ JX (T' ++ X) (v - Z.of_nat (length ns) * (RMAX + QOV)) RNG A s mo).
Proof.
  induction ns as [|n ns IH]; intros T X v Hns HL Hv; cbn [alloc_all].
  - apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists T. split; [reflexivity|]. split; [lia|].
    eapply JX_credit; [| exact HJ]. pose proof (JX_nonneg _ _ _ _ _ _ HJ). cbn [length]. lia.
  - inversion Hns as [|n' ns' Hn Hns' E]; subst. cbn [length] in HL, Hv |- *.
    assert (HK : 0 <= Z.of_nat (length ns) * (RMAX + QOV)) by nia.
    eapply TSM_pre; [apply (malloc_seq (T ++ X) v n)|].
    + lia.
    + apply HISTOK_amb0. rewrite length_map, length_app. lia.
    + intros q _. cbv beta iota.
      eapply TSM_post; [apply (IH ((q, n) :: T) X (v - n - QOV) Hns'); [cbn [length]; lia| nia]|].
      cbv beta. intros ps RNG A s mo _ (T' & -> & HLT & HJ). exists T'. split; [reflexivity|]. split; [cbn [length] in HLT |- *; lia|].
      eapply JX_credit; [| exact HJ]. pose proof (JX_nonneg _ _ _ _ _ _ HJ). nia.
    + intros RNG A s mo HJ. split; [exact HJ| nia].
Qed.

Lemma free_all_ok : forall T X v, TSM (JX (T ++ X) v) (free_all free (names T)) (fun _ => JX X v).
Proof.
  induction T as [|[p n] T IH]; intros X v; cbn [free_all map fst app].
  - apply TSM_ret'. apply JX_acct.
  - apply free_seq. apply IH.
Qed.

Definition RUN_COST : Z := MAX_INPUT + QOV + 4 * FUZZ_COST.
Lemma RUN_COST_nonneg : 0 <= RUN_COST.
Proof. pose proof FUZZ_COST_nonneg as F0. unfold RUN_COST, MAX_INPUT. clear - F0 HQOV. lia. Qed.

Local Notation cTSM := (cTSM NMAX (St:=St)).
Variables pre opt : list Z.
Hypothesis Hclient : (length (pre ++ opt) <= NREQ)%nat /\ Forall (fun n => 0 <= n <= RMAX) (pre ++ opt).
Local Notation fuzz1c := (CRSimAnd7More.HarnessC.fuzz_one malloc free pre opt).

Lemma fuzz_without_ok : forall T X v, TSM (JX (T ++ X) v) (CRSimAnd7More.HarnessC.fuzz_without free (names T)) (fun _ =>
  JX X v).
Proof. intros T X v. unfold CRSimAnd7More.HarnessC.fuzz_without. eapply TSM_seq; [apply free_all_ok|]. intros _. apply
  TSM_ret'. apply JX_acct. Qed.

Lemma fuzz_with_ok : forall ns T X v, Forall (fun n => 0 <= n <= RMAX) ns -> (length T + length X + length ns <= 4)%nat ->
  Z.of_nat (length ns) * (RMAX + QOV) <= v ->
  TSM (JX (T ++ X) v) (CRSimAnd7More.HarnessC.fuzz_with malloc free ns (names T)) (fun _ => JX X (v - Z.of_nat (length
    ns) * (RMAX + QOV))).
Proof.
  intros ns T X v Hns HL Hv. unfold CRSimAnd7More.HarnessC.fuzz_with.
  eapply TSM_bind'; [apply (alloc_all_ok ns T X v Hns HL Hv)|].
  intros ps. apply TSM_exI. intros T'. apply TSM_pure'. intros ->. apply TSM_pure'. intros _.
  eapply TSM_seq; [apply free_all_ok|]. intros _. apply TSM_ret'. apply JX_acct.
Qed.

Lemma fuzz_oneC_ok : forall X v data, (length X <= 2)%nat -> FUZZ_COST <= v ->
  cTSM (JX X v) (fuzz1c data) (fun _ => JX X (v - FUZZ_COST)).
Proof.
  intros X v data HLX Hv. unfold CRSimAnd7More.HarnessC.fuzz_one. destruct Hclient as [CL CS]. rewrite length_app in CL.
  apply Forall_app in CS. destruct CS as [CSp CSo].
  assert (K0 : 0 <= RMAX + QOV) by (clear - HQOV HRMAX; lia).
  assert (K1 : Z.of_nat (length pre) * (RMAX + QOV) + Z.of_nat (length opt) * (RMAX + QOV) <= FUZZ_COST) by (unfold FUZZ_COST; clear - CL K0; nia).
  assert (K2 : 0 <= Z.of_nat (length opt) * (RMAX + QOV)) by (clear - K0; nia).
  assert (K3 : 0 <= Z.of_nat (length pre) * (RMAX + QOV)) by (clear - K0; nia).
  eapply cTSM_bind'; [apply cTSM_lift; apply (alloc_all_ok pre [] X v CSp); [cbn [length]; lia| lia]|].
  intros ps. apply cTSM_exI. intros T'. apply cTSM_pure'. intros ->. apply cTSM_pure'. intros HT'. cbn [length] in HT'.
  assert (DONE : forall w, v - FUZZ_COST <= w -> TSM (JX (T' ++ X) w) (CRSimAnd7More.HarnessC.fuzz_without free (names
    T')) (fun _ => JX X (v - FUZZ_COST))).
  { intros w Hw. eapply TSM_post; [apply fuzz_without_ok|]. cbv beta. intros x RNG A s mo _ HJ.
    eapply JX_credit; [| exact HJ]. pose proof (JX_nonneg _ _ _ _ _ _ HJ). pose proof FUZZ_COST_nonneg. lia. }
  apply cTSM_if'; intros _.
  - apply cTSM_lift. apply DONE. lia.
  - apply cTSM_choice.
    + apply cTSM_lift. eapply TSM_post; [apply (fuzz_with_ok opt T' X _ CSo); [lia| lia]|].
      cbv beta. intros x RNG A s mo _ HJ. eapply JX_credit; [| exact HJ]. pose proof (JX_nonneg _ _ _ _ _ _ HJ). lia.
    + apply cTSM_lift. apply DONE. lia.
Qed.

Lemma run_callsC_ok : forall n X payload rcd v, (length X <= 2)%nat -> Z.of_nat n * FUZZ_COST <= v ->
  cTSM (JX X v) (CRSimAnd7More.AdapterC.run_calls fuzz1c emit n payload rcd) (fun _ => JX X (v - Z.of_nat n *
    FUZZ_COST)).
Proof.
  pose proof FUZZ_COST_nonneg as F0.
  induction n as [|n IH]; intros X payload rcd v HLX Hv; cbn [CRSimAnd7More.AdapterC.run_calls].
  - apply cTSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. eapply JX_credit; [| exact HJ].
    pose proof (JX_nonneg _ _ _ _ _ _ HJ). lia.
  - eapply cTSM_bind'; [apply fuzz_oneC_ok; [exact HLX| nia]|]. intros rcd'.
    eapply cTSM_seq; [apply cTSM_lift; apply Uemit|]. intros _.
    eapply cTSM_post; [apply IH; [exact HLX| nia]|].
    cbv beta. intros x RNG A s mo _ HJ. eapply JX_credit; [| exact HJ]. pose proof (JX_nonneg _ _ _ _ _ _ HJ). nia.
Qed.

Theorem target_runC_ok : forall X cfg payload v, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> RUN_COST <= v ->
  cTSM (JX X v) (CRSimAnd7More.AdapterC.target_run malloc free fuzz1c emit cfg payload) (fun _ => JX X (v - RUN_COST)).
Proof.
  intros X cfg payload v HLX Hp Hv. unfold CRSimAnd7More.AdapterC.target_run.
  assert (Hpl : 0 <= zlength payload) by (unfold zlength; lia).
  pose proof FUZZ_COST_nonneg as F0.
  assert (HN : 0 <= Z.of_nat (Z.to_nat (1 + Z.land cfg 3)) <= 4).
  { assert (HL3 : Z.land cfg 3 = cfg mod 4) by (apply (Z.land_ones cfg 2); lia).
    pose proof (Z.mod_pos_bound cfg 4 ltac:(lia)). lia. }
  set (NC := Z.to_nat (1 + Z.land cfg 3)) in *.
  eapply cTSM_bind' with (Q1 := fun a RNG A s mo => exists ob w, a = Some (option_map fst ob) /\ v - (MAX_INPUT + QOV) <= w
                                                 /\ JX (olist ob ++ X) w RNG A s mo).
  { apply cTSM_lift. unfold CRSimAnd7More.AdapterC.payload_copy. apply TSM_if'; intros C.
    - apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists None, v. cbn. split; [reflexivity|]. split; [unfold MAX_INPUT; lia| exact HJ].
    - apply Z.eqb_neq in C. eapply TSM_pre; [apply (malloc_seq X v (zlength payload))|].
      + unfold REQMAX, MAX_INPUT in *; lia.
      + apply HISTOK_amb0. rewrite length_map. lia.
      + intros p _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists (Some (p, zlength payload)), (v - zlength payload - QOV). cbn.
        split; [reflexivity|]. split; [lia| exact HJ].
      + intros RNG A s mo HJ. split; [exact HJ| unfold RUN_COST in Hv; lia]. }
  intros a. apply cTSM_exI. intros ob. apply cTSM_exI. intros w. apply cTSM_pure'. intros ->. apply cTSM_pure'. intros Hw.
  cbn [option_map].
  eapply cTSM_bind'; [apply (run_callsC_ok NC (olist ob ++ X)); [destruct ob as [[p n]|]; cbn [olist app length]; lia| unfold RUN_COST in Hv; nia]|]. intros rcd.
  eapply cTSM_seq with (P1 := JX X (w - Z.of_nat NC * FUZZ_COST)).
  { apply cTSM_lift. destruct ob as [[p n]|]; cbn [olist app option_map fst]; [apply Uf| apply TSM_ret'; apply JX_acct]. }
  intros _. apply cTSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. eapply JX_credit; [| exact HJ].
  pose proof (JX_nonneg _ _ _ _ _ _ HJ). unfold RUN_COST, MAX_INPUT in *. nia.
Qed.
End Target.

Section Driver.
Variable io_ : IOStyle St.
Variables (malloc : Z -> M St (option P)) (free : P -> M St unit) (read_stage : Z).
Variables (alloc_init : Z -> M St unit) (run : Z -> list Z -> M St Z) (alloc_count : M St Z).

Hypothesis Um : forall Y v n, 0 <= n <= REQMAX -> HISTOK (n :: sizes Y) ->
  TSM (fun RNG A s mo => JX Y v RNG A s mo /\ n + QOV <= v) (malloc n)
      (fun r RNG A s mo => exists q, r = Some q /\ JX ((q, n) :: Y) (v - n - QOV) RNG A s mo /\ n < 2^63).
Hypothesis Uf : forall Y v p n, TSM (JX ((p, n) :: Y) v) (free p) (fun _ => JX Y v).
Hypothesis Udiag : forall Y v d, TSJ Y v (io_diag io_ d).
Hypothesis Uinit : forall Y v bm, TSJ Y v (alloc_init bm).
Hypothesis Ucount : forall Y v, TSJ Y v alloc_count.
Hypothesis Urun : forall X cfg payload v, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> RUN_COST <= v ->
  TSM (JX X v) (run cfg payload) (fun _ => JX X (v - RUN_COST)).
Hypothesis Uioexit : forall Y v, TSJ Y v (io_exit io_).
Hypothesis HRMAX : 0 <= RMAX <= REQMAX.

Definition rd_pot (cap : Z) : Z := 2^27 - 2 * cap.
Definition READ_COST : Z := 2^27 + QOV * 11.
Definition MAIN_COST : Z := READ_COST + RUN_COST.

Definition rd_rel (vb : Z) (st : @rd_st P) : preT := fun RNG A s mo =>
  exists v, JX [(rd_buf st, rd_cap st)] v RNG A s mo /\ zlength (rd_content st) <= rd_cap st
            /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ Z.of_nat k /\ vb + rd_pot (rd_cap st) + QOV * (10 - Z.of_nat k) <= v).

Definition QR (vb : Z) (r : @rd_result P) : preT :=
  match r with
  | RdExit => fun RNG A s mo => exists X' v', JX X' v' RNG A s mo
  | RdDone b c => fun RNG A s mo => (exists cap, JX [(b, cap)] vb RNG A s mo) /\ zlength c <= MAX_INPUT
  end.

Lemma read_loop_body_ok : forall fd path vb st, 0 <= vb ->
  TSM (rd_rel vb st) (read_loop_body io_ malloc free read_stage fd path st)
      (fun r => match r with inl st' => rd_rel vb st' | inr res => QR vb res end).
Proof.
  intros fd path vb st Hvb. unfold read_loop_body.
  apply TSM_exI. intros v. apply TSM_pointwise. intros RNG0 A0 s0 mo0 (Ho0 & Hlen & (k & Hk & Hcap & Hpot)).
  pose proof (pow2_le_1024' k Hk) as Hp2. unfold rd_pot in Hpot.
  eapply TSM_bind' with
    (Q1 := fun g => match g with
                    | None => fun RNG A s mo => exists X' v', JX X' v' RNG A s mo
                    | Some st1 => fun RNG A s mo => rd_rel vb st1 RNG A s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                    end).
  { destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Heq|Hne].
    - destruct (Z.leb_spec MAX_INPUT (rd_cap st)) as [Hbig|Hsmall].
      + eapply TSM_seq; [eapply TSM_pre; [apply (Udiag [(rd_buf st, rd_cap st)] v)| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]|].
        intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists [(rd_buf st, rd_cap st)], v. exact HJ.
      + assert (Hk9 : (k <= 9)%nat).
        { destruct (Nat.le_gt_cases k 9) as [|Hgt]; [assumption|]. exfalso. assert (k = 10%nat) as -> by lia. unfold MAX_INPUT in Hsmall. cbn in Hcap. lia. }
        assert (Hp9 : 2 ^ Z.of_nat k <= 512) by (change 512 with (2^9); apply Z.pow_le_mono_r; lia).
        eapply TSM_pre; [apply (malloc_seq malloc Um [(rd_buf st, rd_cap st)] v (rd_cap st * 2))|].
        { unfold REQMAX, MAX_INPUT in *; lia. }
        { apply HISTOK_amb0. cbn; lia. }
        2:{ intros ? ? ? ? (-> & -> & -> & ->). split; [exact Ho0| nia]. }
        intros nb _. cbn beta iota.
        eapply TSM_seq.
        { eapply TSM_pre; [apply (Uf [(nb, rd_cap st * 2)] (v - rd_cap st * 2 - QOV) (rd_buf st) (rd_cap st))|]. intros ? ? ? ? Ho. eapply JX_perm; [apply perm_swap| exact Ho]. }
        intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. cbn. unfold rd_rel. cbn.
        split; [| split; [reflexivity| lia]].
        exists (v - rd_cap st * 2 - QOV). splits; auto; try lia.
        exists (S k). split; [lia|]. split; [rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia|]. unfold rd_pot. rewrite Nat2Z.inj_succ. lia.
    - apply TSM_ret. intros ? ? ? ? (-> & -> & -> & ->). split; [eapply JX_acct; exact Ho0|]. unfold rd_rel. splits; auto; try lia.
      exists v. splits; auto; try (unfold rd_pot; lia). exists k. unfold rd_pot. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply TSM_ret. intros RNG A s mo H. split; [destruct H as (X' & v' & HJ); eapply JX_acct; exact HJ| exact H]. }
  apply TSM_pure_r. intros [Hct Hlt]. rewrite Hct.
  apply TSM_pointwise. intros RNG1 A1 s1' mo1 (w & Ho & Hlen' & (k' & Hk' & Hcap' & Hpot')).
  pose proof (pow2_le_1024' k' Hk') as Hp2'.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 <= want <= want0 /\ want < 2^64). { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  eapply TSM_bind'.
  { eapply TSM_pre; [apply (read_ok [(rd_buf st1, rd_cap st1)] w fd _ want); lia|].
    intros ? ? ? ? (-> & -> & -> & ->). exact Ho. }
  intros [e|bs]; cbn beta iota.
  - apply TSM_pure_r0. eapply TSM_seq; [apply Udiag|]. intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists [(rd_buf st1, rd_cap st1)], w. exact HJ.
  - destruct (length bs =? 0)%nat eqn:C.
    + apply TSM_ret. intros RNG A s mo [Ho' _]. split; [eapply JX_acct; exact Ho'|]. cbn. split; [exists (rd_cap st1); eapply JX_credit; [| exact Ho']; unfold rd_pot in Hpot'; nia|].
      unfold MAX_INPUT in *. lia.
    + apply TSM_ret. intros RNG A s mo [Ho' Hbs]. split; [eapply JX_acct; exact Ho'|]. unfold rd_rel. cbn. exists w. rewrite zlength_app', zlength_u8s', ?Hct. splits; auto; [lia| exists k'; auto].
Qed.

Lemma read_all_ok : forall path v, READ_COST <= v ->
  TSM (JX [] v) (read_all io_ malloc free read_stage path) (QR (v - READ_COST)).
Proof.
  intros path v Hv. unfold read_all.
  assert (Hvb : 0 <= v - READ_COST).
  { unfold READ_COST in *. lia. }
  eapply TSM_bind'; [apply open_ok|]. intros [e|fd]; cbn beta iota.
  - eapply TSM_seq; [apply Udiag|]. intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists [], v. exact HJ.
  - eapply TSM_pre; [apply (malloc_seq malloc Um [] v 65536)|].
    { unfold REQMAX; lia. } { apply HISTOK_amb0; cbn; lia. }
    2:{ intros RNG A s mo HJ. split; [exact HJ| unfold READ_COST in Hv; lia]. }
    intros buf _. cbn beta iota.
    eapply TSM_bind'.
    + eapply TSM_pre.
      * apply (TSM_loop _ (rd_rel (v - READ_COST)) (QR (v - READ_COST))).
        -- intros st. eapply TSM_post; [apply read_loop_body_ok; exact Hvb|]. intros [st'|r] RNG A s mo _ H; exact H.
        -- intros st RNG A s mo (w & HJ & _). eapply JX_acct; exact HJ.
      * intros RNG A s mo HJ. unfold rd_rel. cbn. exists (v - 65536 - QOV). split; [exact HJ|]. split; [unfold zlength; cbn; lia|].
        exists 0%nat. split; [lia|]. split; [reflexivity|]. unfold rd_pot, READ_COST. cbn. lia.
    + intros [|buf' c]; cbn beta iota.
      * apply TSM_ret. intros RNG A s mo H. split; [destruct H as (X' & v' & HJ); eapply JX_acct; exact HJ| exact H].
      * apply TSM_pure_r. intros Hlen. apply TSM_exI. intros cap.
        eapply TSM_seq; [apply close_ok|]. intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. cbn. split; [exists cap; exact HJ| exact Hlen].
Qed.

Lemma exit_model_ok : forall code (Q : postM Empty_set),
  TSM (fun RNG A s mo => exists X v, JX X v RNG A s mo) (exit_model io_ code) Q.
Proof.
  intros code Q. unfold exit_model. apply TSM_exI. intros X. apply TSM_exI. intros v.
  eapply TSM_seq; [apply Uioexit|]. intros _. apply exit_node_ok.
Qed.

Local Notation cTSM := (cTSM NMAX (St:=St)).
Variable runc : Z -> list Z -> MC St Z.
Hypothesis UrunC : forall X cfg payload v, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> RUN_COST <= v ->
  cTSM (JX X v) (runc cfg payload) (fun _ => JX X (v - RUN_COST)).

Lemma main_modelC_ok : forall argv v, MAIN_COST <= v ->
  cTSM (JX [] v) (CRSimAnd7More.DriverC.main_model io_ malloc free read_stage alloc_init runc alloc_count argv)
       (fun _ RNG A s mo => exists X' v', JX X' v' RNG A s mo).
Proof.
  intros argv v Hv. unfold CRSimAnd7More.DriverC.main_model.
  assert (DONE : forall Y w (z : Z), TSM (JX Y w) (mret z) (fun _ RNG A s mo => exists X' v', JX X' v' RNG A s mo)).
  { intros Y w z. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists Y, w. exact HJ. }
  apply cTSM_if'; intros C.
  { apply cTSM_lift. eapply TSM_seq; [apply Udiag|]. intros _. apply DONE. }
  eapply cTSM_bind'; [apply cTSM_lift; apply read_all_ok; pose proof (RUN_COST_nonneg HRMAX) as R0; unfold MAIN_COST in *; lia|]. intros [|buf c]; cbn beta iota.
  { apply cTSM_ret. intros RNG A s mo H. split; [destruct H as (X' & v' & HJ); eapply JX_acct; exact HJ| exact H]. }
  apply cTSM_pure_r. intros Hlen. apply cTSM_exI. intros cap.
  apply cTSM_if'; intros C1.
  { apply cTSM_lift. eapply TSM_seq; [apply Udiag|]. intros _. eapply TSM_seq; [apply Uf|]. intros _. apply DONE. }
  apply cTSM_if'; intros C2.
  { apply cTSM_lift. eapply TSM_seq; [apply Udiag|]. intros _. eapply TSM_seq; [apply Uf|]. intros _. apply DONE. }
  eapply cTSM_seq; [apply cTSM_lift; apply Uinit|]. intros _.
  eapply cTSM_bind'; [apply (UrunC [(buf, cap)]); [cbn; lia| | unfold MAIN_COST in Hv; lia]|].
  { etransitivity; [| exact Hlen]. unfold zlength. rewrite length_skipn. lia. }
  intros status.
  eapply cTSM_bind' with (Q1 := fun _ => JX [(buf, cap)] (v - READ_COST - RUN_COST)).
  { apply cTSM_lift. destruct (Z.testbit _ 15).
    - eapply TSM_seq; [apply Ucount|]. intros n. apply TSM_ret'. apply JX_acct.
    - apply TSM_ret'. apply JX_acct. }
  intros status'. eapply cTSM_seq; [apply cTSM_lift; apply Uf|]. intros _.
  apply cTSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. eexists _, _. exact HJ.
Qed.

Theorem main_exitC_ok : forall argv v (Q : postM Empty_set), MAIN_COST <= v ->
  cTSM (JX [] v) (cmbind (CRSimAnd7More.DriverC.main_model io_ malloc free read_stage alloc_init runc alloc_count argv)
    (fun code => CRSimAnd7More.DriverC.exit_model io_ code)) Q.
Proof.
  intros argv v Q Hv. eapply cTSM_bind'; [apply main_modelC_ok; exact Hv|]. intros c.
  unfold CRSimAnd7More.DriverC.exit_model. apply cTSM_lift. apply exit_model_ok.
Qed.

End Driver.
End Prog.
End CANSEC1.
End ATsafeProg.

Module AFake_iface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import StepFAndExecF.ExecF ITreeA.
Import AsanEmbed.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import BothRuntimeState_general.ALayout BothRuntimeState.ALayout.

Import C8_Iface.FsKit.
Import STRW_memsetAndRunDraw.RunDraw.
Import FakeCellsAndAFake_iface_data.FakeCells.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import FakeCellsAndAFake_iface_data.AFake_iface_data2.AFake_iface.
Section CANSEC1. Context {rc : runConstT}.
Definition FAKESZ : Z := 11571200.
Definition FK_NCLS : Z := 11.
Definition fk_nframes (c : Z) : Z := 2 ^ (14 - c).
Definition fk_fsize (c : Z) : Z := 2 ^ (6 + c).
Definition fk_flags (L : alayout) (c : Z) : Z := al_fake L + 4096 + (32768 - 2 ^ (15 - c)).
Definition fk_frames (L : alayout) (c : Z) : Z := al_fake L + 36864 + c * 1048576.
Definition fk_flag (L : alayout) (c pos : Z) : Z := fk_flags L c + pos.
Definition fk_frame (L : alayout) (c pos : Z) : Z := fk_frames L c + pos * fk_fsize c.
Definition fflag (L : alayout) (c F : Z) : Z := fk_flags L c + (F - fk_frames L c) / fk_fsize c.

Lemma fk_fsize_pos : forall c, 0 <= c -> 0 < fk_fsize c.
Proof. intros c Hc. unfold fk_fsize. apply Z.pow_pos_nonneg; lia. Qed.
Lemma fk_class_bytes : forall c, 0 <= c <= 14 -> fk_nframes c * fk_fsize c = 1048576.
Proof.
  intros c Hc. unfold fk_nframes, fk_fsize. rewrite <- Z.pow_add_r by lia.
  replace (14 - c + (6 + c)) with 20 by lia. reflexivity.
Qed.
Lemma fk_flags_off : forall c, 0 <= c <= 14 -> 0 <= 32768 - 2 ^ (15 - c) /\ 32768 - 2 ^ (15 - c) + 2 ^ (14 - c) <= 32768 - 2 ^ (14 - c).
Proof.
  intros c Hc. assert (E : 2 ^ (15 - c) = 2 * 2 ^ (14 - c)).
  { replace (15 - c) with (Z.succ (14 - c)) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  rewrite E. assert (0 < 2 ^ (14 - c)) by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ (14 - c) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia). change (2^14) with 16384 in *. lia.
Qed.
Lemma fflag_frame : forall L c pos, 0 <= c -> fflag L c (fk_frame L c pos) = fk_flag L c pos.
Proof.
  intros L c pos Hc. unfold fflag, fk_frame, fk_flag. f_equal.
  pose proof (fk_fsize_pos c Hc). replace (fk_frames L c + pos * fk_fsize c - fk_frames L c) with (pos * fk_fsize c) by lia.
  apply Z.div_mul. lia.
Qed.

Lemma fk_flag_range : forall L c pos, 0 <= c < FK_NCLS -> 0 <= pos < fk_nframes c ->
  al_fake L + 4096 <= fk_flag L c pos < al_fake L + 36864.
Proof.
  intros L c pos Hc Hp. unfold fk_flag, fk_flags, FK_NCLS, fk_nframes in *.
  pose proof (fk_flags_off c ltac:(lia)). lia.
Qed.
Lemma fk_frame_range : forall L c pos, 0 <= c < FK_NCLS -> 0 <= pos < fk_nframes c ->
  fk_frames L c <= fk_frame L c pos /\ fk_frame L c pos + fk_fsize c <= fk_frames L c + 1048576
  /\ al_fake L + 36864 <= fk_frame L c pos /\ fk_frame L c pos + fk_fsize c <= al_fake L + FAKESZ.
Proof.
  intros L c pos Hc Hp. unfold fk_frame, fk_frames, FK_NCLS, FAKESZ in *.
  pose proof (fk_class_bytes c ltac:(lia)) as CB. pose proof (fk_fsize_pos c ltac:(lia)).
  assert (pos * fk_fsize c + fk_fsize c <= 1048576) by nia. nia.
Qed.
Lemma fk_frames_disjoint : forall L c1 p1 c2 p2,
  0 <= c1 < FK_NCLS -> 0 <= p1 < fk_nframes c1 -> 0 <= c2 < FK_NCLS -> 0 <= p2 < fk_nframes c2 ->
  (c1, p1) <> (c2, p2) ->
  fk_frame L c1 p1 + fk_fsize c1 <= fk_frame L c2 p2 \/ fk_frame L c2 p2 + fk_fsize c2 <= fk_frame L c1 p1.
Proof.
  intros L c1 p1 c2 p2 H1 P1 H2 P2 NE.
  pose proof (fk_frame_range L c1 p1 H1 P1) as (A1 & B1 & _). pose proof (fk_frame_range L c2 p2 H2 P2) as (A2 & B2 & _).
  destruct (Z.eq_dec c1 c2) as [<-|NC].
  - assert (p1 <> p2) by congruence. unfold fk_frame. pose proof (fk_fsize_pos c1 ltac:(lia)). nia.
  - unfold fk_frames in *. nia.
Qed.
Lemma fk_flags_disjoint : forall L c1 p1 c2 p2,
  0 <= c1 < FK_NCLS -> 0 <= p1 < fk_nframes c1 -> 0 <= c2 < FK_NCLS -> 0 <= p2 < fk_nframes c2 ->
  (c1, p1) <> (c2, p2) -> fk_flag L c1 p1 <> fk_flag L c2 p2.
Proof.
  intros L c1 p1 c2 p2 H1 P1 H2 P2 NE. unfold fk_flag, fk_flags, FK_NCLS, fk_nframes in *.
  destruct (Z.eq_dec c1 c2) as [<-|NC]; [assert (p1 <> p2) by congruence; lia|].
  pose proof (fk_flags_off c1 ltac:(lia)) as [X1 Y1]. pose proof (fk_flags_off c2 ltac:(lia)) as [X2 Y2].
  assert (MONO : forall a b, 0 <= a -> a < b -> b <= 14 -> 32768 - 2 ^ (15 - a) + 2 ^ (14 - a) <= 32768 - 2 ^ (15 - b)).
  { intros a b Ha Hab Hb.
    assert (E : 2 ^ (15 - a) = 2 * 2 ^ (14 - a)) by (replace (15 - a) with (Z.succ (14 - a)) by lia; rewrite Z.pow_succ_r by lia; reflexivity).
    assert (2 ^ (15 - b) <= 2 ^ (14 - a)) by (apply Z.pow_le_mono_r; lia). lia. }
  destruct (Z.lt_ge_cases c1 c2).
  - pose proof (MONO c1 c2 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - pose proof (MONO c2 c1 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.


Definition afake_geom (L : alayout) : Prop :=
     al_fake L mod 4096 = 0 /\ ablk (al_fake L) (al_fake L + FAKESZ) /\ al_fake L + FAKESZ <= ATOP
  /\ al_dtls L mod 4096 = 0 /\ (sclr (al_dtls L) 4096 /\ iclr (al_dtls L) 4096 /\ 4096 <= al_dtls L) /\ al_dtls L + 4096 <= ATOP
  /\ (sclr (al_t L) 4096 /\ iclr (al_t L) 4096 /\ 4096 <= al_t L) /\ al_t L + 4096 <= ATOP
  /\ (al_fake L + FAKESZ <= al_dtls L \/ al_dtls L + 4096 <= al_fake L)
  /\ (al_t L + 4096 <= al_dtls L \/ al_dtls L + 4096 <= al_t L)
  /\ (al_t L + 4096 <= al_fake L \/ al_fake L + FAKESZ <= al_t L).

End CANSEC1.
Notation FKB c F n := (mkABlock (ABFake c) F n).

Section CANSEC2. Context {rc : runConstT}.
Definition AFAKE (L : alayout) (LB : list ablock) (m : amem) : Prop :=
     afake_geom L
  /\ afake_cells L m
  /\ (exists (h0 h1 h2 : word) (hs : list byte), rw_cells bsegs m (al_fake L) [C8 h0; C8 h1; C8 h2; CB 64 hs])
  /\ rw_cells bsegs m (al_fake L + 88) [C8 (Z_to_bv 64 20)]
  /\ rw_cells bsegs m (al_fake L + 96) [C1 (Z_to_bv 8 0)]
  /\ dc_at m (al_fake L + 4096) (FAKESZ - 4096)
  /\ dc_at m (shad (al_fake L)) (shlen FAKESZ)
  /\ (forall c pos b, 0 <= c < FK_NCLS -> 0 <= pos < fk_nframes c ->
        m (wa (fk_flag L c pos)) = Some b -> b <> Z_to_bv 8 0 ->
        In (FKB c (fk_frame L c pos) (fk_fsize c)) LB)
  /\ (forall c F n, In (FKB c F n) LB ->
        0 <= c < FK_NCLS /\ n = fk_fsize c /\
        exists pos, 0 <= pos < fk_nframes c /\ F = fk_frame L c pos /\ m (wa (fk_flag L c pos)) = Some (Z_to_bv 8 1)).

Definition afake_rng (L : alayout) (RNG : footprint) : Prop :=
  rng RNG (al_fake L) FAKESZ /\ rng RNG (shad (al_fake L)) (shlen FAKESZ) /\ rng RNG (al_dtls L) 4096.

Lemma afake_rng_mono : forall L R R', fp_le R R' -> afake_rng L R -> afake_rng L R'.
Proof.
  intros L R R' LE (A & B & C).
  assert (M : forall lo n, rng R lo n -> rng R' lo n).
  { intros lo n (R1 & R2 & R3). split; [exact R1|]. split; [exact R2|]. intros b j Hb Hj. apply LE. apply R3; assumption. }
  repeat split; try apply M; try assumption; destruct A, B, C; tauto.
Qed.

Lemma munch_outside_range : forall W m m' A n a,
  munch W m m' -> disjoint_from W A n -> A <= a < A + n -> 0 <= a < 2^64 -> m' (wa a) = m (wa a).
Proof.
  intros W m m' A n a MU D Ha Hr. apply MU. rewrite wa_unsigned by lia. eapply disjoint_outside; eauto.
Qed.

Lemma afake_blocks : forall L LB LB' m,
  AFAKE L LB m -> (forall c F n, In (FKB c F n) LB' <-> In (FKB c F n) LB) -> AFAKE L LB' m.
Proof.
  intros L LB LB' m (G & CE & HS & LOG & NGC & DC1 & DC2 & FL & LV) EQ.
  split; [exact G|]. split; [exact CE|]. split; [exact HS|]. split; [exact LOG|]. split; [exact NGC|].
  split; [exact DC1|]. split; [exact DC2|]. split.
  - intros c pos b Hc Hp Hb NZ. apply (proj2 (EQ _ _ _)). eapply FL; eauto.
  - intros c F n Hin. apply LV. apply (proj1 (EQ _ _ _)). exact Hin.
Qed.

Lemma fk_frame_al64 : forall L c pos, al_fake L mod 4096 = 0 -> 0 <= c -> fk_frame L c pos mod 64 = 0.
Proof.
  intros L c pos AL Hc. unfold fk_frame, fk_frames, fk_fsize.
  assert (E : 2 ^ (6 + c) = 64 * 2 ^ c) by (rewrite Z.pow_add_r by lia; reflexivity). rewrite E.
  replace (al_fake L + 36864 + c * 1048576 + pos * (64 * 2 ^ c))
     with (al_fake L + 64 * (576 + c * 16384 + pos * 2 ^ c)) by lia.
  rewrite Z.add_mod by lia. rewrite Z.mul_comm, Z.mod_mul by lia.
  replace (al_fake L mod 64) with 0; [reflexivity|].
  symmetry. apply Z.mod_divide; [lia|]. apply Z.mod_divide in AL; [|lia].
  destruct AL as [k Hk]. exists (k * 64). lia.
Qed.

Lemma afake_lb : forall L LB m c F n, AFAKE L LB m -> In (FKB c F n) LB ->
  0 <= c < FK_NCLS /\ n = fk_fsize c /\ 0 < n /\ F mod 64 = 0
  /\ al_fake L + 36864 <= F /\ F + n <= al_fake L + FAKESZ
  /\ ablk F (F + n) /\ F + n <= ATOP
  /\ exists pos, 0 <= pos < fk_nframes c /\ F = fk_frame L c pos /\ fflag L c F = fk_flag L c pos
     /\ al_fake L + 4096 <= fflag L c F < al_fake L + 36864.
Proof.
  intros L LB m c F n (G & _ & _ & _ & _ & _ & _ & _ & LV) Hin.
  destruct (LV c F n Hin) as (Hc & Hn & pos & Hp & HF & _). pose proof (fk_frame_range L c pos Hc Hp) as (R1 & R2 & R3 & R4).
  destruct G as (G1 & G2 & G3 & _). pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). unfold AIMG_HI in GL1. pose proof (fk_fsize_pos c ltac:(lia)).
  pose proof (fk_frame_al64 L c pos G1 ltac:(lia)). pose proof (fflag_frame L c pos ltac:(lia)).
  pose proof (fk_flag_range L c pos Hc Hp). unfold FAKESZ in *. subst F n.
  repeat lazymatch goal with |- _ /\ _ => split end; try lia.
  { eapply ablk_sub; [exact G2 | lia | lia]. }
  exists pos. repeat split; lia.
Qed.

Lemma afake_lb_disjoint : forall L LB m c1 F1 n1 c2 F2 n2,
  AFAKE L LB m -> In (FKB c1 F1 n1) LB -> In (FKB c2 F2 n2) LB -> FKB c1 F1 n1 <> FKB c2 F2 n2 ->
  F1 + n1 <= F2 \/ F2 + n2 <= F1.
Proof.
  intros L LB m c1 F1 n1 c2 F2 n2 AF H1 H2 NE.
  destruct AF as (G & _ & _ & _ & _ & _ & _ & _ & LV).
  destruct (LV _ _ _ H1) as (C1 & N1 & p1 & P1 & E1 & _). destruct (LV _ _ _ H2) as (C2 & N2 & p2 & P2 & E2 & _). subst.
  apply fk_frames_disjoint; try assumption. intros E. injection E as <- <-. apply NE. reflexivity.
Qed.

Lemma afake_flag : forall L LB m c F n, AFAKE L LB m -> In (FKB c F n) LB ->
  rw_cells bsegs m (fflag L c F) [C1 (Z_to_bv 8 1)].
Proof.
  intros L LB m c F n AF Hin. pose proof (afake_lb L LB m c F n AF Hin) as (Hc & _ & _ & _ & _ & _ & _ & _ & pos & Hp & HF & EF & FR).
  destruct AF as (G & _ & _ & _ & _ & DC1 & _ & _ & LV). destruct (LV _ _ _ Hin) as (_ & _ & pos' & Hp' & HF' & B1).
  assert (pos' = pos) as ->.
  { subst F. unfold fk_frame in HF'. pose proof (fk_fsize_pos c ltac:(lia)). nia. }
  rewrite EF. destruct G as (G1 & G2 & G3 & _). pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). unfold AIMG_HI in GL1. unfold FAKESZ in *.
  destruct (dc_split m (al_fake L + 4096) (fk_flag L c pos - (al_fake L + 4096)) (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096))) ltac:(replace (fk_flag L c pos - (al_fake L + 4096) + (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096)))) with (FAKESZ - 4096) by (unfold FAKESZ; lia); exact DC1) ltac:(lia) ltac:(lia)) as [_ D2].
  replace (al_fake L + 4096 + (fk_flag L c pos - (al_fake L + 4096))) with (fk_flag L c pos) in D2 by lia.
  destruct (dc_split m (fk_flag L c pos) 1 (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096)) - 1) ltac:(replace (1 + (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096)) - 1)) with (11571200 - 4096 - (fk_flag L c pos - (al_fake L + 4096))) by lia; exact D2) ltac:(lia) ltac:(lia)) as [D3 _].
  destruct (c1_of_dc m _ D3) as [b Hb].
  assert (b = Z_to_bv 8 1) as ->.
  { destruct Hb as [[WF [B0 [B1' BR]]] WR]. specialize (BR 0%nat ltac:(cbn; lia)). cbn in BR. rewrite Z.add_0_r in BR.
    unfold mrd in BR. rewrite B1 in BR. congruence. }
  exact Hb.
Qed.

Lemma afake_release : forall L LB m c F n,
  AFAKE L (FKB c F n :: LB) m -> ~ In (FKB c F n) LB ->
  AFAKE L LB (write_to_mem m (wa (fflag L c F)) [Z_to_bv 8 0]).
Proof.
  intros L LB m c F n AF NI.
  pose proof (afake_lb L _ m c F n AF ltac:(left; reflexivity)) as (Hc & Hn & Npos & _ & _ & _ & _ & _ & pos & Hp & HF & EF & FR).
  pose proof (afake_flag L _ m c F n AF ltac:(left; reflexivity)) as FB. rewrite EF in FB |- *.
  destruct AF as (G & CE & HS & LOG & NGC & DC1 & DC2 & FL & LV). destruct G as (G1 & G2 & G3 & Grest). pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). unfold AIMG_HI in GL1.
  pose proof Grest as (_ & _ & _ & (_ & G7i & _) & _). unfold iclr, AIMG_LO, AIMG_HI in G7i. unfold FAKESZ in *.
  set (m' := write_to_mem m (wa (fk_flag L c pos)) [Z_to_bv 8 0]).
  assert (MU : munch [(fk_flag L c pos, fk_flag L c pos + 1)] m m').
  { subst m'. apply munch_write; [apply munch_refl| lia| cbn; lia| cbn; lia]. }
  assert (WM : wmono bsegs m m') by (subst m'; apply wmono_write, wmono_refl).
  assert (OUT : forall a, 0 <= a < 2^64 -> a <> fk_flag L c pos -> m' (wa a) = m (wa a)).
  { intros a Ha NE. apply MU. rewrite wa_unsigned by lia. cbn. lia. }
  assert (AT : m' (wa (fk_flag L c pos)) = Some (Z_to_bv 8 0)).
  { subst m'. rewrite write_to_mem_spec by (cbn; lia). rewrite wa_unsigned by lia.
    replace (fk_flag L c pos <=? fk_flag L c pos) with true by (symmetry; apply Z.leb_refl).
    cbn [length andb]. rewrite Z.sub_diag.
    replace (fk_flag L c pos <? fk_flag L c pos + Z.of_nat 1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  split; [exact (conj G1 (conj G2 (conj G3 Grest)))|].
  split.
  { destruct CE as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8). unfold afake_cells.
    repeat lazymatch goal with |- _ /\ _ => split end;
      try (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn; lia]).
    eapply dc_at_any2; [exact X8| exact WM| clear -G7i; lia]. }
  split.
  { destruct HS as (h0 & h1 & h2 & hs & HS). exists h0, h1, h2, hs. eapply rw_cells_transport; [exact HS| exact MU| exact WM| cbn; lia]. }
  split; [eapply rw_cells_transport; [exact LOG| exact MU| exact WM| cbn; lia]|].
  split; [eapply rw_cells_transport; [exact NGC| exact MU| exact WM| cbn; lia]|].
  split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
  split.
  { eapply dc_at_any; [exact DC2| exact WM|]. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
  split.
  - intros c' pos' b Hc' Hp' Hb NZ.
    destruct (Z.eq_dec (fk_flag L c' pos') (fk_flag L c pos)) as [EQ|NE].
    + exfalso. rewrite EQ, AT in Hb. congruence.
    + pose proof (fk_flag_range L c' pos' Hc' Hp'). rewrite OUT in Hb by lia.
      destruct (FL c' pos' b Hc' Hp' Hb NZ) as [E|IN]; [|exact IN].
      exfalso. injection E as <- EF' _. apply NE. subst F. unfold fk_frame in EF'. pose proof (fk_fsize_pos c ltac:(lia)).
      assert (pos' = pos).
      { match goal with HS : 0 < fk_fsize c |- _ => apply (Z.mul_cancel_r pos' pos (fk_fsize c)); [clear - HS; lia | clear - EF'; lia] end. }
      subst pos'. reflexivity.
  - intros c' F' n' Hin. destruct (LV c' F' n' ltac:(right; exact Hin)) as (Hc' & Hn' & pos' & Hp' & HF' & B1).
    split; [exact Hc'|]. split; [exact Hn'|]. exists pos'. split; [exact Hp'|]. split; [exact HF'|].
    destruct (Z.eq_dec (fk_flag L c' pos') (fk_flag L c pos)) as [EQ|NE].
    + exfalso. apply NI.
      destruct (Z.eq_dec c' c) as [EC|NC]; [| exfalso; refine (fk_flags_disjoint L c' pos' c pos Hc' Hp' Hc Hp _ EQ); congruence].
      destruct (Z.eq_dec pos' pos) as [EP|NP]; [| exfalso; refine (fk_flags_disjoint L c' pos' c pos Hc' Hp' Hc Hp _ EQ); congruence].
      subst c' pos'. rewrite HF, Hn. rewrite <- HF', <- Hn'. exact Hin.
    + pose proof (fk_flag_range L c' pos' Hc' Hp'). rewrite OUT by lia. exact B1.
Qed.
End CANSEC2.
End AFake_iface.
