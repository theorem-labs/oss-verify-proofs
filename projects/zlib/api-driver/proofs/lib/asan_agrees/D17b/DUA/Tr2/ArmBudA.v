(*        (                ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0, A DRAFT, of
   DslSpec/ArmBudA (the lead's laid text): THE P FORM OVER THE INLINED ARM CONTRACT Orig/DslSpec/ArmStmtA (      's
   draft). r2 OF THIS TEXT: this header line only. The text copies the binders and premises of the contract's arm_stmtAx and changes only if those do; its code compiled in the trial tree tos4 over the contract's r1 c2dd994d and r2 82f7ef0e (a trial build, nothing more).
   What differs from the laid text:
   - the Requires and the full names point at the Orig/ twins, as the contract's do;
   - [arm_stmtAxP] takes the binders and premises of the contract's [arm_stmtAx] WORD FOR WORD (the real frame
     [aframeA], the fake frame's locals [afkA], ArmStmtP's four headroom premises, s5 = k, the register file
     [arm_regsA], the entry [A_ARM_ENTRY k], the action [arm_actA k] = the step and its accounting), with
     [BudDef.bud_pre d] LAST as before and the post unchanged (the contract's [arm_postA]);
   - [arm_stmtAxP_of] closes by eapply / eassumption (the frame's scratch words are not in the goal).
   What does NOT differ: [implF_tall] and [implMDA_tall_and], statements and proofs. *)
(*         (C-ASan part 1, with W4c,           ): ArmBudU's P form on the ASan image. [arm_stmtAxP] is ArmStmtA's
   arm_stmtAx with BudDef.bud_pre LAST and the post unchanged: arm 13 reads the premise (deflateResetKeep_stmtA r3's
   ss - bs <= 2^30, as U's A13.dreset_UP). [arm_stmtAxP_of] lifts every x-form proof. [implMDA_tall_and] is
   BudLift.implM_tall_and over ImplA.implMDA: the machine post carries a model-level fact about every leaf, which is
   how want_def's model run hands its budget fact (BudKeepB.dT_want_def) to an arm proof. The B form of the record
   (am_stepA, the other arms' lifts, the spine) is C-ASan part 2. Statements and model glue only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
(* Orig/: the image-bound texts through their Orig/ twins; DUA/ModelA is image-free and stays shared *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** the footprint run carries a fact about every leaf (Keeps.impl_tall over ITreeAU2.implF) *)
Lemma implF_tall : forall segs at_node fstep {R} RNG (t : itree node (exc R)) (P : R -> Prop)
    (Q : R -> ExecF.footprint -> machine_state -> Prop) ms,
  @ITreeAU2.implF node segs at_node fstep (exc R) RNG t (ITreeAU2.epostF Q) ms -> tall P t ->
  @ITreeAU2.implF node segs at_node fstep (exc R) RNG t (ITreeAU2.epostF (fun r RNG' ms' => Q r RNG' ms' /\ P r)) ms.
Proof.
  intros segs at_node fstep R RNG t. revert RNG. induction t as [[|r]|n k IH]; intros RNG P Q ms H HP; cbn in *.
  - exact H.
  - eapply ExecF.evtF_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' FS. apply IH; [apply Hk; exact FS| apply HP].
Qed.

(** BudLift.implM_tall_and over ImplA.implMDA *)
Lemma implMDA_tall_and : forall {rc : runConstT} {A} RNG (c : Monad.M PStateA A) s
    (Q : A -> PStateA -> ExecF.footprint -> machine_state -> Prop) (P : A * PStateA -> Prop) ms,
  ImplA.implMDA RNG c s Q ms -> tall P (c s) ->
  ImplA.implMDA RNG c s (fun a s' RNG' ms' => Q a s' RNG' ms' /\ P (a, s')) ms.
Proof.
  intros rc A RNG c s Q P ms H T. unfold ImplA.implMDA in *.
  eapply ITreeAU2.implF_mono; [eapply implF_tall; [exact H| exact T]|].
  intros [|[a s']] RNG' ms' HQ; cbn in *; [exact I | exact HQ].
Qed.

Section ArmBudA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** arm_stmtAx with [bud_pre] LAST, the post unchanged *)
  (** Orig/: the contract's inlined [arm_stmtAx] (its binders and premises word for word), then [bud_pre] *)
  Definition arm_stmtAxP (k : N) : Prop :=
    forall (F : actxA) (RNG : ExecF.footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA librep hp AI glob_shzA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc -> exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->   (* ArmStmtA r24 *)
      BudDef.bud_pre d ->
      ImplA.implMDA RNG (arm_actA RESV zstepD zkill_def zkill_inf zser_def zser_inf k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).

  Lemma arm_stmtAxP_of : forall k,
    arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k -> arm_stmtAxP k.
  Proof. intros k H. unfold arm_stmtAxP. intros. eapply H; eassumption. Qed.
End ArmBudA.
