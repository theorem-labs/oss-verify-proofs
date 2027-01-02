(*                         (api r2          ASAN+UBSAN, lps         ;                     , for                     ):
   D17b/DUAU/Tr2/ArmBudA.v (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA) = the budget lift of the AU INLINED
   arm,    's ArmBud over            's D17b/DUAU/Tr2/ArmStmtA.v (arm_stmtA k, arm_stmtAxB k).
   RETARGET r1. Sources: the 11-15 ASan+UBSan texts D17b/Both/DslSpec/ArmBudA.v (implF_tall, implMDA_tall_and: kept, same names
   and proofs, Both paths -> DUAU/Tr2) and ArmBudA2.v (bud_keepA, blk_keepA: kept, same names and bodies; the 11-15 lifts
   arm_stmtAxB_ofP / _of / _of0 were over the out-of-line dsl_step contract, so they are replaced below), the 11-15
   D17b/Both/D6A/ImplAKit.v l.81 implMDA_mono (restated under its name, RULING      ImplAKit has no DUAU port yet), and the plain
   r2                           (         ; tall_mbind / tall_mret restated as there,    ) for the r2 form: the inlined arm's
   model program is [bindD (dtD_step TGTA k) (fun r => accountD (Z.of_N k) r)] (the accounting tail inside the arm), so the
   budget fact of the step is carried across accountD, which changes neither d_h nor d_steps (account_funA_h_steps).
   No image value occurs in this file.
   r1 (          , over ArmStmtA         ,                    /       ): arm_stmtA and arm_stmtAxB gained two premises right
   after actx_okA F (ac_s1 F = ac_sp F; ac_s1 F + 536 <= ABase.al_top (ac_L F)); the lift's intro pattern names them
   (ES1, ETOP). Nothing else differs from r0 de8476ca.
   r2 (          ,                   , statements approved       ): NEW arm_stmtAxT (arm_stmtAxB without bud_pre / bud_post)
   and its lifts arm_stmtAxB_ofT / arm_stmtAxB_ofT0. r1's lemmas unchanged (bb71374e). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BlkDef BlkLift DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** the footprint run carries a fact about every leaf (Keeps.impl_tall over ITreeAU2.implF) (11-15 ArmBudA.v, verbatim) *)
Lemma implF_tall : forall segs at_node fstep {R} RNG (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.itree OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Nodes.node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.Exc.exc R)) (P : R -> Prop)
    (Q : R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms,
  @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Nodes.node segs at_node fstep (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.Exc.exc R) RNG t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.epostF Q) ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Keeps.tall P t ->
  @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Nodes.node segs at_node fstep (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.Exc.exc R) RNG t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.epostF (fun r RNG' ms' => Q r RNG' ms' /\ P r)) ms.
Proof.
  intros segs at_node fstep R RNG t. revert RNG. induction t as [[|r]|n k IH]; intros RNG P Q ms H HP; cbn in *.
  - exact H.
  - eapply ExecF.evtF_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' FS. apply IH; [apply Hk; exact FS| apply HP].
Qed.

(** BudLift.implM_tall_and over ImplA.implMDA (11-15 ArmBudA.v, verbatim) *)
Lemma implMDA_tall_and : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s
    (Q : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) (P : A * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> Prop) ms,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Keeps.tall P (c s) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s (fun a s' RNG' ms' => Q a s' RNG' ms' /\ P (a, s')) ms.
Proof.
  intros rc A RNG c s Q P ms H T. unfold ImplA.implMDA in *.
  eapply ITreeAU2.implF_mono; [eapply implF_tall; [exact H| exact T]|].
  intros [|[a s']] RNG' ms' HQ; cbn in *; [exact I | exact HQ].
Qed.

(** 11-15 D17b/Both/D6A/ImplAKit.v l.81, restated under its name (   ) *)
Lemma implMDA_mono : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} {A} RNG (ma : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
    (Q Q' : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG ma s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG ma s Q' ms.
Proof.
  intros rc A RNG ma s Q Q' ms H HQ. unfold ImplA.implMDA in *. eapply ITreeAU2.implF_epost_mono; [exact H|]. intros [a s'] RNG' ms'; cbn; auto.
Qed.

(** (11-15 DslSpec/DriverDFacts.v:90 and :94, restated by     as in ArmBud_r2.v) *)
Lemma tall_mbind : forall {St A B} (m : Monad.M St A) (f : A -> Monad.M St B) (P : A * St -> Prop) (Q : B * St -> Prop) s,
  tall P (m s) -> (forall a s', P (a, s') -> tall Q (f a s')) -> tall Q (Monad.mbind m f s).
Proof. intros St A B m f P Q s Hm Hf. unfold Monad.mbind. eapply tall_ebind; [exact Hm|]. intros [a s'] H. apply Hf. exact H. Qed.

Lemma tall_mret : forall {St A} (a : A) (Q : A * St -> Prop) (s : St), Q (a, s) -> tall Q (Monad.mret a s).
Proof. intros St A a Q s H. exact H. Qed.

(** the accounting block of the inlined arm is ASpPure's account_funA (DslRunD.accountD's body over the ASan D-state) *)
Lemma accountD_eqA : forall opn r,
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD opn r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA opn r).
Proof. intros opn r. reflexivity. Qed.

(** the accounting changes neither the slots nor d_steps (ArmBud_r2.account_fun_h_steps over account_funA) *)
Lemma account_funA_h_steps : forall opn rc0 (d : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA opn rc0 d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA opn rc0 d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d.
Proof.
  intros opn rc0 d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA.
  destruct (norm_rc rc0 =? DSL_OK); [| destruct (norm_rc rc0 =? DSL_LIBERR)]; split; reflexivity.
Qed.

Section ArmBudA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** BudLift.bud_keep over the ASan target: from any budget B >= BUD_F, the arm's model run ends within B + BUD_W
      (11-15 ArmBudA2.v, verbatim) *)
  Definition bud_keepA (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (B : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.BUD_F <= B -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> PS d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.dbud B d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Keeps.tall (fun p : (Z * DS) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.dbud (B + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.BUD_W) (snd (fst p))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step TGT k d s).

  (** BlkLift.blk_keep over the ASan target: the arm's model run keeps dblk (11-15 ArmBudA2.v, verbatim) *)
  Definition blk_keepA (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (B : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.BUD_F <= B -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> PS d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.dbud B d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Keeps.tall (fun p : (Z * DS) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk (snd (fst p))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step TGT k d s).

  #[local] Abbreviation ASTA := (arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA).
  #[local] Abbreviation ASTB := (arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA).

  (** the lift: the inlined arm's [arm_stmtA] proof plus the two model facts give the record's B form (the four extra
      premises of [arm_stmtAxB] are not needed by the arm; [bud_pre] gives the budget the model facts start from) *)
  Theorem arm_stmtAxB_of : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) -> ASTA k -> bud_keepA PS k -> blk_keepA PS k -> ASTB k.
  Proof.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtAxB.
    (* ArmStmtA f41febea: [ES1 : ac_s1 F = ac_sp F] and [ETOP : ac_s1 F + 536 <= al_top (ac_L F)] after actx_okA *)
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
      AOK ES1 ETOP FP MI PSL PSC DI AR RV NOK NLE NSK NB Egp Etp Es6 Es4 FC XK SM2 TRR BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implMDA_mono.
    - eapply (implMDA_tall_and RNG _ _ _
                (fun p : (unit * DS) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA =>
                   dbud (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + (* the budget and dblk across the step, then across its accounting *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD. eapply tall_mbind.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkLift.tall_and2.
          -- apply (BKk d s (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F));
               [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F RNG d s m MI)| exact BP].
          -- apply (BKKk d s (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F));
               [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F RNG d s m MI)| exact BP| exact KP].
        * intros [r d1] st1 [H1 K1]. cbn [fst snd] in H1, K1 |- *. rewrite accountD_eqA.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
          apply tall_mret. cbn [fst snd].
          split; [eapply dbud_eqh; [exact H1| exact (proj1 (account_funA_h_steps _ _ _))]
                 | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk_eqh _ _ K1 (proj1 (account_funA_h_steps _ _ _)))].
    - intros [u d'] s' RNG' ms' [[FK PO] [BD KD]]. split; [exact FK|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      unfold arm_postA in PO.
      destruct PO as (ra' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s3' & s4' & s6' & s9'
                      & t3' & t4' & t5' & t6' & FR' & fc' & m' & _ & _ & _ & _ & _ & _ & FL).
      destruct FL as (rc1 & d4 & _ & _ & AF & ->).
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
      rewrite (proj2 (account_funA_h_steps _ _ _)). pose proof (af_steps _ _ AF) as ES. lia.
  Qed.

  (** the arms whose budget needs no per-stream fact *)
  (* ------------------------------------------------------------------ *)
  (** ** r2 (                   / approved       ): [arm_stmtAxT] = [arm_stmtAxB] WITHOUT bud_pre / bud_post: its premises
      word for word and in its order (exit_kitA, the class-2 slot, target_run's frame record LAST), and arm_stmtA's post. The
      lift [arm_stmtAxB_ofT] is arm_stmtAxB_of's, with the three extra premises passed through; arms whose walk needs them
      (         's arm 2: the serializer / call sites) prove arm_stmtAxT and lift, instead of copying the lift (   ). *)
  (* ------------------------------------------------------------------ *)
  Definition arm_stmtAxT (k : N) : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_s1 F = ac_sp F ->
      ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      fpA F RNG -> MemInvA librep hp AI glob_shzA F RNG d s m -> pslotsA F m -> pscratchA F m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> arm_roomA d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
      s6 = wz (Z.of_N k) -> s4 = wz (V_A F + 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_sp F) (bv_unsigned s0) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step TGT k)
                   (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N k) r) d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k d m gp tp s0 r s' RNG' ms')
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** the lift from the record form without the budget (arm_stmtAxB_of's proof, the extra premises passed through) *)
  Theorem arm_stmtAxB_ofT : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) -> arm_stmtAxT k -> bud_keepA PS k -> blk_keepA PS k -> ASTB k.
  Proof.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtAxB.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
      AOK ES1 ETOP FP MI PSL PSC DI AR RV NOK NLE NSK NB Egp Etp Es6 Es4 FC XK SM2 TRR BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implMDA_mono.
    - eapply (implMDA_tall_and RNG _ _ _
                (fun p : (unit * DS) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA =>
                   dbud (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD. eapply tall_mbind.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkLift.tall_and2.
          -- apply (BKk d s (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F));
               [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F RNG d s m MI)| exact BP].
          -- apply (BKKk d s (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F));
               [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F RNG d s m MI)| exact BP| exact KP].
        * intros [r d1] st1 [H1 K1]. cbn [fst snd] in H1, K1 |- *. rewrite accountD_eqA.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
          apply tall_mret. cbn [fst snd].
          split; [eapply dbud_eqh; [exact H1| exact (proj1 (account_funA_h_steps _ _ _))]
                 | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk_eqh _ _ K1 (proj1 (account_funA_h_steps _ _ _)))].
    - intros [u d'] s' RNG' ms' [[FK PO] [BD KD]]. split; [exact FK|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      unfold arm_postA in PO.
      destruct PO as (ra' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s3' & s4' & s6' & s9'
                      & t3' & t4' & t5' & t6' & FR' & fc' & m' & _ & _ & _ & _ & _ & _ & FL).
      destruct FL as (rc1 & d4 & _ & _ & AF & ->).
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
      rewrite (proj2 (account_funA_h_steps _ _ _)). pose proof (af_steps _ _ AF) as ES. lia.
  Qed.

  (** the arms whose budget needs no per-stream fact *)
  Theorem arm_stmtAxB_ofT0 : forall k, bud_keepA (fun _ => True) k -> blk_keepA (fun _ => True) k -> arm_stmtAxT k -> ASTB k.
  Proof. intros k BKk BKKk AX. exact (arm_stmtAxB_ofT (fun _ => True) k (fun _ _ _ _ _ _ => I) AX BKk BKKk). Qed.

  Theorem arm_stmtAxB_of0 : forall k, bud_keepA (fun _ => True) k -> blk_keepA (fun _ => True) k -> ASTA k -> ASTB k.
  Proof. intros k BKk BKKk AX. exact (arm_stmtAxB_of (fun _ => True) k (fun _ _ _ _ _ _ => I) AX BKk BKKk). Qed.
End ArmBudA.
