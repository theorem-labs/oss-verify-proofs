(* seat P (           ; subagent of           , on loan to             ): r1 + the four lifts' `BKKEEP` premise; made
   by seat P on             's word of            (after          );       's later editions take it as their base.
   The base is       's frozen r1         ; the change is form A of the dsk_blk carrier: [arm_stmtAxTSB_of], [_of0],
   [_ofT] and [_ofX] take ONE more premise, [ArmBudA2.blk_keepA PS k] (BKKEEP), last, and build bud_post's new
   conjunct BlkDef.dblk from it; [arm_stmtAxTSB] itself, [_ofTB] and [_ofB] are r1's, untouched.       's header
   follows. *)
(* r1 (          ,             's word on       's note -2313 and my item (2) of note -2343): [arm_stmtAxTSB] HAS ONE
   MORE PREMISE, between the bound on s0 and the budget: the four shadow bytes of target_run's fake-frame header
   are mapped, `wr_at psegs m (shadow_of (ac_fr F)) 4`. Arm 1 needs it (the 64-aligned shadow window of its local
   dlen.i at ac_fr F + 32 starts at the header); the spine has it at every arrival at the dispatch (ASpInv.fkprivA's
   7th conjunct, inside sprivXA; A_fr_FL hands it over). Every lift below drops it, so no other arm's top changes;
   a top that states it (arm 1's) lifts by the same one line, `intros; eapply H; eassumption`.
   NOTHING ELSE DIFFERS FROM r0 ad68954c (one name more in [arm_stmtAxTSB_of]'s intros). *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): THE ONE FORM THE SPINE ASKS OF EVERY ARM:
   a NEW, SMALL text beside Orig/DslSpec/ArmBudA2 (      's owner edition           Required, not changed) and
   Orig/DslSpec/ArmStmtAS (mine, r0           Required, not changed). RULING PENDING (          ), with ArmStmtAS.
   WHY. The spine enters an arm at ONE place (the dispatch, fragment FL). There it holds all of: target_run's frame
   record ([trrec_okA]), the bound [ac_sp F <= bv_unsigned s0] (s0 = SPE; ASpKitF.spctx_s0_topA) and the budget
   ([bud_pre]). The laid texts ask the arms in three forms (B for most, TB for 2 and 22, and since ArmStmtAS the S
   form for the arms whose inlined malloc comes after a store). One form with EVERY premise serves all 28:
     [arm_stmtAxTSB k] = ArmBudA2.arm_stmtAxTB k with the premise [ac_sp F <= bv_unsigned s0] between trrec_okA and
     bud_pre (so: ArmStmtAS.arm_stmtAxTS's premises, then [bud_pre d] LAST; the post is ArmBudA2's: fpk, arm_postA,
     bud_post of the accounted state).
   THE LIFTS: an arm's top in ANY of the standing forms gives it, with no arm proof changed:
     [arm_stmtAxTSB_ofTB]  from ArmBudA2.arm_stmtAxTB k   (one premise dropped)
     [arm_stmtAxTSB_ofB]   from ArmBudA2.arm_stmtAxB k    (two premises dropped)
     [arm_stmtAxTSB_of]    from ArmStmtAS.arm_stmtAxTS k and ArmBudA2.bud_keepA PS k (ArmBudA2.arm_stmtAxTB_of's
                           proof with the bound passed through)
     [arm_stmtAxTSB_of0]   the same with no per-stream fact
     [arm_stmtAxTSB_ofT] / [arm_stmtAxTSB_ofX]   from the contract's arm_stmtAxT k / arm_stmtAx k and bud_keepA.
   Statements and lifts only: no machine walk. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslMonad DslPrimD DslRunD DriverDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA ArmBudA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section ArmBudAS.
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
  #[local] Abbreviation ACT := (arm_actA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation BKEEP := (ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  (* seat P (form A of the dsk_blk carrier; see this text's first comment): the second keep, the arm's
     MODEL program keeps BlkDef.dblk (ArmBudA2.blk_keepA,       's form-A edition         ) *)
  #[local] Abbreviation BKKEEP := (ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** ArmBudA2.arm_stmtAxTB with ONE more premise, [ac_sp F <= bv_unsigned s0], after the frame record *)
  Definition arm_stmtAxTSB (k : N) : Prop :=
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
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) ->
      ac_sp F <= bv_unsigned s0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs m (shadow_of (ac_fr F)) 4 ->   (* r1: arm 1's premise *)
      bud_pre d ->
      ImplA.implMDA RNG (ACT k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m gp tp s0 r s' RNG' ms'
                                  /\ bud_post (snd r))
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).

  (** from       's TB form: the bound is dropped *)
  Lemma arm_stmtAxTSB_ofTB : forall k,
    ArmBudA2.arm_stmtAxTB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    arm_stmtAxTSB k.
  Proof. intros k H. unfold arm_stmtAxTSB. intros. eapply H; eassumption. Qed.

  (** from       's B form: the frame record and the bound are dropped *)
  Lemma arm_stmtAxTSB_ofB : forall k,
    ArmBudA2.arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    arm_stmtAxTSB k.
  Proof. intros k H. unfold arm_stmtAxTSB. intros. eapply H; eassumption. Qed.

  (** from the S form and the model's budget fact (ArmBudA2.arm_stmtAxTB_of's proof, the bound passed through) *)
  Theorem arm_stmtAxTSB_of : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) ->
    ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP PS k ->
    BKKEEP PS k ->
    arm_stmtAxTSB k.
  Proof.
    intros PS k MPS AT BKk BKKk. unfold arm_stmtAxTSB.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
      AOK ESP FP MI FSZ AFR AFK DI AR NOK NLE NSK NB RV Egp Etp Es5 FC XK SM2 TRR TOP HSW BPRE.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    - eapply (ArmBudA.implMDA_tall_and RNG _ s _
                (fun p : (unit * DS) * PStateA => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AT; eassumption.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.BlkLift.tall_and2.
        * eapply ArmBudA2.bud_keepA_act; [exact BKk| exact DI| exact (MPS F RNG d s m MI)| exact BPRE].
        * eapply ArmBudA2.blk_keepA_act; [exact BKKk| exact DI| exact (MPS F RNG d s m MI)| exact BPRE].
    - intros [u d'] s' RNG' ms' [[FL PO] [BD KD]]. split; [exact FL|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      eapply ArmBudA2.bud_post_of_fl; [eapply ArmBudA2.arm_postA_fl; exact PO| exact BD| exact KD].
  Qed.

  Theorem arm_stmtAxTSB_of0 : forall k,
    ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP (fun _ => True) k -> BKKEEP (fun _ => True) k -> arm_stmtAxTSB k.
  Proof. intros k AT BKk BKKk. exact (arm_stmtAxTSB_of (fun _ => True) k (fun _ _ _ _ _ _ => I) AT BKk BKKk). Qed.

  (** from the contract's own two forms *)
  Theorem arm_stmtAxTSB_ofT : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) ->
    arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP PS k ->
    BKKEEP PS k ->
    arm_stmtAxTSB k.
  Proof.
    intros PS k MPS AT BKk BKKk. apply (arm_stmtAxTSB_of PS k MPS); [|exact BKk|exact BKKk].
    exact (ArmStmtAS.arm_stmtAxTS_of RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k AT).
  Qed.

  Theorem arm_stmtAxTSB_ofX : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) ->
    arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP PS k ->
    BKKEEP PS k ->
    arm_stmtAxTSB k.
  Proof.
    intros PS k MPS AX BKk BKKk. apply arm_stmtAxTSB_ofB.
    exact (ArmBudA2.arm_stmtAxB_of RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA
             PS k MPS AX BKk BKKk).
  Qed.
End ArmBudAS.
