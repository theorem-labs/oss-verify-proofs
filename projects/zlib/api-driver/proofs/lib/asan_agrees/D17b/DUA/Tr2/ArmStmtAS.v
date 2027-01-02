(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): THE CONTRACT's FORM WITH s0 PLACED: a NEW,
   SMALL text beside Orig/DslSpec/ArmStmtA (r3         , which it Requires and does not change). RULING PENDING
   (          ): it answers       's misfit 4 of the pilot top (arm 12), the board's line of        (B).
   THE MISFIT. [ArmStmtA.arm_stmtAxT] gives target_run's frame record at the arm's ENTRY memory
   ([trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0)]) and says nothing of where the record's two words (at s0 - 16)
   lie: s0 is a free word of the statement. An arm whose inlined dsl_zalloc malloc comes AFTER a store of its own
   (12 and 23; the owners of 3, 8, 14, 18, 27 check theirs) must carry the record to the malloc site, and cannot:
   the record could lie under the out slot it writes.
   THE CURE, in the contract's own pattern (its r8 arm_stmtAx, its r21 arm_stmtAxT: ONE more premise, LAST, as a NEW
   definition with a lift):
     [arm_stmtAxTS k] = arm_stmtAxT k with the premise [ac_sp F <= bv_unsigned s0] after trrec_okA:
     target_run's frame pointer is at or above the top of its real frame. Then the record's words lie at or above
     ac_sp F - 16: in the frame's last two saved words or above the frame, which an arm's sites keep (the frame cells
     [fsv]; presFA); the carrier is ASpKitS.trrec_keepA.
     [arm_stmtAxTS_of]: every proof of arm_stmtAxT k is one of arm_stmtAxTS k.
   THE SPINE SUPPLIES THE PREMISE at the one place an arm is entered (the dispatch): s0 = SPE there, and the
   fragments' context has ac_sp F = ac_s1 F + 704, ac_s1 F = tr_s1 SPE and SPE - 720 <= tr_s1 SPE <= SPE - 704
   (the original's prologue: s0 := the entry sp; sp := (sp - 704) & -32).
   WHY A TEXT OF ITS OWN AND NOT ArmStmtA r4: nothing built over ArmStmtA r3 has to be rebuilt; the machine record
   (mine) asks arm_stmtAxTS; an arm that needs the bound states its top as [arm_stmtAxTS k], every other arm keeps
   its form and is lifted. If the ruling prefers the lines inside ArmStmtA, they move there word for word.
   Statements only (and the one-line lift). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslMonad DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section ArmStmtAS.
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
  Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.

  (** [ArmStmtA.arm_stmtAxT] with ONE more premise, LAST: [ac_sp F <= bv_unsigned s0] *)
  Definition arm_stmtAxTS (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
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
      ImplA.implMDA RNG (arm_actA RESV zstepD zkill_def zkill_inf zser_def zser_inf k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).

  Lemma arm_stmtAxTS_of : forall k,
    arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k -> arm_stmtAxTS k.
  Proof. intros k H. unfold arm_stmtAxTS. intros. eapply H; eassumption. Qed.
End ArmStmtAS.
