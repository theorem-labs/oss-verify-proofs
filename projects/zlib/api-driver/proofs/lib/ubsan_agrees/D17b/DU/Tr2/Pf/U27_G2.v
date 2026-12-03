(*                       arm 27 (mutate) on r2 UBSAN, glue part 2: the arm's post from the op's post (11-15 plain
   D17b/DP/Sp/P_fr_mut4.v mutate_okP l.847 and P_fr_mut.v mut_acct l.258, w2 source), with the r2 UBSan join: the op ends at
   target_run+0x2928 (AtJoin = the du site acct_post_t3788_r2's goal), and the hget scan bridge (the UBSan dsl_hget scan of
   D17b/DU/Tr2/Sp/H_hget vs the kit's mscan of D17b/DU/Tr2/Sp/P_mut_lib). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hget P_mut_lib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the UBSan dsl_hget scan (from start byte b,       i) = the kit's mscan, on a 16-slot table *)
Lemma hget_scan_mscan : forall c i b kind hs, length hs = 16%nat -> 0 <= b -> 0 <= i ->
  hget_scan hs (b + i) c kind = match mscan c i b kind hs with None => None | Some s => Some (nth (Z.to_nat s) hs hzero) end.
Proof.
  induction c as [|c IH]; intros i b kind hs L B I0; cbn [hget_scan mscan]; [reflexivity|].
  pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)) as MR.
  destruct (nth_error hs (Z.to_nat ((b + i) mod 16))) as [[[k p] n]|] eqn:E; [| apply nth_error_None in E; lia].
  erewrite (nth_error_nth hs (Z.to_nat ((b + i) mod 16))) by exact E. unfold hkd. cbn [fst].
  destruct (k =? kind) eqn:K.
  - erewrite (nth_error_nth hs (Z.to_nat ((b + i) mod 16))) by exact E. reflexivity.
  - replace (b + i + 1) with (b + (i + 1)) by lia. apply IH; lia.
Qed.

Section G2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation OPMUT := (@op_mutateD PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf).

  (** the op's post: the machine at a state from which the arm's accounted post is reached (the du site's goal) *)
  Definition AtJoin (F : actxP) (d : DS) (m0 : mem) (r : Z * DS) (st' : PState) (ms' : machine_state) : Prop :=
    evt psegs (acct_goal librep hp F 27 d (snd r) m0 st' (fst r)) ms'.

  Lemma mut_acctU : forall F (d : DS) m0 rcv d4 st' ms',
    AtJoin F d m0 (rcv, d4) st' ms' ->
    implM psegs (accountD 27 rcv d4) st' (arm_postP librep hp F 27 d m0 (wz (ac_gp F)) (wz RATP)) ms'.
  Proof.
    intros F d m0 rcv d4 st' ms' AT. rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    unfold AtJoin, acct_goal in AT. cbn [fst snd] in AT. change (Z.of_N 27) with 27 in AT. exact AT.
  Qed.

  (** arm 27's statement from the op's walk to the join (11-15 mutate_okP) *)
  Lemma mut_topU :
    (forall (F : actxP) (d : DS) (s : PState) (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : mem),
       pactx_ok F -> MemInvP librep hp F d s m -> pscratch F m -> dinv d -> arm_room d ->
       d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 -> frm0 fc ->
       implM psegs (OPMUT d) s (AtJoin F d m)
         (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 27) s10 t3 t4 t5 t6)
             FR (wz (P_ARM_ENTRY 27)) fc None m (seg_rom psegs))) ->
    arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 27.
  Proof.
    intros OP. unfold arm_stmtP.
    intros F d s ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m AOK MI PSCR DINV ROOM NOK NLE NSK NB0 -> -> -> FRM.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 27%N d) with (OPMUT d).
    eapply implMD_bind.
    - change (Z_to_bv 64 (Z.of_N 27)) with (wz 27). eapply OP; eassumption.
    - intros rcv d4 st' ms' AT. change (Z.of_N 27) with 27. exact (mut_acctU F d m rcv d4 st' ms' AT).
  Qed.
End G2.
