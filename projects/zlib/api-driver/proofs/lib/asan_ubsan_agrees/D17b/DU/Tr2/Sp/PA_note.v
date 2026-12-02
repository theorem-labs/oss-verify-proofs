(*                   (api r2          UBSAN pin         , lps         ):                         , the UBSan (DU) twin (   ) of
         's D17b/DP/Tr2/Sp/PA_note.v (md5         ). Changes: names only, D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg, and
   DP's Sp/PSpPres -> DU's Sp/USpPres (built in w2; the same 10 names). Frame-free lemmas over D17b/DU/Tr2. *)
(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/PA_note.v = w2 D17b/DP/Sp/PA_note.v (md5         ) retargeted
   to the r2 vocabulary (    path, same names). Changes: imports only (Sp/PSpFrame, D17b/DslSpec/ArmStmtP and the Sp helpers ->
   Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/Sp/{P_aflag, P_vnote, PA_fr_lib, PA_lib, PA_minv, PA_model}). Frame-free lemmas. *)
(*                    (G2 ORIG_S, ORIGINAL PLAIN edition r0, bound helper): the frame-free model lemmas of the union
   twin          (vnote_rel, vnote_wf; lines 1-79 unchanged). Its frame-bound site noteW_A / noteA_post / note_siteP
   (the call from dsl_step's own frame, sp = SPF - 304) is DROPPED: in the original plain image dsl_step is inlined in
   target_run, so an arm's note is A_noteGO.note_siteG at sp = SPF with frame = []. PA_notemsg / PA_report take that
   site in their own Orig/ editions. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of A_note.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144).
   By hand after the script: the note call goes through P_vnote.P_dsl_note_spec (printf pieces instead of the rendered
   line, the plain build's vsnprintf contract DP/Pf vsnprintf_c_proof, no V mod 8 premise); the V cell record after a
   note is P_vnote's [vnote_vmc_f true l c (zlength l) em] (U_vnote's [vnote_vmc 1 c l em]); note_siteA renamed note_siteP. *)
(* [comment removed for export]




 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model.                  
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section ANote.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** [vm_rel] after a note: the D-state [vnote_d] vs the cell record [vnote_vmc_f] (P_vnote's form of U_vnote.vnote_vmc) *)
  Lemma vnote_rel : forall PAY CFG (d : DS) c (fold : bool) l,
    vm_rel hp PAY CFG d c ->
    vm_rel hp PAY CFG (vnote_d fold l d) (vnote_vmc_f fold l c (zlength l) (vnote_emitted c (zlength l))).
  Proof.
    intros PAY CFG d c fold l REL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    unfold vnote_d, vnote_vmc_f, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23.
    pose proof REL as RR. unfold vm_rel in RR |- *.
    destruct (d_terse d) eqn:TE; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRep.zb Z.eqb andb negb].
    - destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
    - destruct (Z.leb_spec (d_out_written d + zlength l) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength l) with false by (symmetry; apply Z.ltb_ge; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
      + replace (262144 <? d_out_written d + zlength l) with true by (symmetry; apply Z.ltb_lt; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
  Qed.

  Lemma vnote_wf : forall (d : DS) fold l, vm_wf d -> 0 <= zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> vm_wf (vnote_d fold l d).
  Proof.
    intros d fold l WF LL OBR. pose proof (fnv_fold_range l _ (vw_digest _ WF)) as FG.
    unfold vnote_d. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbn; rewrite ?TE; try assumption; try Lia.lia; destruct fold; cbn -[fnv_fold Z.add zlength]; try assumption; Lia.lia.
  Qed.
End ANote.
