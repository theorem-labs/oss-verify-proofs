(*                              THEME FILE LibRepCurInf_r2, UBSan (DU) TWIN (           ,    ,    ,    ,    ) of          's
                                   (md5 in                    ), from the 11-15 arm-20 proof D17b/DP/Sp/P_infpushO.v (Section
   Arm20O: SREP_INF_CUR l.994, SREP_INF_CUR_FRAME l.995-997, SREP_INF_CNT_P l.1008-1013). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurInf_r2. Proof owner:        (   ; at the concrete librepP).
   The text is the plain twin's word for word except the UBSan vocabulary: AddrU, DUImg, DU RMalloc* / StdioFiles /
   RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP} (V = SPF + 504), and zs_curwR / cur_ivlsR / zs_cntR from the published DU
   twin                                    (imported, not copied). r2 UBSan arm 20 (OP_INF_PUSH) sets all four cursors before
   inflate (target_run+0xf78 .. +0xf94), its note_counters CALL reads the four counter cells (target_run+0x101c; site
   du/note_counters_siteA_r2), and it clears all four after keep (target_run+0x10fc .. +0x1108). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section LibRepCurInf.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** SREP_INF_CUR at the relation: a K_INF slot's z_stream lies in the heap below ATOP and its four cursor cells are writable
      words *)
  Definition LibRepCur_inf4_cells_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= ATOP
      /\ exists ni ai no ao : word, zs_curwR m (nthN slot (pws c) 0) ni ai no ao.

  (** SREP_INF_CUR_FRAME at the relation: a write confined to the 24 cursor bytes of a K_INF slot's z_stream that leaves them
      writable words keeps the relation (same D-state, same V cell record) *)
  Definition LibRepCur_inf4_frame_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m m' : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state)
           (ni ai no ao : word),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      munch (cur_ivlsR (nthN slot (pws c) 0)) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      zs_curwR m' (nthN slot (pws c) 0) ni ai no ao ->
      MemInvPc librep hp F d st m' c.

  (** SREP_INF_CNT_P at the relation: a K_INF slot's stream shows the model stream's four counters *)
  Definition LibRepCur_inf_cnt_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) ->
      zs_cntR m (nthN slot (pws c) 0) z.
End LibRepCurInf.
