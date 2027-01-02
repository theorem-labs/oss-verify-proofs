(*                              r2 SITE STATEMENT stage_siteP_stmt, UBSan (DU) twin (        R3,    ,    ,    ,    ;
   module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.stage_siteP_stmt_r2) of       's               
   stage_siteP_stmt_r2.v (11-15                                      (stage_siteP_stmt), :105 (stageP_post)).
   The text is       's word for word; only the vocabulary changes to the UBSan image (r2 dsl_step is inlined in the r2
   UBSan target_run, so the call has the plain shape): D17b/DU image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles,
   DU RDriver_iface),             {PSpFrame, ArmStmtP} (V = SPF + 504), the constants from the DU twin
                            (P_STAGE_BYTES = AddrU.f_stage_bytes, STAGE_DEPTHP = 96), dkeep from the DU twin
   D17b/DU/Tr2/Sp/PA_model (    path;             's        piece), mf from DslSpec/ArmKitP. Nothing stronger.
   r2 UBSan call sites (sp = SPF, a0 = SPF + 504 by [addi a0,sp,504] four words before each): target_run+0x630, +0xb64,
   +0xc0c, +0xdf0, +0xee8, +0x1338, +0x1494, +0x1840, +0x19d4.
   dsl.c fa6ddf48 l.562-584 is the model ZArmsD.stageD. STATEMENTS ONLY. Proof owner (   ):         *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model.   (* dkeep (11-15                         ): the DU twin (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import stage_consts_r2.   (* P_STAGE_BYTES, STAGE_DEPTHP, scr_cap *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section StageSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the site's post: back at ra, a0 = |inb|, callee-saved registers / sp / gp / tp / F kept; the relation re-packaged for
      the model's D-state [d'] over a V record with the same handles and arena head; the model's facts; the staged bytes at
      D; the footprint (V's cursor and rng words, the buffer, stage's bytes below sp) and presP *)
  Definition stageP_post (F : actxP) (d : DS) (c : vmc) (m : mem) (sp D cap : Z)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (st : PState)
      : list Z * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(inb, d') := r in
      exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem) (c' : vmc),
        ms' = MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz (zlength inb)) y11 y12 y13 y14 y15 y16 y17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m' (seg_rom psegs)
        /\ st' = st /\ MINVC F d' st m' c' /\ mv_h c' = mv_h c /\ mv_arena c' = mv_arena c
        /\ dkeep d d' /\ mf 0 d d' /\ dinv d'
        /\ zlength inb <= cap /\ Forall (fun b => 0 <= b < 256) inb /\ bytes_at psegs m' D (to_bytes inb)
        /\ munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176);
                  (D, D + cap); (sp - STAGE_DEPTHP, sp)] m m'
        /\ wmono psegs m m' /\ presP F (winVP F) m m'.

  (** THE STATEMENT: stage_bytes(V, D, cap_i, kind) from an arm whose call sp lies in [ac_lo F + STAGE_DEPTHP, ac_sp F]
      (r2 arms call it at sp = SPF), D = the pointer in the statics' cell of scratch buffer i, the relation packaged at m *)
  Definition stage_siteP_stmt : Prop :=
    forall F (d : DS) st m c (sp D : Z) (i : nat) (kind : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> MINVC F d st m c -> dinv d ->
    (i < 3)%nat -> rw_cells psegs m (PDSL_STATICS + 8 + 8 * Z.of_nat i) [C8 (Z_to_bv 64 D)] -> 0 <= D < 2^64 ->
    (kind = K_RAW \/ kind = K_ZBUF) ->
    ac_lo F + STAGE_DEPTHP <= sp -> sp <= ac_sp F -> sp mod 8 = 0 ->
    implM psegs (stageD (St:=PState) (ptr:=bptr) (scr_cap i) kind d) st
      (stageP_post F d c m sp D (Z.of_N (scr_cap i)) x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc st)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz D) (wz (Z.of_N (scr_cap i))) (wz kind) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_STAGE_BYTES) fc None m (seg_rom psegs)).
End StageSiteO.
