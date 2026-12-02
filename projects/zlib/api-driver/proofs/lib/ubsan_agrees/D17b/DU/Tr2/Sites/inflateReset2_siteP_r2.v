(*                              SITE inflateReset2_siteP_r2, UBSan (DU) TWIN (        R3, R7,    ,    ,    ,    ) of
                                          (         ,       ), from 11-15 D17b/DP/Sp/P_resetO2.v l.300-480 (the call through
   ZI_RESET2 : ZiStmt2DP.inflateReset2_stmtP srep_inf, ZiStmt2DP.v l.218-244, a Hypothesis of the whole 11-15 arm at
   P_resetOW.v l.89). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateReset2_siteP_r2 (   ,    ).
   Owner of the proof:        (     the owner of the plain site owns its DU twin).
   In the r2 UBSan pin dsl_step is INLINED in target_run (        UBSan section), so the UBSan arms call inflateReset2 at
   sp = SPF exactly as the plain arms do. The text is the plain twin's word for word except the image modules (AddrU, DUImg,
   DU RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_iface) and the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame,
   ArmStmtP} (V = SPF + 504).
   THE SITE: inflateReset2(s, wb) called from an inlined arm at sp = SPF (r2 UBSan arm 15: target_run+0x2820, ra
   target_run+0x2824) on the stream of a K_INF slot [slot] (a0 = the slot's address word as V holds it, a1 = wb, an int).
   Model: ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d = ((ist', z', rc), d1)
   (= the which = 1 branch of the r2 op model sites/ops/Op15_r2.v). The UBSan arm's dsl_hset (a CALL, sites/du/hset_siteA_r2.v)
   sets n := wb + 64 after a Z_OK.
   Use as a Section Hypothesis named inflateReset2_siteP_r2 : inflateReset2_siteP_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_INFLATERESET2_r2 : Z := AddrU.f_inflateReset2.
(** schedule ticks an allocating inflate call consumes at most (11-15 ZiStmt2DP.ZI2_TICKS, l.68) *)
Definition ZI2_TICKS_R2_r2 : Z := 2.

Section IReset2Site.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition inflateReset2_siteP_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (wb : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZI2_TICKS_R2_r2 < 2^31 ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      -2^31 <= wb < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegs (ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_fa ZHooksD.G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d1) := r in let '(ist', z', rcv) := res in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
             ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31
             /\ dinv d1 /\ mf 2 d d1
             /\ MemInvPc librep hp F
                  (sd_h d1 (set_nthN slot (d_h d1) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) st' m' c
             /\ presP F (winVP F) m m')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz wb) x12
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATERESET2_r2) fc None m (seg_rom psegs)).
End IReset2Site.
