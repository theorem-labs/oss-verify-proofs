(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_i1wA.v (       , md5                                 ) by               (comments only: the raw addresses masked) +             ; bundle claim                 Walked code inflateInit_: 4 instructions, the same in r2 and 11-15. No literal values. Imports my Zi/A_i2wA. *)
(*            (arm 14,          ): THE PROOF of A_i1wStmt.inflateInit_stmtA (       's statement), inflateInit_ on the
   dsl ASan image as ONE call of the model.
   zlib 1.4 (                 ; the 1.4 ASan image, inflateInit_ [a1115] .. [a1115]): inflateInit_ is four
   instructions, `mv a3,a2 ; mv a2,a1 ; li a1,15 ; j inflateInit2_` (zlib 1.4's inflateInit_ is
   `return inflateInit2_(strm, DEF_WBITS, version, stream_size)`; at 1.3.1 the compiler had inlined inflateInit2_,
   inflateReset2, inflateReset and inflateResetKeep into its own 112-byte frame). So the whole call is
   - the jump (A_iinitF.aiiA_jump_ok), then
   - inflateInit2_'s whole call at windowBits 15 (A_i2wA.inflateInit2_A), whose statement is this one with one more
     argument and one more premise, the free's trace when windowBits is refused: 15 is accepted
     (A_i2ModelA.ir2_okb DEF_WBITS = true), so that premise is vacuous.
   The 1.3.1 proof's three clause lemmas (A_i1wPostA.i1w_stkA / i1w_keepA / i1w_srepA) are not used any more. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ir2Stmt A_i2Stmt A_hookStmt A_iinitStmt A_iinitF A_i2ModelA A_i2wStmt A_i1wStmt A_i2wA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section I1wA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.

  Theorem inflateInit_A : A_i1wStmt.inflateInit_stmtA AI RESV.
  Proof.
    unfold A_i1wStmt.inflateInit_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc lo pv HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1 VER VSH ZSF
           PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS.
    (* windowBits 15 is accepted: the free's trace is never asked for; 15 is an int *)
    assert (UF15 : ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2Stmt.ir2_ok DEF_WBITS ->
                   In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Stmt.A_I2_RA_ZF]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)).
    { intros N. exfalso. apply N. apply A_i2ModelA.ir2_okb_iff. reflexivity. }
    assert (WB15 : - 2 ^ 31 <= DEF_WBITS < 2 ^ 31) by (change DEF_WBITS with 15; lia).
    (* the four instructions of inflateInit_ *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_iinitF.aiiA_jump_ok RNG FR fc _ m); [exact FIMG| exact MI|].
    apply evtF_done.
    (* inflateInit2_(strm, 15, version, 112) *)
    exact (A_i2wA.inflateInit2_A AI RESV MSETF L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv DEF_WBITS
             HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1 UF15 VER VSH ZSF
             PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS WB15).
  Qed.
End I1wA.
