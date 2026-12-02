(* E24b E3, IbE3 (       ): the entry bridge [IbE3S.ib_e3_stmt] (       's           inflateBack_stmtU's premises with
               's        /        lines), from IbE3b.e3_ctx (the walk's context) and IbE3c.e3_mem (the state's arrays
   read from memory, ib_start_ok, ib_callmem). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack InfBackArrs1 InfBackStart.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiBackStmtDU ZiBackRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require IbCtx6 IbEntry2 IbE3S IbE3b IbE3c.
Import ListNotations.
Open Scope Z_scope.

Section E3.
  Context {rc : runConstT}.

  Theorem ib_e3 : IbE3S.ib_e3_stmt.
  Proof.
    unfold IbE3S.ib_e3_stmt.
    intros st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
           BR GA LBin RH RE RA MI ST AL LS SA A47 SPm TP RAm FR0 PV0 PVm PV64 SPV PVA ZS NULL NB N1 NIN BL BF IN31
           IC31 WC W0 W64 WB Ws Wl Wbytes Wn Sn CC CP0 CPm CP64 SPC CPA ICOK INB INP0 INP64 K1 K2 K3 CALLS DZC DZW DCW
           DFB DIN DNIN E0 N0 UR.
    cbv zeta. split.
    - exact (IbE3b.e3_ctx st LB L m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo ab pv S w cp inp nin ist in_null bytes ic
               GA LBin RH AL LS SA A47 SPm RAm PV0 PVm SPV PVA NULL NB (fun H => proj1 (proj2 (NIN H))) IN31 IC31 W0 WB
               CP0 CPm SPC CPA INP0 DZC DZW DCW DFB DIN DNIN K1 K2 K3 E0 N0).
    - exact (IbE3c.e3_mem st LB L m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
               BR LBin RH MI UR ST AL LS SPV ZS NULL NB N1 NIN BF IN31 IC31 WC WB Ws Wl Wbytes Wn Sn CC SPC ICOK INB
               CALLS).
  Qed.
End E3.
