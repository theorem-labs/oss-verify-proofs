(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 Api14 InflateCarReq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_leafStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition ILEAF_STACK_A : Z := 16.

Definition zi_retLA (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (STK : Z) (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegsAUS)
    /\ frm0 fc'
    /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m'
    /\ stk psegsAUS m' lo (bv_unsigned sp) /\ stk_shz0 psegsAUS m' (bv_unsigned sp) STK
    /\ P m'.

Section PureStmt.
  Context {rc : runConstT}.

  Definition inflateMark_stmtA : Prop :=
    forall (RNG : footprint) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv : Z) (z : zstrm) (ist : inflate_state),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m L HA pv z ist -> A_irwStmt.zi_preA m lo sp ra fc ILEAF_STACK_A ->
      A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp ILEAF_STACK_A ->
      evtF psegsAUS RNG
        (fun ms' => -2^63 <= InflateApi2.inflateMark_m ist < 2^63
           /\ zi_retLA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [] ILEAF_STACK_A m
                (InflateApi2.inflateMark_m ist) (fun m' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m' L HA pv z ist) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz A_leafStmt.A_IMK) fc None m (seg_rom psegsAUS)).

End PureStmt.
