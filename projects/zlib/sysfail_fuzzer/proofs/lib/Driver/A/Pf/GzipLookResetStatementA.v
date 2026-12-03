(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateCarDef InflateSync InflateCarReq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_irStmtS A_ir2StmtS A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
Local Notation wz z := (Z_to_bv 64 z).

Section Reset.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
Variable RESV : list (Z * Z).
  Definition irw_post_curA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z) (lo pv : Z)
      (ist : inflate_state) (z : zstrm) (m : mem) (sT : inflate_state) (S : Z)
      (r : (inflate_state * zstrm * Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk L RNG RNG' /\    
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc'
       
      /\ d' = sd_blocks d (LibRepA.bremsA (ir2_frA ist ist') (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s')
           (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) m'
      /\ psa_so s' = psa_so s
      /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d'
       
      /\ mem_inv psegsAS m' /\ RtCellsA.rt_cellsA m' /\ stk psegsAS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAS m' (bv_unsigned sp) IR_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI
              (map to_ablock (LB ++ LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL) ++ FK) (bv_unsigned sp) a ->
            ~ (LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
            m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None))
       
      /\ -2^31 <= rcv < 2^31
      /\ Permutation (LibRepA.inf_blksA ist) (ir2_frA ist ist' ++ LibRepA.inf_blksA ist')
       
      /\ (exists (st3 : inflate_state) (W3 h3 : Z),
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi.ZiSeqR.SEQr ist' st3
            /\ ZiRepA.srep_infA_at_hz (ZRepA.hka_za GzRepsCA.HKA_ZC) (ZRepA.hka_zf GzRepsCA.HKA_ZC) (ZRepA.hka_hdr GzRepsCA.HKA_ZC) m'
                 (LibRepA.bmapA (d_blocks d') (LibRepA.lremsA (ir2_frA ist ist') (d_blocks d) LBL)) HA pv z' st3 S W3 h3
            /\ is_check st3 = is_check sT)
      /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') /\ (rcv = Z_OK -> is_head ist' = 0) /\ (rcv <> Z_OK -> ist' = ist)
      /\ InflateCarReq.CARq ist'
       
      /\ (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 64 -> m' (wa x) = m (wa x))
      /\ munch (strm_ivlsIA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.bmapA (d_blocks d) LBL) pv ist ++ [(lo,bv_unsigned sp)]) m m' /\ wmono psegsAS m m'.
  Definition inflateReset_stmtA_cur : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv : Z) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo IR_STACK_A ->
      is_wbits ist = is_reqbits ist ->
      ZiSeqR.SEQr ist s' ->
      ZiRepA.srep_infA_at_hz (ZRepA.hka_za GzRepsCA.HKA_ZC) (ZRepA.hka_zf GzRepsCA.HKA_ZC) (ZRepA.hka_hdr GzRepsCA.HKA_ZC) m
        (LibRepA.bmapA (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist ->
      InflateCarReq.CARw ist ->
      (exists b, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) s
        (irw_post_curA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist z m s' S)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_irStmtS.A_IR) fc None m (seg_rom psegsAS)).
End Reset.
