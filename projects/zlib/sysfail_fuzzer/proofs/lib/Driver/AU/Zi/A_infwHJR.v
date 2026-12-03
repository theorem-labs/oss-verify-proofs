(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts Prog InflateIeq InflateHmBridge InflatePHead
  InflateInvApi InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).


Section infw_jrHA_sec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition infw_jrHA : Prop :=
    forall (L : alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap hp : Z)
           (inb : list Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (ist : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (hd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header) (junk : list byte)
           (sT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (S W : Z) (ans : option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z))),
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A ->
      bv_unsigned sp < 2^47 ->    
       
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->    
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv z ist ->
      pv mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) pv 112 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist lo sp ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_strm_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR ist ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA m pv inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) outp out_cap ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4 < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes [0; 0; 0; 0]) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= inp - 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) ->
      (inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.slice_okIA RNG m (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb ->
         ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a) ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m outp [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= outp ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG outp out_cap ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng outp out_cap ->    
      (0 < out_cap ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng outp out_cap /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) outp out_cap /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.slice_okIA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a
         /\ ~ (inp - 4 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) /\ (hp <> 0 -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.hfpA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist) hd a)
         /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb)
        /\ ~ (exists b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL b = Some blk
                            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk < outp < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_NO_FLUSH <= flush <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_TREES ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.head_atA HA ist hp -> (hp <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.hrepA m HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist) hd) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.hfitA hd) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist <> 0 -> forall r, In r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.head_rangesA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist, hd)) ->
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (fst r) (snd r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (fst r) (snd r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= fst r
           /\ (fst r + snd r <= lo \/ bv_unsigned sp <= fst r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.slice_okIA RNG m (fst r) (snd r)) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.ranges_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.head_rangesA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist, hd))) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist <> 0 -> forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.hfpA HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist) hd a ->
           ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a
           /\ ~ (inp - 4 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb)) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_LENFIX_A 2048 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_DISTFIX_A 128 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_ORDER_A 38 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__lbase 62 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__lext 62 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__dbase 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__dext 64 ->
      

      hp <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateIeq.SEQ ist sT ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode ist <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.SYNC ->    
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA) m
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv z sT S W hp ->
      snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 ans (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head sT 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z) flush) = None ->
      let pJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 ans (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head sT 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z) flush in
       
      let xH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.wpad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvApi.W1M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head sT 0)
                                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall_of_zcall (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z)))) hp, hd) in
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
                           (fc' : bv 32) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (sh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state),
           ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_rc (snd (fst pJ)))) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc'
            
           /\ AHEAPa L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) m'
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_EXT m' d
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (bv_unsigned sp)
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (bv_unsigned sp) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A
            
           /\ (forall a, 0 <= a < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK)
                   (bv_unsigned sp) a -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.infXA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv ist outp out_cap hp (snd (snd xH)) a ->
                 m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None))
            
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHmBridge.brel (sh, snd (fst pJ)) (fst (fst pJ), snd (fst pJ))
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length sh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (fst (snd xH)))
            
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA)
                m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_strm (snd (fst pJ))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head sh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head sT)) S W hp
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA m' pv (inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_consumed (snd (fst pJ))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_consumed (snd (fst pJ)))
                (outp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output (snd (fst pJ)))) (out_cap - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output (snd (fst pJ))))
           /\ (exists junk', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' outp
                 [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output (snd (fst pJ)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output (snd (fst pJ))));
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (out_cap - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output (snd (fst pJ))))) junk'])
           /\ -4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_consumed (snd (fst pJ)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output (snd (fst pJ))) <= out_cap
           /\ -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_rc (snd (fst pJ)) < 2^31 /\ Forall (fun b => 0 <= b < 256) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output (snd (fst pJ)))
            
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.hrepA m' HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist) (snd (snd xH)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi.ZiHdKept.hrel hd (snd (snd xH)))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.A_INFLATE) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
End infw_jrHA_sec.
