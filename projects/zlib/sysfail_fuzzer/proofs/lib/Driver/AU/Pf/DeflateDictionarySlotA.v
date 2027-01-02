(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation memA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
Local Notation rw_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells.
Local Notation ab3_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr.
Local Notation ab3_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size.
Local Notation bmapA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA.
Local Notation bremsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA.
Local Notation lremsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA.
Local Notation lbl_relA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA.
Local Notation def_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA.
Local Notation inf_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA.
Local Notation slots_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA.
Local Notation keepsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA.
Local Notation with_shadowA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.with_shadowA.
Local Notation statics_rngA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA.
Local Notation ihdr_rangeA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA.
Local Notation fp_strmA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA.
Local Notation fp_blksA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA.
Local Notation lib_arenaA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA.
Local Notation in_ablk3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3.
Local Notation ztinvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv.
Local Notation dsk_blkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk.
Local Notation K_DEFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF.
Local Notation K_INFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF.
Local Notation SC_WINA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN.
Section LibLawsSlotOpenA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : memA -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable srep_defA : memA -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
   
  Definition heap_atA (m : memA) (LA LBL : list ablk3) : Prop :=
    exists L RNG st (LB : list ablk3) FK,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st
        (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LA ++ LBL) ++ FK) m.
  Definition slot : Prop :=
   forall (m : memA) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    heap_atA m LA LBL ->
    exists HA : Z -> option Z,
      srep_defA m (bmapA (d_blocks d) LBL) HA (nthN i ps 0) z ds
      /\ forall (m' : memA) (d' : DS) LBL' z' ds' s' e' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEFA; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_t d' = zt_set_errno (zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
        incl F (def_blksA ds) ->
        d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL ->
        lbl_relA nb NL ->
        NoDup (map fst (d_blocks d)) -> NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> ztinvA d' ->
        srep_defA m' (bmapA (d_blocks d') LBL') HA (nthN i ps 0) z' ds' ->
        keepsA m m' (fun a => with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x
                                                    \/ (in_ablk3 (lib_arenaA LA) x /\ ~ fp_strmA (nthN i ps 0) x)) a
                              \/ (statics_rngA a \/ ihdr_rangeA a)) ->
        (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (def_blksA ds') x) a ->
           ~ with_shadowA (fun x => in_ablk3 (lremsA (def_blksA ds) (d_blocks d) LBL) x) a
           /\ ~ with_shadowA (fun x => in_ablk3 (lib_arenaA LA) x) a /\ ~ (statics_rngA a \/ ihdr_rangeA a)) ->
        librep m' d' ps LA LBL'.
End LibLawsSlotOpenA.
