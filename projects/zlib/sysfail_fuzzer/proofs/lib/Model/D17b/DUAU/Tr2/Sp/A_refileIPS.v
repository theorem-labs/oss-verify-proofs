(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateCarDef GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZtLawsA ZtSyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_refileIS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_hookStmt A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.    
Local Coercion OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.



Definition hput_syncA (d : DS) (id : Z) (h : gz_header) : DS :=
  if id =? 0 then d
  else let t1 := zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h) in
       sd_t d (zt_set_ibufs t1 (ib_update (zt_ibufs t1) id (ib_sync (ib_lookup (zt_ibufs t1) id) h))).

Section RefileIPS.
  Context {rc : runConstT}.
   
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

   
  Definition refile_infPA_stmt : Prop :=
    forall (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hd hd' : gz_header) (hn pv sp outp ocap hpp : Z)
           (nb : list (N * (aptrA * Z))),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
       
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
       
      rw_cells psegs m AddrAU.d_sc_out [C8 (Z_to_bv 64 outp)] -> 0 <= outp < 2^64 -> 0 <= ocap <= 16384 ->
       
      A_infwStmt.head_atA HA st hpp -> hd = hd_lookup (zt_heads (d_t d)) (is_head st) ->
       
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ A_infwStmt.infXA (bmapA (d_blocks d) LBL) HA pv st outp ocap hpp hd' a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       
      d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ->
      d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 ->
      d_alloc_n d' < 2^31 ->
      (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') -> List.NoDup (map fst nb) ->
      lbl_relA nb NL ->
       
      (exists jo : list byte, rw_cells psegs m' outp [CB (Z.to_nat ocap) jo]) ->
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
       
      srep_infA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv z' st' ->
      Permutation (map fst nb ++ inf_blksA st) (inf_blksA st') ->
      LibRepA.CARS st' -> is_head st' = is_head st ->
       
      (hpp <> 0 -> A_infwStmt.hrepA m' HA (is_head st) hd' /\ ZtSyncA.bufs_keptA hd hd') ->
      MemInvAo LIB hp AI glob_shzA F RNG'
        (A_refileIS.refile_iA (hput_syncA d' (is_head st) hd') slot z' st' hn) s' m' c LA (NL ++ LBL) errv
      /\ presFA AI F (winVA F) m m'
      /\ dinv (A_refileIS.refile_iA (hput_syncA d' (is_head st) hd') slot z' st' hn)
      /\ LIBX m' (A_refileIS.refile_iA (hput_syncA d' (is_head st) hd') slot z' st' hn) (pws c) LA (NL ++ LBL) HA.
End RefileIPS.
