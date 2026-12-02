(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateCarDef.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section RefileIS.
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

   
  Definition strm_XIA (L : N -> option ablk3) (pv : Z) (st : inflate_state) (a : Z) : Prop :=
    fp_strmA pv a \/ fp_blksA L (inf_blksA st) a.

   
  Definition refile_iA (d : DS) (slot : N) (z' : zstrm) (st' : inflate_state) (n : Z) : DS :=
    sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := n |}).

   
  Definition refile_infSA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp : Z),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
       
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
       
      ac_lo F <= sp -> sp <= ac_sp F ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       
      AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
       
      srep_infA m' (bmapA (d_blocks d) LBL) HA pv z' st' -> inf_blksA st' = inf_blksA st ->
      (LibRepA.CARS st -> LibRepA.CARS st') -> (is_head st' = 0 \/ is_head st' = is_head st) ->
      MemInvAo LIB hp AI glob_shzA F RNG (refile_iA d slot z' st' hn) s m' c LA LBL errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA d slot z' st' hn)
      /\ LIBX m' (refile_iA d slot z' st' hn) (pws c) LA LBL HA.

  

  Definition refile_infGA_stmt : Prop :=
    forall (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL NL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp : Z) (nb : list (N * (aptrA * Z))),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
       
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
       
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ (strm_XIA (bmapA (d_blocks d) LBL) pv st a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       
      d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ->
      d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 ->
      d_alloc_n d' < 2^31 ->
      (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') -> List.NoDup (map fst nb) ->
      lbl_relA nb NL ->
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
       
      srep_infA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv z' st' ->
      Permutation (map fst nb ++ inf_blksA st) (inf_blksA st') ->
      (LibRepA.CARS st -> LibRepA.CARS st') -> (is_head st' = 0 \/ is_head st' = is_head st) ->
      MemInvAo LIB hp AI glob_shzA F RNG' (refile_iA d' slot z' st' hn) s' m' c LA (NL ++ LBL) errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA d' slot z' st' hn)
      /\ LIBX m' (refile_iA d' slot z' st' hn) (pws c) LA (NL ++ LBL) HA.

  

  Definition refile_infFA_stmt : Prop :=
    forall (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp : Z) (fr : list N),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
       
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
       
      ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
           (LBa F LA (lremsA fr (d_blocks d) LBL)) sp a ->
         ~ strm_XIA (bmapA (d_blocks d) LBL) pv st a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       
      incl fr (inf_blksA st) ->
      AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (lremsA fr (d_blocks d) LBL)) m' -> psa_so s' = psa_so s ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_blocks d (bremsA fr (d_blocks d))) ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
       
      srep_infA m' (bmapA (bremsA fr (d_blocks d)) (lremsA fr (d_blocks d) LBL)) HA pv z' st' ->
      Permutation (inf_blksA st) (fr ++ inf_blksA st') ->
      (LibRepA.CARS st -> LibRepA.CARS st') -> (is_head st' = 0 \/ is_head st' = is_head st) ->
      MemInvAo LIB hp AI glob_shzA F RNG' (refile_iA (sd_blocks d (bremsA fr (d_blocks d))) slot z' st' hn) s' m' c LA
               (lremsA fr (d_blocks d) LBL) errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA (sd_blocks d (bremsA fr (d_blocks d))) slot z' st' hn)
      /\ LIBX m' (refile_iA (sd_blocks d (bremsA fr (d_blocks d))) slot z' st' hn) (pws c) LA (lremsA fr (d_blocks d) LBL) HA.

   
  Definition hdone_XA (hpd : Z) (a : Z) : Prop := hpd + 72 <= a < hpd + 76.

  

  Definition refile_infHA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (HA : Z -> option Z)
           (slot : N) (z z' : zstrm) (st st' : inflate_state) (hn pv sp hpd : Z) (dn : word),
      actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
       
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
      nthN slot (pws c) 0 = pv ->
       
      ac_lo F <= sp -> sp <= ac_sp F ->
      (forall a, 0 <= a < 2^64 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
         ~ (strm_XIA (bmapA (d_blocks d) LBL) pv st a \/ hdone_XA hpd a) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       
      rw_cells psegs m (hpd + 72) [C4 dn] -> rw_cells psegs m' (hpd + 72) [C4 dn] -> AddrAU.img_hi <= hpd ->
       
      AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
      mem_inv psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
       
      srep_infA m' (bmapA (d_blocks d) LBL) HA pv z' st' -> inf_blksA st' = inf_blksA st ->
      zt_slot_okA (d_t d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |} ->
      MemInvAo LIB hp AI glob_shzA F RNG (refile_iA d slot z' st' hn) s m' c LA LBL errv
      /\ presFA AI F (winVA F) m m' /\ dinv (refile_iA d slot z' st' hn)
      /\ LIBX m' (refile_iA d slot z' st' hn) (pws c) LA LBL HA.
End RefileIS.
