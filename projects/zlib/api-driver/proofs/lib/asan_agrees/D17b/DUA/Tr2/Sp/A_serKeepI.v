(*               (               ; claim                     ,           's call-back        with the     's          ,
              's                    ),             D17b/DUA/Tr2/Sp/A_serKeepI.v, NEW. ONE lemma, LR_FRAMEsw_I: the Section
   hypothesis LR_FRAMEsw of            's published Sp/A_serKeepA          (Section SerKeepA l.65-70), word for word, at the
   composition's librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
   The route: librepA reads, of dsl.c's statics, only its armed flag, fa_ready, sc_in .. sc_win and (through trepA) ihdr.
   The placed LibRepFullA.lib_lawsA_full gives the FINE frame law ll_frame_sA over exactly those statics ranges,
   [d_fa_ready, d_sc_win + 32) and [d_dsl_alloc_armed, d_dsl_alloc_armed + 32), with the blocks, the arena and their shadow.
   Both ranges lie inside [A_DSLC_LO, A_DSLC_HI) and apart from ser_win [d_ser_win, d_ser_win + dz_ser_win) (checked by lia
   on AddrA's numerals: the first lies above ser_win, the second below), so LR_FRAMEsw's keep set covers ll_frame_sA's.
   No part of librepA reads ser_win.
   in_ser_winA: an     local copy of A_serKeepA's (l.53), same name and body, so that this text builds over       alone
   (A_serKeepA is not placed yet); the two are convertible, so LR_FRAMEsw_I closes A_serKeepA's LR_FRAMEsw by exact. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.   (* lib_arenaA, arena_blocks_ofA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** dsl.c's serialization window (    local copy of A_serKeepA.in_ser_winA, l.53: same name, same body) *)
Definition in_ser_winA (x : Z) : Prop := AddrA.d_ser_win <= x < AddrA.d_ser_win + AddrA.dz_ser_win.

(** A_serKeepA's LR_FRAMEsw at the composition's librep: LR_FRAMEc with ser_win free *)
Lemma LR_FRAMEsw_I : forall (m m' : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3),
  LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d ps LA LBL ->
  (forall a, 0 <= a < 2^64 ->
     (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI /\ ~ in_ser_winA a)
      \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
     m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
  arena_blocks_ofA d LA -> LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m' d ps LA LBL.
Proof.
  intros m m' d ps LA LBL LR KP AB.
  apply (LibRepA.ll_frame_sA _ _ LibRepFullA.lib_lawsA_full m m' d ps LA LBL LR); [| exact AB].
  intros a Ha HA. apply KP; [exact Ha|].
  destruct HA as [H|[H|[H|[H|H]]]].
  - left; exact H.
  - right; left; exact H.
  - (* dsl.c's library statics: fa_ready .. sc_win (ihdr inside), above ser_win *)
    right; right; left. unfold in_ser_winA, A_DSLC_LO, A_DSLC_HI. lia.
  - (* the armed flag's 32 bytes, below ser_win *)
    right; right; left. unfold in_ser_winA, A_DSLC_LO, A_DSLC_HI. lia.
  - right; right; right; exact H.
Qed.
