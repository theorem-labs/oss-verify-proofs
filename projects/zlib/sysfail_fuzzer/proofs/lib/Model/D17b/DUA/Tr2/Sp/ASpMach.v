(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require RelroLawsA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmBudAS.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition A_DEFLATE_END_M : Z := AddrA.f_deflateEnd.
Definition A_INFLATE_END_M : Z := AddrA.f_inflateEnd.

Section ASpMach.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
   
  Variable exit_kitA : mem -> Prop.

  

  Definition ser_def_streamfA (d : DS) (o : DslZlib.zobj) (n : Z) : option (list Z) :=
    match o with DslZlib.ZO_def z ds => Some (zser_def (d_t d) n z ds) | _ => None end.
  Definition ser_inf_streamfA (d : DS) (o : DslZlib.zobj) (n : Z) : option (list Z) :=
    match o with DslZlib.ZO_inf z st => Some (zser_inf (d_t d) n z st) | _ => None end.
  Definition ser_bytes_streamfA (d : DS) (o : DslZlib.zobj) (n : Z) : option (list Z) :=
    match o with DslZlib.ZO_raw bs | DslZlib.ZO_zbuf bs => Some bs | _ => None end.

   
  Definition begun_okA (d : DS) : Prop :=
    Forall (fun e => e = h_empty) (d_h d) /\ d_blocks d = [] /\ DslZlib.zt_heads (d_t d) = [] /\ DslZlib.zt_ibufs (d_t d) = []
    /\ DslZlib.zt_ihdr (d_t d) = 0 /\ 1 <= DslZlib.zt_next_hid (d_t d).

  Record arm_machA : Prop := mkArmMachA {
     
    lr_frameA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    

    lr_frame_sA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (AddrA.d_fa_ready <= a < AddrA.d_sc_win + 32)
          \/ (AddrA.d_dsl_alloc_armed <= a < AddrA.d_dsl_alloc_armed + 32)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    lr_vmA : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL;
     
    lr_arenaA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;
     
    lr_clearA : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL;
     
    lr_beginA : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      begun_okA d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat ->
      DslZlib.zt_win (d_t d) = arr_make (Z.of_N DslZlib.SC_WIN) 0 ->
      rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
      rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))] ->
      rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] ->
      rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
       
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
     
    lr_emptyA : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [];
     
    lr_staticsA : forall m d ps LA LBL, librep m d ps LA LBL ->
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
      /\ (exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrA.d_ihdr cs)
      /\ (exists w, rw_cells psegs m AddrA.d_sc_in [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_out [C8 w])
      /\ (exists w, rw_cells psegs m AddrA.d_sc_dict [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_win [C8 w]);
    lr_fa_readyA : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)];
     
    lr_bytesA : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t;
     
    lr_kindsA : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
      /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
      /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs));
    lr_hp_noneA : forall pv, hp None pv <-> pv = 0;
    lr_hp_someA : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;
    lr_hp_nzA : forall o pv, hp (Some o) pv -> 0 < pv;
     
    lr_zstrmA : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t;
    

    gs_frameA : forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
         m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
         /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
      glob_shzA m';
    aci_fileA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                           /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv;
    aci_bufA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                          /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv;
    

    aci_dslcA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                           /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv;
    aci_errnoA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                            /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv;
    aci_gotstdA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA;    
    aci_stdcA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA;    
    aci_auxvA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                           /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv;
    

    gs_spineA : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO);
    

    

    am_stepA : forall k, (k < 28)%N -> k <> 27%N ->
      ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k;
     
    am_kill_defA : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
      kill_stmtA librep hp AI glob_shzA A_DEFLATE_END_M (zkill_def z ds) pv F i d;
    am_kill_infA : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_inf z st) ->
      kill_stmtA librep hp AI glob_shzA A_INFLATE_END_M (zkill_inf z st) pv F i d;
     
    am_ser_defA : ser_stmtA librep hp AI glob_shzA DslZlib.K_DEF ser_def_streamfA;
    am_ser_infA : ser_stmtA librep hp AI glob_shzA DslZlib.K_INF ser_inf_streamfA;
    am_ser_rawA : ser_stmtA librep hp AI glob_shzA DslZlib.K_RAW ser_bytes_streamfA;
    am_ser_zbufA : ser_stmtA librep hp AI glob_shzA DslZlib.K_ZBUF ser_bytes_streamfA;
     
    am_ser_noneA : ser_none_stmtA librep hp AI glob_shzA;
    

    lr_ser_nowin13A : forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
      h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslZlibD.dslp_win13 ds = false
  }.
End ASpMach.
