(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr FP RunConst Frame MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.



Definition SAU_SER_RA_P1 : Z := (addr! (AddrAUS.f_target_run + 0x5ec)).    
Definition SAU_SER_RA_P2 : Z := (addr! (AddrAUS.f_target_run + 0xaa8)).    

Section SerFormsSAU.
  Context {rc : runConstT}.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable AI        : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Definition LR_KINDS_lawSAU : Prop := forall m d ps LA LBL, librep m d ps LA LBL ->
      (forall e, In e (d_h d) ->
         (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
         /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
         /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs))
         /\ (h_kind e = K_GZ <-> exists g, h_p e = Some (ZO_gz g)) /\ (h_kind e = K_FD <-> exists fd, h_p e = Some (ZO_fd fd))).

  

  Definition LR_SLOTX_lawSAU : Prop := forall m d ps LA LBL, librep m d ps LA LBL ->
      (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv gz_whinv m
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) (nthN i ps 0) g)
      /\ (forall i fd, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_fd fd) ->
            nthN i ps 0 = fd + 1 /\ h_n (nthN i (d_h d) h_empty) = fd).

   
  Definition PS_cells0SAU (m : mem) (F : actxA) : Prop :=
    rw_cells psegsAUS m (ac_sp F + SAU_S_OFF) [C8 (wz fnv_basis); C8 (wz 0); C4 (wz 0)].
  Definition PS_cellsNSAU (m : mem) (F : actxA) (stream : list Z) : Prop :=
    let acc := firstn (Z.to_nat 4194304) stream in
    rw_cells psegsAUS m (ac_sp F + SAU_S_OFF)
      [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz (if zlength stream <=? 4194304 then 0 else 1))].

  

  Definition winSerSAU (F : actxA) (a : Z) : Prop := winVA F a \/ (ac_sp F + SAU_S_OFF <= a < ac_sp F + SAU_S_OFF + 20).

  Definition ser_postSAU (F : actxA) (RNG : ExecF.footprint) (m : mem) (stream : list Z) (d : DS) (st : PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc' /\ MemInvA librep hp AI F RNG d st m' /\ PS_cellsNSAU m' F stream
      /\ presFA AI F (winSerSAU F) m m'
      

      /\ (forall a, ac_sp F + SAU_S_OFF <= a < ac_sp F + SAU_S_OFF + 20 ->
            m' (wa (shadow_of a)) = m (wa (shadow_of a))
            /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)).

   
  Definition ser_stmtSAU (kind : Z) (streamf : DS -> DslZlibS.zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint) (d : DS) (st : PStateA) (c : vmc) (i : N)
           (o : DslZlibS.zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c -> dinv d -> PS_cells0SAU m F ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS m (ac_sp F + SAU_S_OFF) 20 ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz RATP_A -> (ra = wz SAU_SER_RA_P1 \/ ra = wz SAU_SER_RA_P2) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (ac_sp F + SAU_S_OFF) -> frm0 fc ->
      ExecF.evtF psegsAUS RNG (ser_postSAU F RNG m stream d st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz SAU_DSL_SERIALIZE) fc None m (seg_rom psegsAUS)).

   
  Definition ser_badpostSAU (F : actxA) (RNG : ExecF.footprint) (m : mem) (d : DS) (st : PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc' /\ MemInvA librep hp AI F RNG d st m'
      /\ presFA AI F (winVA F) m m'.

   
  Definition ser_bad_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint) (d : DS) (st : PStateA) (c : vmc) (k : Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
      0 <= k < 2^64 -> ~ (1 <= k <= 6) ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz RATP_A -> (ra = wz SAU_SER_RA_P1 \/ ra = wz SAU_SER_RA_P2) ->
      a0 = wz k -> frm0 fc ->
      ExecF.evtF psegsAUS RNG (ser_badpostSAU F RNG m d st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz SAU_DSL_SERIALIZE) fc None m (seg_rom psegsAUS)).

   
  Definition ser_def_streamfSAU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_def z ds => Some (zser_def (d_t d) n z ds) | _ => None end.
  Definition ser_inf_streamfSAU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_inf z st => Some (zser_inf (d_t d) n z st) | _ => None end.
  Definition ser_bytes_streamfSAU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_raw bs | ZO_zbuf bs => Some bs | _ => None end.
  Definition ser_gz_streamfSAU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_gz g => Some (zser_gz (d_t d) n g) | _ => None end.
  Definition ser_fd_streamfSAU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_fd _ => Some (zser_fd (d_t d) n) | _ => None end.

  

  Notation ser_valSAU := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.ser_valSA zser_def zser_inf zser_gz zser_fd) (only parsing).

  

  Definition ser_callSAU_stmt : Prop :=
    forall F K SPE RNG (d : DS) st m s sv c i kd p n
      (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c -> sprivSAU F SPE s sv m -> dinv d -> frm0 fc ->
    0 <= i < 16 -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> kd <> 0 ->
    rw_cells psegsAUS m (ac_sp F + SAU_S_OFF) (serSAU_cells fnv_basis 0 0) ->
    (ra = wz SAU_SER_RA_P1 \/ ra = wz SAU_SER_RA_P2) ->
    ExecF.evtF psegsAUS RNG
      (fun ms' => exists (r : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                    (m' : mem),
         ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0' t1' t2' s0 s1 (wz r) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
         /\ frm0 fc' /\ MemInvA librep hp AI F RNG d st m' /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'
         /\ match ser_valSAU d (h_p (nthN (Z.to_N i) (d_h d) h_empty)) (h_n (nthN (Z.to_N i) (d_h d) h_empty)) with
            | Some stream => r = 0 /\ presFA AI F (winSerSAU F) m m'
                             /\ rw_cells psegsAUS m' (ac_sp F + SAU_S_OFF)
                                  (serSAU_cells (fnv64 (firstn (Z.to_nat 4194304) stream)) (zlength (firstn (Z.to_nat 4194304) stream))
                                                (if zlength stream <=? 4194304 then 0 else 1))
            | None => r = 1
            end)
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz kd) (wz p) (wz n) (wz (ac_sp F + SAU_S_OFF))
               a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz SAU_DSL_SERIALIZE) fc None m (seg_rom psegsAUS)).

  

  Definition ser_lawsSAU : Prop :=
    LR_KINDS_lawSAU /\ LR_SLOTX_lawSAU
    /\ ser_stmtSAU K_DEF ser_def_streamfSAU /\ ser_stmtSAU K_INF ser_inf_streamfSAU
    /\ ser_stmtSAU K_RAW ser_bytes_streamfSAU /\ ser_stmtSAU K_ZBUF ser_bytes_streamfSAU
    /\ ser_stmtSAU K_GZ ser_gz_streamfSAU /\ ser_stmtSAU K_FD ser_fd_streamfSAU
    /\ ser_bad_stmtSAU.
End SerFormsSAU.
