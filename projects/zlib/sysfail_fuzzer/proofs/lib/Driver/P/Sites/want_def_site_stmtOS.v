(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_WANT_DEF_S : Z := AddrPS.f_want_def.

Definition ZD_TICKS_S : Z := 5.

Definition WD_FRAME_S : Z := 80.



Definition want_def_mPS : MD PState bptr DslZlibS.zt DslZlibS.zobj (option ZArmsGen.defh) :=
  ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps.


Definition hnWinOS (F : actxS) (hn : Z) (a : Z) : Prop :=
  winVS F a \/ (hn <> 0 /\ hn <= a < hn + 8).

Section WantDefSiteOS.
  Context {rc : runConstT}.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).







  Definition WD_DEPTH_S : Z :=
    WD_FRAME_S + Z.max 16384 (Z.max HPUT_DEPTH_S (Z.max S_VNOTE_DEPTH P_ZALLOC_STACK)).


  Definition wdA_postOS (F : actxS) (sp : Z) (frame : list cell) (d : DS) (m : mem) (hn : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : option ZArmsGen.defh * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(w, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc) (pv : Z),
        ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsS)
        /\ frm0 fc'
        /\ MemInvSc librep hp F d' st' m' c'
        /\ rw_cells psegsS m' sp frame
        /\ presS F (hnWinOS F hn) m m'
        /\ dinv d' /\ mf (6 + GZCLOSE_TICKS_S) d d'
        /\ (hn <> 0 -> exists w', rw_cells psegsS m' hn [C8 w']
                                  /\ match w with Some (_, hnv, _, _) => w' = wz hnv | None => True end)
        /\ match w with
           | None => pv = 0
           | Some (slot, hnv, z, ds) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hnv < 2^64
               /\ nthN slot (d_h d') h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}
               /\ nthN slot (pws c') 0 = pv
           end.


  Definition want_def_site_stmtOS_stmt : Prop :=
    LR_FRAME_lawS librep -> LR_VM_lawS librep -> LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
    LR_HP_NZ_lawS hp ->
    LR_FA_READY_lawS librep ->
    KILL_S_stmt KD KI KG librep hp ->
    hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
    forall (F : actxS) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (hn : Z)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> MemInvSc librep hp F d st m c ->
    rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - S_DS_FRAME ->
    ac_lo F + WD_DEPTH_S <= sp ->
    dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZD_TICKS_S < 2^31 -> d_out_bytes d + 239 < 2^63 ->
    (hn = 0 \/ (ac_sp F - S_DS_FRAME <= hn /\ hn + 8 <= ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF
                /\ sp + Z.of_nat (cells_size frame) <= hn /\ hn mod 8 = 0 /\ exists w0, rw_cells psegsS m hn [C8 w0])) ->
    frm0 fc ->
    GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
    d_alloc_n d + (6 + GzCloseM.GZCLOSE_TICKS_S) < 2^31 ->
    implM psegsS (want_def_mPS d) st
      (wdA_postOS F sp frame d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
               (wz (ac_sp F + S_V_OFF)) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_WANT_DEF_S) fc None m (seg_rom psegsS)).
End WantDefSiteOS.
