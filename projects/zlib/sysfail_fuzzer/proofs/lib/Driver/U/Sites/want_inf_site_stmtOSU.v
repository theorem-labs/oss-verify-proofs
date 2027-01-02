(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).


Definition P_WANT_INF_SU : Z := AddrUS.f_want_inf.

Definition ZI_TICKS_SU : Z := 1.

Definition WI_FRAME_SU : Z := 64.


Definition hnWinOSU_i (F : actxSU) (hn : Z) (a : Z) : Prop :=
  winVSU F a \/ (hn <> 0 /\ hn <= a < hn + 8).

Definition want_inf_mPSU : MD PState bptr DslZlibS.zt DslZlibS.zobj (option ZArmsGen.infh) :=
  ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps.

Section WantInfSiteOSU.
  Context {rc : runConstT}.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).




  Definition WI_DEPTH_SU : Z :=
    WI_FRAME_SU + Z.max 16384 (Z.max (HPUT_DEPTH_SU GZCLOSE_STACK_SU) (Z.max SU_VNOTE_DEPTH (16 + ZALLOC_STACK))).


  Definition wiA_postOSU (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (m : mem) (hn : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : option ZArmsGen.infh * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(w, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc) (pv : Z),
        ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
        /\ frm0 fc'
        /\ MINVC F d' st' m' c'
        /\ rw_cells psegsUS m' sp frame
        /\ presSU F (hnWinOSU_i F hn) m m'
        /\ dinv d' /\ mf (1 + GZCLOSE_TICKS_S) d d'
        /\ (hn <> 0 -> exists w', rw_cells psegsUS m' hn [C8 w']
                                  /\ match w with Some (_, hnv, _, _) => w' = wz hnv | None => True end)
        /\ match w with
           | None => pv = 0
           | Some (slot, hnv, z, st) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hnv < 2^64
               /\ nthN slot (d_h d') h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}
               /\ nthN slot (pws c') 0 = pv
           end.


  Definition want_inf_site_stmtOSU_stmt : Prop :=
    KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU ->
    hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->
    LR_HP_NZ_lawSU hp ->
    LR_FA_READY_lawSU librep ->
    forall (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (hn : Z)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MINVC F d st m c ->
    rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - SU_DS_FRAME ->
    ac_lo F + WI_DEPTH_SU <= sp ->
    dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZI_TICKS_SU < 2^31 -> d_out_bytes d + 239 < 2^63 ->
    (hn = 0 \/ (ac_sp F - SU_DS_FRAME <= hn /\ hn + 8 <= ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF
                /\ sp + Z.of_nat (cells_size frame) <= hn /\ hn mod 8 = 0 /\ exists w0, rw_cells psegsUS m hn [C8 w0])) ->
    frm0 fc ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    d_alloc_n d + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31 ->
    implM psegsUS (want_inf_mPSU d) st
      (wiA_postOSU F sp frame d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
               (wz (ac_sp F + SU_V_OFF)) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_WANT_INF_SU) fc None m (seg_rom psegsUS)).
End WantInfSiteOSU.
