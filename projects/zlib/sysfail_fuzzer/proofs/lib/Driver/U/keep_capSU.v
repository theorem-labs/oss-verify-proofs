(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad DslPrimD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition SU_KEEP_CAP : Z := AddrUS.f_keep_cap.
Definition SU_SC_FILE : Z := AddrUS.d_sc_file.

Definition KEEP_CAP_MAX_U : N := 16384.

Section KeepCapSU.
  Context {rc : runConstT}.

  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KEEPCAP := (ZArmsD.keep_capD raw_malloc raw_free).



  Definition KEEP_CAP_DEPTH_SU : Z := Z.max (HPUT_DEPTH_SU GZCLOSE_STACK_SU) (48 + ZALLOC_STACK).



  Definition keep_viewSU (bs : list Z) (pv : Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    librepG librep m d ps LA LBL /\ bytes_at psegsUS m pv (to_bytes bs)
    /\ exists (p : bptr) (A n : Z) (LA0 : list block), LA = (p, A, n) :: LA0 /\ pv = A + 16 /\ 16 + zlength bs <= n

       /\ 1 <= zlength bs

       /\ (forall a, pv <= a < pv + zlength bs ->
             ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.PDSL_STATICS <= a
                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.PDSL_STATICS + 88)
             /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_iface.in_block
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.lib_arena LA0) a)

       /\ (forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv).


  Definition keep_capSU_post (F : actxSU) (d : DS) (m : mem) (sp : Z) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
      ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc'
      /\ MemInvSUc librep hp F (snd r) st' m' c'
      /\ rw_cells psegsUS m' sp frame
      /\ presSU F (winVSU F) m m'
      /\ dinv (snd r) /\ mf GZCLOSE_TICKS_S d (snd r).


  Definition keep_capSU_stmt : Prop :=
    KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU ->
    hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->


    (forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
       pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU (keep_viewSU bs pv)
         kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs))) ->
    LR_FRAME_lawSU librep ->
    forall (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (kind : Z) (bs : list Z) (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c -> dinv d -> d_pc d <= d_fe d ->
    rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - SU_DS_FRAME ->
    ac_lo F + KEEP_CAP_DEPTH_SU <= sp ->
    (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs <= 65536 ->
    bytes_at psegsUS m SU_SC_FILE (to_bytes bs) ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
    implM psegsUS (KEEPCAP kind KEEP_CAP_MAX_U bs d) st
      (keep_capSU_post F d m sp frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz (zlength bs)) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SU_KEEP_CAP) fc None m (seg_rom psegsUS)).
End KeepCapSU.
