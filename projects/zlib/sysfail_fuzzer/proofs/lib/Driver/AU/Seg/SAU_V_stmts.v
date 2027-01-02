(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Definition SAU_V_SNAP : Z := (addr! (AddrAUS.f_target_run + 0x574)).
Definition SAU_V_ALLOCS : Z := (addr! (AddrAUS.f_target_run + 0x6a0)).
Definition SAU_V_CHK : Z := (addr! (AddrAUS.f_target_run + 0x6bc)).
Definition SAU_V_UNKNOWN : Z := (addr! (AddrAUS.f_target_run + 0x760)).
Definition SAU_V_DIGEST : Z := (addr! (AddrAUS.f_target_run + 0x6f0)).
Definition SAU_V_COUNT : Z := (addr! (AddrAUS.f_target_run + 0x770)).
Definition SAU_V_LAST : Z := (addr! (AddrAUS.f_target_run + 0x72c)).
Definition SAU_V_LIVE : Z := (addr! (AddrAUS.f_target_run + 0x744)).
Definition SAU_V_SLOT : Z := (addr! (AddrAUS.f_target_run + 0x710)).
Definition SAU_V_OBJ : Z := (addr! (AddrAUS.f_target_run + 0x790)).
Definition SAU_V_ALLOC : Z := (addr! (AddrAUS.f_target_run + 0x7b0)).

Definition SAU_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then SAU_V_DIGEST else if sub =? 2 then SAU_V_COUNT else
  if sub =? 3 then SAU_V_LAST else if sub =? 4 then SAU_V_LIVE else
  if sub =? 5 then SAU_V_SLOT else if sub =? 6 then SAU_V_OBJ else SAU_V_ALLOC.

Definition aroomSAU (d : DS) : Prop :=
  d_n_fail d + 16 < 2^63 /\ d_out_bytes d + 2^16 < 2^63 /\ d_n_chk d + 16 < 2^63.

Section VBranchesSAU.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).

  Definition vpostSAU (F : actxA) (SPE : Z) (RNG : footprint) (s : trslotsSAU) (sv : svregsSAU) (m : mem)
      (r : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word)
                     (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31)
                      FR' (wz SAU_JOIN) fc' None m' (seg_rom psegsAUS)
             /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE s sv m' /\ PRES F SPE m m'.

   
  Definition V_check_stmtSAU (sub : Z) : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = sub ->
      x10 = wz (SAU_V_ENTRY sub) -> x11 = wz SAU_VOP_TABLE -> x12 = wz sub ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT sub ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY sub)) fc None m (seg_rom psegsAUS)).

   
  Definition V_snap_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      implMDA RNG (dsl_snapD psa_so set_so_psa TGT d) st (vpostSAU F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz SAU_V_SNAP) fc None m (seg_rom psegsAUS)).
End VBranchesSAU.
