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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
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

Section FragsSAU.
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
  #[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).
   
  #[local] Abbreviation vroomA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SegBaseSA.vroomA.
  #[local] Abbreviation l0_dA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SegBaseSA.l0_dA.
  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).

   
  Definition frag_TD_head_stmtSAU : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      ExecF.evtF psegsAUS RNG
        (fun ms' => ms' = MS (lregsSAU F SPE x1 x5 x6 x7 (wz 64) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz 64)
                                        (wz (V_A F + 192)) x28 x29 x30 x31)
                             FR (wz SAU_TD_ISTEP) fc None m (seg_rom psegsAUS))
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz SAU_TD_HEAD) fc None m (seg_rom psegsAUS)).

   
  Definition frag_TD_ohead_stmtSAU : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (k : Z) (m : mem)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      ExecF.evtF psegsAUS RNG
        (fun ms' => ms' = MS (lregsSAU F SPE x1 x5 x6 x7 (wz k) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz k)
                                        (wz (V_A F + 192)) x28 x29 x30 x31)
                             FR (wz SAU_TD_ISTEP) fc None m (seg_rom psegsAUS))
        (MS (lregsSAU F SPE x1 x5 x6 x7 (wz k) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz SAU_TD_OHEAD) fc None m (seg_rom psegsAUS)).

   
  Definition frag_TD_itail_stmtSAU : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (k i : Z) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      0 <= V_A F -> V_A F + SAU_V_SIZE <= 2^64 -> 0 <= i < 16 ->
      ExecF.evtF psegsAUS RNG
        (fun ms' => ms' = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1)) (wz k)
                                        (wz (V_A F + 192 + 24 * (i + 1))) x28 x29 x30 x31)
                             FR (wz (if i + 1 <? 16 then SAU_TD_ISTEP else SAU_TD_OTAIL)) fc None m (seg_rom psegsAUS))
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (V_A F + 192 + 24 * i))
                      x28 x29 x30 x31)
            FR (wz SAU_TD_ITAIL) fc None m (seg_rom psegsAUS)).

   
  Definition frag_TD_otail_stmtSAU : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (k : Z) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      1 <= k <= 64 ->
      ExecF.evtF psegsAUS RNG
        (fun ms' => ms' = MS (lregsSAU F SPE x1 x5 x6 x7 (wz (k - 1)) x11 x12 x13 x14 x15 x16 x17
                                        (if 1 <? k then x20 else wz 0) (wz k) x24 x28 x29 x30 x31)
                             FR (wz (if 1 <? k then SAU_TD_OHEAD else SAU_TD2_STEP)) fc None m (seg_rom psegsAUS))
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (wz k) x24 x28 x29 x30 x31)
            FR (wz SAU_TD_OTAIL) fc None m (seg_rom psegsAUS)).

   
  Definition frag_TD2_tail_stmtSAU : Prop :=
    forall (F : actxA) (SPE : Z) (RNG : footprint) (i : Z) (m : mem)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      0 <= i < 16 ->
      ExecF.evtF psegsAUS RNG
        (fun ms' => ms' = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1)) x22 x24
                                        x28 x29 x30 x31)
                             FR (wz (if i + 1 <? 16 then SAU_TD2_STEP else SAU_E0)) fc None m (seg_rom psegsAUS))
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x22 x24 x28 x29 x30 x31)
            FR (wz SAU_TD2_TAIL) fc None m (seg_rom psegsAUS)).

   
  #[local] Abbreviation KILL :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS PStateA aptrA zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation td1_relSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.td1_rel.
  #[local] Abbreviation hclear_relSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.hclear_rel.

  

  Definition frag_TD1_body_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU) (k i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> dconstSAU K d -> dinv d ->
      1 <= k <= 64 -> 0 <= i < 16 -> frm0 fc ->
      ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m ->
      d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->    
      implMDA RNG (bindD (handle_at (Z.to_N i)) (fun e => if h_kind e =? k then dsl_hclear KILL (Z.to_N i) else ret tt) d) st
        (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                     (fc' : bv 32) (m' : mem),
             ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz k)
                                 (wz (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                      FR' (wz SAU_TD_ITAIL) fc' None m' (seg_rom psegsAUS)
             /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE s sv m' /\ PRES F SPE m m'
             /\ dinv (snd r) /\ td1_relSA k (Z.to_N i) d (snd r)
             /\ ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m'
             /\ d_alloc_n (snd r) <= d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (V_A F + 192 + 24 * i))
                      x28 x29 x30 x31)
            FR (wz SAU_TD_ISTEP) fc None m (seg_rom psegsAUS)).

   
  Definition frag_TD2_body_stmtSAU : Prop :=
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU) (i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> dconstSAU K d -> dinv d ->
      0 <= i < 16 -> frm0 fc ->
      ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m ->
      d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->    
      implMDA RNG (dsl_hclear KILL (Z.to_N i) d) st
        (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                     (fc' : bv 32) (m' : mem),
             ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) x22 x24 y28 y29 y30 y31)
                      FR' (wz SAU_TD2_TAIL) fc' None m' (seg_rom psegsAUS)
             /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE s sv m' /\ PRES F SPE m m'
             /\ dinv (snd r) /\ hclear_relSA (Z.to_N i) d (snd r)
             /\ ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m'
             /\ d_alloc_n (snd r) <= d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x22 x24 x28 x29 x30 x31)
            FR (wz SAU_TD2_STEP) fc None m (seg_rom psegsAUS)).
End FragsSAU.
