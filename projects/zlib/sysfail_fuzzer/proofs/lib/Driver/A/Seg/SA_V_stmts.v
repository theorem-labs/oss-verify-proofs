(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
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

 
Definition SA_V_FETCH : Z := (addr! (AddrAS.f_target_run + 0x7a8)).     
Definition SA_V_SNAP : Z := (addr! (AddrAS.f_target_run + 0x7dc)).      
Definition SA_V_ALLOCS : Z := (addr! (AddrAS.f_target_run + 0x918)).    
Definition SA_V_CHK : Z := (addr! (AddrAS.f_target_run + 0x934)).       
Definition SA_V_UNKNOWN : Z := (addr! (AddrAS.f_target_run + 0x9c4)).   
Definition SA_V_DIGEST : Z := (addr! (AddrAS.f_target_run + 0x964)).   Definition SA_V_COUNT : Z := (addr! (AddrAS.f_target_run + 0x9d4)).
Definition SA_V_LAST : Z := (addr! (AddrAS.f_target_run + 0x998)).     Definition SA_V_LIVE : Z := (addr! (AddrAS.f_target_run + 0x9ac)).
Definition SA_V_SLOT : Z := (addr! (AddrAS.f_target_run + 0x980)).     Definition SA_V_OBJ : Z := (addr! (AddrAS.f_target_run + 0x9f0)).
Definition SA_V_ALLOC : Z := (addr! (AddrAS.f_target_run + 0xa0c)).
 
Definition SA_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then SA_V_DIGEST else if sub =? 2 then SA_V_COUNT else if sub =? 3 then SA_V_LAST else if sub =? 4 then SA_V_LIVE
  else if sub =? 5 then SA_V_SLOT else if sub =? 6 then SA_V_OBJ else SA_V_ALLOC.
Definition SA_V_NOTE_FAIL : Z := (addr! (AddrAS.f_target_run + 0xa30)).  

 
Definition vchk_dSA (d : DS) : DS := sd_n_chk (sd_pc d (d_pc d + 1)) (d_n_chk d + 1).
 
Definition aroomSA (d : DS) : Prop := d_n_fail d + 16 < 2^63 /\ d_out_bytes d + 2^16 < 2^63 /\ d_n_chk d + 16 < 2^63.

Section VStmtsSA.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSA F SPE)).

  

  Definition vpostSA (F : actxA) (SPE : Z) (RNG : footprint) (k : saconst) (s : pslotsSA) (sv : svregsSA) (m : mem)
      : unit * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
      /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y27 y28 y29 y30 y31 : word)
                (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MS (jregsSA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y27 y28 y29 y30 y31)
                 FR' (wz SA_JOIN) fc' None m' (seg_rom psegsAS)
        /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSA F SPE k s sv m' /\ PRES F SPE m m'.

  

  Definition V_check_stmtSA (sub : Z) : Prop :=
    forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (k : saconst) (s : pslotsSA) (sv : svregsSA)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSA F SPE k s sv m -> slots_invSA F K k ->
      dconstSA K d -> dinv d -> aroomSA d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = sub ->
      x11 = wz (ac_pay F) -> x13 = wz (d_fe d) -> x14 = wz (d_pc d - 1) -> x15 = wz (d_pc d) ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT sub ;; if ok then ret tt else chk_fail) d) st
        (vpostSA F SPE RNG k s sv m)
        (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
            FR (wz (SA_V_ENTRY sub)) fc None m (seg_rom psegsAS)).

  

  Definition V_snap_stmtSA : Prop :=
    forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (k : saconst) (s : pslotsSA) (sv : svregsSA)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSA F SPE k s sv m -> slots_invSA F K k ->
      dconstSA K d -> dinv d -> aroomSA d -> frm0 fc ->
      implMDA RNG (dsl_snapD psa_so set_so_psa TGT d) st (vpostSA F SPE RNG k s sv m)
        (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
            FR (wz SA_V_SNAP) fc None m (seg_rom psegsAS)).

  

  Definition chk_midSA (F : actxA) (SPE : Z) (RNG : footprint) (k : saconst) (s : pslotsSA) (sv : svregsSA) (m0 : mem)
      (r : bool * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y27 y28 y29 y30 y31 : word)
              (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (jregsSA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 (wz 1) y27 y28 y29 y30 y31)
               FR' (wz (if fst r then SA_JOIN else SA_FAIL_TAIL)) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSA F SPE k s sv m' /\ PRES F SPE m0 m'
      /\ d_n_fail (snd r) + 2 < 2^63.
End VStmtsSA.
