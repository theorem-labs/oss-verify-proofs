(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).



Definition A_STAGE_BYTES : Z := AddrAUS.f_stage_bytes.
 
Definition STAGE_DEPTH_A : Z := 8240.
 
Definition scr_cellA (i : nat) : Z :=
  match i with O => AddrAUS.d_sc_in | 1%nat => AddrAUS.d_sc_out | _ => AddrAUS.d_sc_dict end.
Definition scr_capA (i : nat) : N := match i with O => SC_IN | 1%nat => SC_OUT | _ => SC_DICT end.
 
Definition SC_IO_CAP_A : N := 32768.

Section StageSiteSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation MINVO := (MemInvAo librep hp AI).

   
  Definition stageWA (F : actxA) (sp D cap : Z) : list (Z * Z) :=
    [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (D, D + cap); (sp - STAGE_DEPTH_A, sp)].

  

  Definition stageA_post (F : actxA) (d : DS) (c : vmc) (m : mem) (sp D cap : Z) (LA LBL : list ablk3) (errv : word)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (s : PStateA)
      (RNG : footprint)
      : list Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(inb, d') := r in
      exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem) (c' : vmc),
        ms' = MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz (zlength inb)) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m' (seg_rom psegsAUS)
        /\ s' = s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
        /\ MINVO F RNG' d' s' m' c' LA LBL errv /\ mv_h c' = mv_h c /\ mv_arena c' = mv_arena c
        /\ d' = sd_rng (sd_pc d (d_pc d')) (d_rng d') /\ d_pc d <= d_pc d' <= d_fe d /\ dinv d'
        /\ zlength inb <= cap /\ Forall (fun b => 0 <= b < 256) inb /\ bytes_at psegsAUS m' D (to_bytes inb)
        /\ munch (stageWA F sp D cap) m m'
        /\ wmono psegsAUS m m' /\ presFA AI F (winVA F) m m'.

  

  Definition stage_siteSA_stmt : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word)
           (sp D : Z) (i : nat) (kind : Z) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      actx_siteA F -> fpA F RNG -> MINVO F RNG d s m c LA LBL errv -> dinv d -> 0 < zlength (d_prog d) ->
      (i < 3)%nat -> rw_cells psegsAUS m (scr_cellA i) [C8 (wz D)] -> 0 <= D < 2^64 ->
      (kind = K_RAW \/ kind = K_ZBUF) ->
      ac_sp F - ARM_STACK_A + STAGE_DEPTH_A <= sp -> sp <= ac_sp F - SAU_DS_FRAME -> sp mod 16 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (stageD (St:=PStateA) (ptr:=aptrA) (scr_capA i) kind d) s
        (stageA_post F d c m sp D (Z.of_N (scr_capA i)) LA LBL errv
           x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc s RNG)
        (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) (wz D) (wz (Z.of_N (scr_capA i))) (wz kind) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A_STAGE_BYTES) fc None m (seg_rom psegsAUS)).

   
  Definition stage_siteSA_io_stmt : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word)
           (sp : Z) (junk : list byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      actx_siteA F -> fpA F RNG -> MINVO F RNG d s m c LA LBL errv -> dinv d -> 0 < zlength (d_prog d) ->
      rw_cells psegsAUS m AddrAUS.d_sc_io [CB (Z.to_nat (Z.of_N SC_IO_CAP_A + 1)) junk] ->
      ac_sp F - ARM_STACK_A + STAGE_DEPTH_A <= sp -> sp <= ac_sp F - SAU_DS_FRAME -> sp mod 16 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (stageD (St:=PStateA) (ptr:=aptrA) SC_IO_CAP_A K_RAW d) s
        (stageA_post F d c m sp AddrAUS.d_sc_io (Z.of_N SC_IO_CAP_A) LA LBL errv
           x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc s RNG)
        (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) (wz AddrAUS.d_sc_io) (wz (Z.of_N SC_IO_CAP_A)) (wz K_RAW)
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_STAGE_BYTES) fc None m (seg_rom psegsAUS)).
End StageSiteSA.
