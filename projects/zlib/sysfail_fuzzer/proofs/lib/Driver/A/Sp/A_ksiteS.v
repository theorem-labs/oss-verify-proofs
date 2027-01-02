(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSAx.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillGzStackSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require SASpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_KEEP : Z := AddrAS.f_keep.



Definition KSITE_KILL_SA : Z :=
  Z.max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.KILL_STACK_SA
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.KillGzStackSA.GZCLOSE_STACK_SA.
Definition KSITE_DEPTH_SA : Z := KSITE_KILL_SA + 64 + 48.

 
Record mfA (k : Z) (d d' : DS) : Prop := mkMfA {
  mfa_prog : d_prog d' = d_prog d;  mfa_cfg : d_cfg d' = d_cfg d;  mfa_op_off : d_op_off d' = d_op_off d;
  mfa_fe : d_fe d' = d_fe d;  mfa_repeats : d_repeats d' = d_repeats d;  mfa_terse : d_terse d' = d_terse d;
  mfa_step_max : d_step_max d' = d_step_max d;  mfa_budget : d_budget d' = d_budget d;  mfa_steps : d_steps d' = d_steps d;
  mfa_n_ok : d_n_ok d' = d_n_ok d;  mfa_n_liberr : d_n_liberr d' = d_n_liberr d;  mfa_n_skip : d_n_skip d' = d_n_skip d;
  mfa_saw : d_saw_liberr d' = d_saw_liberr d;  mfa_last_rc : d_last_rc d' = d_last_rc d;  mfa_n_chk : d_n_chk d' = d_n_chk d;
  mfa_n_fail : d_n_fail d' = d_n_fail d;  mfa_failed : d_failed d' = d_failed d;  mfa_alloc_base : d_alloc_base d' = d_alloc_base d;
  mfa_sched32 : d_sched32 d' = d_sched32 d;
  mfa_alloc_n : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k;
  mfa_pc : d_pc d <= d_pc d' <= d_fe d;
  mfa_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
  mfa_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  mfa_out : exists new, d_out d' = new ++ d_out d;
  mfa_arena : exists new, d_arena d' = new ++ d_arena d;
  mfa_arena_calls : (d_arena_calls d <= d_arena_calls d')%N }.

Section KsiteS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  

  Definition keepA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp : Z) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : unit * DS -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegsAS)
        /\ frm0 fc' /\ MemInvAc librep hp AI F RNG' (snd r) s' m' c' /\ rw_cells psegsAS m' sp frame
        /\ presFA AI F (winVA F) m m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd r)
        /\ mfA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S d (snd r)
        /\ (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSAx.in_ablk3 (ac_lb F ++ LA) a -> wview psegsAS m (wa a) <> None ->
              wview psegsAS m' (wa a) <> None).

  Definition keep_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (bs : list Z) (psrc : Z) (bsrc : ablk3)
           (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI F RNG d s m c LA LBL errv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d ->
      0 < zlength (d_prog d) -> d_pc d <= d_fe d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      

      rw_cells psegsAS m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KSITE_DEPTH_SA <= sp ->
       
      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegsAS m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      ab3_addr bsrc + 16 <= psrc -> psrc + zlength bs <= ab3_addr bsrc + ab3_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m ->
      d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (@keepD PStateA aptrA (amallocD RESV) afreeD kind bs d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ keepA_postA F d m LA sp frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz psrc) (wz (zlength bs))
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_KEEP) fc None m (seg_rom psegsAS)).
End KsiteS.



Definition room_ksiteSA : bool :=
  andb (KSITE_DEPTH_SA + 32 <=? ARM_STACK_A) (KSITE_DEPTH_SA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_DS_FRAME <=? ARM_STACK_A).
Lemma room_ksiteSA_ok : room_ksiteSA = true.
Proof. vm_compute. reflexivity. Qed.
Fail Example room_ksiteSA_negctl : (ARM_STACK_A + 32 <=? ARM_STACK_A) = true := eq_refl.
