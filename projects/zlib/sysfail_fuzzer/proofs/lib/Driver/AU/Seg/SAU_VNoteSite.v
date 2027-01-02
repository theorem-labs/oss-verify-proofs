(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Frame Arr FP RunConst Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Definition vnote_strSAU (a : Z) (s : list Z) : bool :=
  existsb (fun p => (fst p =? a) && (if list_eq_dec Z.eq_dec (snd p) s then true else false))
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.A_SPINE_STRS.

Definition vnote_fmtSAU (A : Z) (fmt : list Z) : bool :=
  vnote_strSAU A (removelast fmt) && (last fmt 1 =? 0) && PL.pass1_ok fmt.

Definition vnote_argSAU (w : word) (a : PL.parg) : Prop :=
  match a with
  | PL.PA_s s => vnote_strSAU (bv_unsigned w) s = true
  | PL.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PL.PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | PL.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned w = i mod 2^64
  | PL.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned w = u
  | PL.PA_g _ => False
  end.

Fixpoint vnote_argsSAU (slots : list word) (args : list PL.parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => vnote_argSAU w a /\ vnote_argsSAU slots' args'
                  end
  end.

Definition vnote_dSAU (fold : bool) (line : list Z) (d : DS) : DS :=
  let n := zlength line in
  let d1 := DState.sd_digest (DState.sd_out_bytes d (DState.d_out_bytes d + n))
              (if fold then DslBytes.fnv_fold (DState.d_digest d) line else DState.d_digest d) in
  if DState.d_terse d then d1
  else if 262144 <? DState.d_out_written d + n then d1
  else DState.sd_out (DState.sd_out_written d1 (DState.d_out_written d1 + n)) (line :: DState.d_out d1).

Section VNoteSite.
  Variable NOTE_STACK_SAU : Z.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation MINVC := (MemInvAc librep hp AI).

  Definition vnote_postSAU (F : actxA) (d : DS) (c : VmCells.vmc) (line : list Z) (m : mem) (sp : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r : unit * DS) (s' : ModelA.PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)
                    t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS)
      /\ frm0 fc' /\ snd r = vnote_dSAU false line d
      /\ MINVC F RNG' (snd r) s' m'
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnote_vmcA 0 c line
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnote_emA c (zlength line)))
      /\ presFA AI F (winVA F) m m'
      /\ munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_W (ac_L F) (ac_lo F) sp (V_A F)) m m'
      /\ wmono psegsAUS m m'
      /\ (forall a, sp <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)).

  Definition vnote_site_stmtSAU : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : ModelA.PStateA) (m : mem)
           (c : VmCells.vmc) (fmt line : list Z) (args : list PL.parg) (A sp : Z) (stw : list word)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVC F RNG d s m c ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      ac_sp F - ARM_STACK_A + NOTE_STACK_SAU <= sp -> sp + 8 * zlength stw <= ac_sp F - 32 -> sp mod 16 = 0 ->
      bytes_at psegsAUS m sp (u64s stw) ->
      vnote_fmtSAU A fmt = true -> vnote_argsSAU ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line ->
      PL.fp_calls (length fmt) fmt args = [] ->
      1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
      DState.d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote ModelA.psa_so ModelA.set_so_psa
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz line d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                        /\ vnote_postSAU F d c line m sp x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9
                 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz SAUSpFrame.SAU_DSL_VNOTE) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS)).
End VNoteSite.
