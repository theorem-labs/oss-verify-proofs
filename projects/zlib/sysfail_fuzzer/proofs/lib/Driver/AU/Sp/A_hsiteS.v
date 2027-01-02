(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition pay_arenaA (LA : list ablk3) : list ablk3 := firstn (length LA - 4) LA.

Definition hput_eA (kind : Z) (o : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (n : Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj := {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := kind; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some o; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |}.

Definition u8DA (d : DS) : Z * DS :=
  if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d then (0, d) else (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d + 1)).

Section HsiteS.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable zkill_def : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj unit.
  Variable zkill_gz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj unit.
  Variable KILL_STK : Z.
  #[local] Abbreviation KILLDA := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA aptrA zkill_def zkill_inf zkill_gz).

  Definition hputA_postA (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actxA) (d : DS) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (LA : list ablk3) (sp : Z) (frame : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell) (kind : Z)
      (o : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (n : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : N * DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem)
             (dk : DS) (c' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc),
        ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (wz sp) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.MemInvAc librep hp AI F RNG' d' s' m' c' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' sp frame
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.presFA AI F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.winVA F) m m'
        /\ slot = Z.to_N (fst (u8DA d) mod 16)
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.kill_frame (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr slot (snd (u8DA d))) dk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv dk
        /\ d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h dk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h dk) (hput_eA kind o n)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d'
        /\ (forall a, 0 <= a < 2^64 -> (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_lb F ++ LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None ->
              wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None).

  Definition hput_siteA_stmt : Prop :=
    forall (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem)
           (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (o : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (bs : list Z) (pb : aptrA) (tsz : Z)
           (ar : list (aptrA * Z)) (m0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (d0 : DS) (ps0 : list Z) (LBL0 : list ablk3) (sp : Z) (frame : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.fpA F RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m c LA LBL errv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d) ->

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp frame -> sp + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size frame) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_sp F -> sp mod 16 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_sp F - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ARM_STACK_A + KILL_STK + 64 <= sp ->

      ((kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW /\ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs) \/ (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF /\ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (pb, tsz) :: ar -> 16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs <= tsz ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_arena c + 16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs) ->

      (forall (j : N) (ob : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj), (j < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some ob -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload (Some ob) = true ->
          ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_arena c <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.pws c) 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_arena c + tsz)) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.pws c) 0 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_arena c + 16) ->

      librep m0 d0 ps0 (tl LA) LBL0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz KILLDA kind (Some o) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs) d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_L F) RNG RNG'
           /\ hputA_postA F d m LA sp frame kind o (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.V_A F)) (wz kind) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_arena c + 16))
                 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_hput) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
End HsiteS.
