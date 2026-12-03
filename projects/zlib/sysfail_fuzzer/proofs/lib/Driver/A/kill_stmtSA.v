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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSAx.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA_DEFLATE_END : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_deflateEnd.
Definition SA_INFLATE_END : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_inflateEnd.
Definition SA_GZCLOSE : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_gzclose.
Definition KILL_STACK_SA : Z := 40960.
Lemma KILL_STACK_SA_room : 0 < KILL_STACK_SA /\ KILL_STACK_SA + 32 <= ARM_STACK_A.
Proof. split; [reflexivity| intro X; vm_compute in X; discriminate X]. Qed.

 
Definition LOCALE_OK_SA (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzLocaleP.LOCALE_OK psegsAS m (wz RATP_A).

Section KillSA.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable GZCLOSE_STACK_SA : Z.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

  Definition kill_postPSA (KF : DS -> DS -> Prop) (F : actxA) (LA : list ablk3) (pv : Z) (c : vmc) (dc : DS) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc' /\ MemInvAc librep hp AI F RNG' (snd r) s' m' c /\ presFA AI F (fun _ => False) m m' /\ presArA LA pv m m'

      /\ (forall a, bv_unsigned sp <= a < 2^47 -> m' (wa a) = m (wa a))
      /\ dinv (snd r) /\ KF dc (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None).
  Definition kill_stmtPSA (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PStateA (unit * DS)) (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    forall (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc) (LA LBL : list ablk3),
      actx_siteA F -> fpA F RNG -> MemInvKcA librep hp AI F RNG i pv d s m c LA LBL -> dinv d ->
      ac_sp F - ARM_STACK_A + kst <= bv_unsigned sp <= ac_sp F ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F) ->
      bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> frm0 fc ->
      LOCALE_OK_SA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d
        + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      ImplA.implMDA RNG (act (hclr i d)) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ kill_postPSA KF F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' RNG' ms')
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (seg_rom psegsAS)).
   
  Definition kill_stmtPSA_gz (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PStateA (unit * DS)) (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    forall (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc) (LA LBL : list ablk3),
      actx_siteA F -> fpA F RNG -> MemInvKcA librep hp AI F RNG i pv d s m c LA LBL -> dinv d ->
      ac_sp F - ARM_STACK_A + kst <= bv_unsigned sp <= ac_sp F ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F) ->
      bv_unsigned sp + 16 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F) ->
      bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> frm0 fc ->
      LOCALE_OK_SA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d
        + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      ImplA.implMDA RNG (act (hclr i d)) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ kill_postPSA KF F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' RNG' ms')
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (seg_rom psegsAS)).

  Definition kill_stmtSA (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    match h_p (nthN i (d_h d) h_empty) with
    | Some (ZO_def z ds) => kill_stmtPSA SA_DEFLATE_END KILL_STACK_SA kill_frame (zkill_def z ds) pv F i d
    | Some (ZO_inf z st) => kill_stmtPSA SA_INFLATE_END KILL_STACK_SA kill_frame (zkill_inf z st) pv F i d
    | Some (ZO_gz g) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
                        kill_stmtPSA_gz SA_GZCLOSE GZCLOSE_STACK_SA kill_frame_gz (zkill_gz g) pv F i d
    | _ => True
    end.

  Definition KILL_SA_stmt : Prop := forall F d i pv, kill_stmtSA pv F i d.
End KillSA.
