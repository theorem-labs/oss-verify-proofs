(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendStmtS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Deflate.

Import -(notations) DeflateState.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS A_deStmtS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt.

 

Definition de_freesA (ds : deflate_state) : list N :=
  oblkA (ds_pending_buf_blk ds) ++ oblkA (ds_head_blk ds) ++ oblkA (ds_prev_blk ds) ++ oblkA (ds_window_blk ds)
  ++ [ds_self_blk ds].

Section Walk.

  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI).

  Definition ade_cellsA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (pv S opq stv P H R W : Z) : Prop :=
    rw_cells psegsAUS m (pv + 56) (ade_strm S A_FA_ZALLOC A_FA_ZFREE opq)
    /\ rw_cells psegsAUS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 stv)] /\ rw_cells psegsAUS m (S + 16) [C8 (Z_to_bv 64 P)]
    /\ rw_cells psegsAUS m (S + 96) [C8 (Z_to_bv 64 W)] /\ rw_cells psegsAUS m (S + 112) [C8 (Z_to_bv 64 R)]
    /\ rw_cells psegsAUS m (S + 120) [C8 (Z_to_bv 64 H)].

  Definition dend_walkA : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ds : deflate_state) (z : zstrm) (pv opq : Z)
           (bz kP kH kR kW kS : ablk3) (iP iH iR iW iS : N),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegsAUS m -> stk psegsAUS m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 80 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      Forall (fun r => In [AFREE_PC; r] (al_U Lay)) (ade_ras ++ [A_DE_RA_ST]) ->

      In bz LO -> ab3_addr bz <= pv -> pv + 112 <= ab3_addr bz + ab3_size bz -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->

      ds_self_blk ds = iS -> ds_pending_buf_blk ds = Some iP -> ds_head_blk ds = Some iH ->
      ds_prev_blk ds = Some iR -> ds_window_blk ds = Some iW ->
      bmapA (d_blocks d) LBL iS = Some kS -> bmapA (d_blocks d) LBL iP = Some kP -> bmapA (d_blocks d) LBL iH = Some kH ->
      bmapA (d_blocks d) LBL iR = Some kR -> bmapA (d_blocks d) LBL iW = Some kW ->
      List.NoDup [iP; iH; iR; iW; iS] -> ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS ->

      ade_cellsA m pv (ab3_addr kS + 32) opq (ds_status ds) (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32)
                 (ab3_addr kW + 32) ->
      Deflate.deflateStateCheck ds = false -> drk_status_ok (ds_status ds) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Deflate.deflateEnd_m hk ds (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' /\
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem),
             ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0' t1' t2' s0 s1 (Z_to_bv 64 (ade_ret (ds_status ds)))
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegsAUS)
             /\ fst r = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ snd r = sd_blocks d (bremsA [iP; iH; iR; iW; iS] (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegsAUS m' (pv + 56) [C8 (Z_to_bv 64 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA [iP; iH; iR; iW; iS] (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
             /\ (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) -> m' (wa x) = m (wa x) /\ (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None)))
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 A_DE) fc None m (seg_rom psegsAUS)).
End Walk.
