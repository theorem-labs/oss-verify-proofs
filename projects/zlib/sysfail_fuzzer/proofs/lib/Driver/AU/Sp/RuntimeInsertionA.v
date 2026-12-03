(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipKillSiteAU.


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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS GzBoundS GzCloseM HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hsiteS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAUx.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverGzipSiteA.
Section HinsA.
  Context {rc : runConstT}.
  Variable kit : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable GZCLOSE_STACK_SA : Z.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation KILLDA :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS PStateA aptrA zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation in_blksA L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).

  

  Definition kill_at (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
      (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    match h_p (nthN i (d_h d) h_empty) with
    | Some (ZO_def z ds) => kill_stmtSAU.kill_stmtPSAU P hp AI kill_stmtSAU.SAU_DEFLATE_END kill_stmtSAU.KILL_STACK_SAU kill_frame (zkill_def z ds) pv F i d
    | Some (ZO_inf z st) => kill_stmtSAU.kill_stmtPSAU P hp AI kill_stmtSAU.SAU_INFLATE_END kill_stmtSAU.KILL_STACK_SAU kill_frame (zkill_inf z st) pv F i d
    | Some (ZO_gz g) => AMalloc_iface.aresv_ok (ac_L F) RESV ->
        DriverGzipSiteA.kill kit P hp AI kill_stmtSAU.SAU_GZCLOSE GZCLOSE_STACK_SA kill_frame_gz (zkill_gz g) pv F i d
    | _ => True
    end.

  Record pend_lawsA (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (kind : Z) (o : zobj) (pv n : Z)
      : Prop := mkPendLawsA {
    pla_pv : 0 < pv < 2^64;
    pla_frame : forall m m' d ps LA LBL, P m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_blksA LBL a \/ in_blksA (A_minvA.lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_blksA LBL a' \/ in_blksA (A_minvA.lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
      A_minvA.arena_blocks_ofA d LA -> P m' d ps LA LBL;
    pla_vm : forall m d d' ps LA LBL, P m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> P m d' ps LA LBL;
    pla_kinds : forall m d ps LA LBL e, P m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
      /\ (h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv0, hp (h_p e) pv0 /\ 0 <= pv0 < 2^64)
      /\ (h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
      /\ (h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs))
      /\ (h_kind e = K_GZ <-> exists g, h_p e = Some (ZO_gz g))
      /\ (h_kind e = K_FD <-> exists f, h_p e = Some (ZO_fd f));
    pla_zstrm : forall m d ps LA LBL i o0, P m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o0 ->
      ((exists z ds, o0 = ZO_def z ds) \/ (exists z st, o0 = ZO_inf z st)) ->
      exists p A t, In (p, A, t) (A_minvA.lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t;
    pla_clear : forall m d ps LA LBL i, P m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      P m (hclr i d) (set_nthN i ps 0) LA LBL;
    pla_kill : forall F d i victim, kill_at P victim F i d;
    pla_file : forall m d ps LA LBL i, P m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
      librep m (sd_h d (set_nthN i (d_h d) (A_hsiteS.hput_eA kind o n))) (set_nthN i ps pv) LA LBL
  }.

  

  Definition hinsA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp : Z) (frame : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell)
      (kind : Z) (o : zobj) (pv n : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : N * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegsAUS)
        /\ frm0 fc' /\ MemInvAc librep hp AI F RNG' d' s' m' c' /\ rw_cells psegsAUS m' sp frame
        /\ presFA AI F (winVA F) m m'
        /\ slot = Z.to_N (fst (A_hsiteS.u8DA d) mod 16)
        /\ kill_frame_gz (hclr slot (snd (A_hsiteS.u8DA d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (A_hsiteS.hput_eA kind o n)) /\ dinv d'
        /\ (forall a, 0 <= a < 2^64 -> in_blksA (ac_lb F ++ LA) a -> wview psegsAUS m (wa a) <> None ->
              wview psegsAUS m' (wa a) <> None)
        /\ (slot < 16)%N /\ nthN slot (pws c') 0 = pv.

  

  Definition hins_siteA_stmt : Prop :=
    forall (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (F : actxA) (RNG : footprint) (d : DS)
           (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (o : zobj) (pv n : Z)
           (sp : Z) (frame : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pend_lawsA P kind o pv n ->
      actx_siteA F -> fpA F RNG -> A_minvA.MemInvAo P hp AI F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) ->
      rw_cells psegsAUS m sp frame -> sp + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size frame) = ac_sp F ->
      sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + Z.max kill_stmtSAU.KILL_STACK_SAU GZCLOSE_STACK_SA + 64 <= sp ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.HdropModelS.kind_okS kind o ->
      (forall g, o = ZO_gz g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g) ->
      0 <= n < 2^64 -> hbytes_ok (A_hsiteS.hput_eA kind o n) ->
      kill_stmtSAU.LOCALE_OK_SAU m -> kit m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d
        + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      ImplA.implMDA RNG (DslPrimD.dsl_hput OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz KILLDA kind (Some o) n d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ hinsA_postA F d m LA sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz pv) (wz n)
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS)).
End HinsA.
