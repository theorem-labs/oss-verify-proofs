(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzOpenM GzErrorS GzPathS GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzDopenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzErrorCaseStmtSA.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable RESV : list (Z * Z).
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_DEPTH_SA : Z.
  Variable LOCPS : Z.

   
  Definition gzerr_msg_okA (RNG : footprint) (m : mem) (LB LBL : list ablk3) (FK : list ablock) (sp tp : word)
      (d : DSA) (p : Z) (g : gzst) (a2 : word) (msg : option (list Z)) : Prop :=
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzCallP.cstr_at psegsAS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                /\ bv_unsigned a2 <= ATOP
                /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte,
                     GzOpenS.msg_slack psegsAS m (bv_unsigned a2) s slack
                     /\ GzOpenSA.kept_roA sched_fp errno_addrA sys_fpA aclientS (GzCallA.gz_blocksA LB LBL FK) sp tp
                          (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenSA.str_shA RNG m (bv_unsigned a2) (Z.of_nat (length s) + 1)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenSA.gz_msg_roA (bv_unsigned a2) s
                     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m (bv_unsigned a2)
                          (Z.of_nat (length s) + 1)
                     /\ GzOpenSA.msg_avoids_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2 ^ 47
    end.

   
  Definition gzerr_case_stmtA (C : gzst -> Z -> option (list Z) -> DSA -> Prop) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (lo B : Z),
      C g err msg d ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      gzerr_msg_okA RNG m LB LBL FK sp tp d p g a2 msg ->
      GzPathS.gz_path_ok g ->
      GzOpenSA.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallA.gz_locale_pinA psegsAS LOCPS m tp ->
      @GzOpenSA.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (@GzOpenSA.gz_error_zA rc RESV g err msg d) st
        (@GzOpenSA.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
           rt_cellsS glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
           L RNG LB LBL FK lo B p g (LibBlkMapA.bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).

   
  Definition gzerr_aefA (d : DSA) : bool :=
    DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d).

   
   
  Definition gzerr_caseA_stmtA : Prop :=
    gzerr_case_stmtA (fun g err msg _ => gz_msg g = GzNoMsg /\ (err = Z_MEM_ERROR \/ msg = None)).
   
  Definition gzerr_caseB_stmtA : Prop :=
    gzerr_case_stmtA (fun g err msg _ =>
      (exists b sm, gz_msg g = GzMsg b sm) /\ (err = Z_MEM_ERROR \/ msg = None)).
   
  Definition gzerr_caseD_oom_stmtA : Prop :=
    gzerr_case_stmtA (fun g err msg d =>
      gz_msg g = GzNoMsg /\ (exists s, msg = Some s) /\ err <> Z_MEM_ERROR /\ gzerr_aefA d = true).
   
  Definition gzerr_caseD_ok_stmtA : Prop :=
    gzerr_case_stmtA (fun g err msg d =>
      gz_msg g = GzNoMsg /\ (exists s, msg = Some s) /\ err <> Z_MEM_ERROR /\ gzerr_aefA d = false).
   
  Definition gzerr_caseD_oomB_stmtA : Prop :=
    gzerr_case_stmtA (fun g err msg d =>
      (exists b sm, gz_msg g = GzMsg b sm) /\ (exists s, msg = Some s) /\ err <> Z_MEM_ERROR /\ gzerr_aefA d = true).
   
  Definition gzerr_caseD_okB_stmtA : Prop :=
    gzerr_case_stmtA (fun g err msg d =>
      (exists b sm, gz_msg g = GzMsg b sm) /\ (exists s, msg = Some s) /\ err <> Z_MEM_ERROR /\ gzerr_aefA d = false).

   
  Theorem gzerr_cases_stmtD :
    gzerr_caseA_stmtA -> gzerr_caseB_stmtA -> gzerr_caseD_oom_stmtA -> gzerr_caseD_ok_stmtA ->
    gzerr_caseD_oomB_stmtA -> gzerr_caseD_okB_stmtA ->
    @GzOpenSA.gz_error_spec_sA_stmtD rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out gz_defrep gz_infrep
      GZERROR_DEPTH_SA LOCPS.
  Proof.
    intros HA HB HDo HDk HBo HBk. unfold GzOpenSA.gz_error_spec_sA_stmtD.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p g err msg lo B Ha0 Hp Ha1 Herr Hmsg HPO Hrep Hheap Hloc Hpre.
    destruct (gz_msg g) as [|b sm] eqn:Em;
      destruct msg as [s|];
      destruct (Z.eq_dec err Z_MEM_ERROR) as [EM|NEM];
      destruct (gzerr_aefA d) eqn:AB.
     
    1, 2: apply HA; [split; [exact Em | left; exact EM] | exact Ha0 | exact Hp | exact Ha1 | exact Herr | exact Hmsg
                    | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
     
    1: apply HDo; [split; [exact Em | split; [eexists; reflexivity | split; [exact NEM | exact AB]]]
                  | exact Ha0 | exact Hp | exact Ha1 | exact Herr | exact Hmsg
                  | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
    1: apply HDk; [split; [exact Em | split; [eexists; reflexivity | split; [exact NEM | exact AB]]]
                  | exact Ha0 | exact Hp | exact Ha1 | exact Herr | exact Hmsg
                  | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
     
    1, 2, 3, 4: apply HA; [split; [exact Em | right; reflexivity] | exact Ha0 | exact Hp | exact Ha1 | exact Herr
                          | exact Hmsg | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
     
    1, 2: apply HB; [split; [exists b, sm; exact Em | left; exact EM] | exact Ha0 | exact Hp | exact Ha1 | exact Herr
                    | exact Hmsg | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
     
    1: apply HBo; [split; [exists b, sm; exact Em | split; [eexists; reflexivity | split; [exact NEM | exact AB]]]
                  | exact Ha0 | exact Hp | exact Ha1 | exact Herr | exact Hmsg
                  | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
    1: apply HBk; [split; [exists b, sm; exact Em | split; [eexists; reflexivity | split; [exact NEM | exact AB]]]
                  | exact Ha0 | exact Hp | exact Ha1 | exact Herr | exact Hmsg
                  | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
     
    1, 2, 3, 4: apply HB; [split; [exists b, sm; exact Em | right; reflexivity] | exact Ha0 | exact Hp | exact Ha1
                          | exact Herr | exact Hmsg | exact HPO | exact Hrep | exact Hheap | exact Hloc | exact Hpre].
  Qed.
End GzErrorCaseStmtSA.
