(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzStateKeepA GzOpenSA ZliftSKitA GzMallocCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseStmtSA GzErrNullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA CalleeI6a GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA GzFreeStepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipMallocSpecA GzipMessageEntryA.
Section Allocate.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP.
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

   
  Hypothesis HMALLOC : @GzipMallocSpecA.malloc_spec_sA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK.
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis HMDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK <= GZERROR_DEPTH_SA.
  Hypothesis HSDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK <= GZERROR_DEPTH_SA.
  Hypothesis H_TAIL8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMallocTail.ablock_tail8 AI.
  Hypothesis H_RTC : forall m : mem, rt_cellsS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m.
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis W_LOC : @GzCallA.GZA_LOCALE_WR rc psegsAS AHEAPS RATPA.
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.

  Local Notation ready := (GzipMessageEntryA.at_message_malloc AI sched_rep rauxv_okA sys_preA errno_preA
    errno_addrA rt_cellsS glob_shzS atraces_okS aresv_okS GZERROR_DEPTH_SA).

  Definition returned (sp : word) gp tp s8 s9 s10 s11 msg F fc L RNG m4 (d : DSA)
    LB LBL FK p g (s : list Z) lo B :=
    GzipMallocSpecA.returned AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS ABase.AMALLOC_STACK (Z_to_bv 64 (AddrAS.f_gz_error + 236))
      (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp msg (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128))
      (Z_to_bv 64 (p + 32)) (Z_to_bv 64 (Z.of_nat (length (GzStateP.zbytes (gz_path g)))))
      (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15))
      (Z_to_bv 64 (Z.shiftr p 3 + SHB + 4)) s8 s9 s10 s11 F fc L RNG m4 d
      LB LBL FK (gz_msg_size g s) lo B.

  Lemma fresh_id L R st LB LBL FK m fresh old :
    AHEAPS L R st (GzCallA.gz_blocksA LB (fresh :: LBL) FK) m -> In old LBL ->
    fst (fst fresh) <> fst (fst old).
  Proof.
    intros heap member.
    pose proof (AMalloc_iface.AI_hb_ids AI L R st _ m heap) as unique.
    unfold GzCallA.gz_blocksA, ABase.hb_ids in unique. rewrite map_app, !flat_map_app in unique.
    apply NoDup_app_remove_r in unique. apply NoDup_app_remove_l in unique.
    destruct fresh as [[id a] n]. cbn [map flat_map GzCallA.to_ablockS ABase.ab_kind fst snd app] in unique.
    apply NoDup_cons_iff in unique as [absent _].
    intros eqid. apply absent. apply in_flat_map. exists (GzCallA.to_ablockS old).
    split; [now apply in_map|]. destruct old as [[id' a'] n']. cbn in *. now left.
  Qed.
  Lemma allocate ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B ms :
    GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 ->
    (GzErrorCaseStmtSA.gzerr_aefA d = false -> In [ABase.AMALLOC_PC; AddrAS.f_gz_error + 236] (ABase.al_U L)) ->
    ready ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B ms ->
    ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
      (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s)) d) st
      (returned sp gp tp s8 s9 s10 s11 msg F fc L RNG (ms_mem ms) d LB LBL FK p g s lo B) ms.
  Proof.
    intros path text row entry.
    destruct entry as (ks & j8 & m2 & m3 & m4 & t0c & t1c & t2c & a1c & a2c & a3c & a4c & a5c & a6c &
      a7c & t3c & t4c & t5c & t6c & -> & INS & Hka & Hkz & HP0 & HPB & HQA & LOA & LO80 & S47 & FSTK &
      FIMG & SEP & X1 & P1 & HB & P15 & MU12 & WM12 & WFX & PRE2 & CHG3 & MI3 & PRE3 & CHG4 & MI4 &
      ST4 & PRE4 & PREM & FR4 & C120d & C128d & BLK4 & path4 & USP).
    unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in path.
    unfold returned. eapply HMALLOC with (L := L) (LB := LB) (LBL := LBL) (FK := FK) (lo := lo) (B := B).
    - unfold gz_msg_size, GzStateP.zbytes. rewrite !length_map, unsigned_lit by lia. reflexivity.
    - unfold gz_msg_size, ABase.AREQMAX. lia.
    - exists []. intros allowed. unfold AMalloc_iface.aunw. left.
      destruct (proj2 PREM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & frame & _).
      split; [exact frame|]. split; [apply ABase.uc_stop; rewrite USP; lia|].
      split; [cbn; lia|]. split; [change (In [ABase.AMALLOC_PC; AddrAS.f_gz_error + 236] (ABase.al_U L)); exact (row allowed)|exact (proj1 P15)].
    - rewrite USP. lia.
    - apply Z.leb_le; vm_compute; reflexivity.
    - apply Z.eqb_neq; vm_compute; reflexivity.
    - exact PREM.
  Qed.
  Definition completed ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d
    LB LBL FK p g err s lo B result st' R ms' :=
    exists before, ready ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d
      LB LBL FK p g err s lo B before /\
      returned sp gp tp s8 s9 s10 s11 msg F fc L RNG (ms_mem before) d LB LBL FK p g s lo B result st' R ms'.

  Definition prefix ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B ms :=
    ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
        (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s)) d) st
       (completed ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B) ms.

  Lemma from_ready ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B ms :
    GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 ->
    (GzErrorCaseStmtSA.gzerr_aefA d = false -> In [ABase.AMALLOC_PC; AddrAS.f_gz_error + 236] (ABase.al_U L)) ->
    ExecF.evtF psegsAS RNG (ready ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B) ms ->
    prefix ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg F fc L RNG m st d LB LBL FK p g err s lo B ms.
  Proof.
    intros path limit row walk. apply GzErrNullA.implMDA_prefixE. eapply ExecF.evtF_mono; [exact walk|].
    intros before reached. eapply ImplAKit.implMDA_mono.
    - eapply allocate; eassumption.
    - intros result st' R ms' post. exists before. exact (conj reached post).
  Qed.

  Theorem through_call :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      GzErrorCaseStmtSA.gzerr_msg_okA sched_fp errno_addrA sys_fpA aclientS str_out RNG m LB LBL FK sp tp d p g a2 (Some s) ->
      GzPathS.gz_path_ok g ->
      GzOpenSA.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallA.gz_locale_pinA psegsAS LOCPS m tp ->
      @GzOpenSA.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      (GzErrorCaseStmtSA.gzerr_aefA d = false -> In [ABase.AMALLOC_PC; AddrAS.f_gz_error + 236] (ABase.al_U L)) ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
        (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s)) d) st
        (completed ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m st d LB LBL FK p g err s lo B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g err s lo B none nonmem hp positive he range msg path rep heap loc pre row.
    eapply from_ready; [exact path|exact (proj1 (proj2 (proj2 (proj2 msg))))|exact row|].
    eapply GzipMessageEntryA.reach_malloc with (AI := AI) (gz_defrep := gz_defrep) (gz_infrep := gz_infrep)
        (str_out := str_out) (aclientS := aclientS) (LOCPS := LOCPS) (s := s) (g := g) (p := p) (err := err)
        (L := L) (LB := LB) (LBL := LBL) (FK := FK) (st := st) (d := d) (lo := lo) (B := B);
        eassumption.
  Qed.
End Allocate.
