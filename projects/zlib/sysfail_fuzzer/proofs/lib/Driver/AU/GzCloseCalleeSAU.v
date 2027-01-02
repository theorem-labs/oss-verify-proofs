(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzOpenSAU GzHandleSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzCloseCalleeSAU.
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
  Variable RESV : list (Z * Z).
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variables (FREE_DEPTH_SAU IEND_DEPTH_SAU GZERRN_DEPTH_SAU : Z).

   
  Definition cpreA (D TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) : Prop :=
    @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
      errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B.
  Definition cpostA (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (X : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32)
      (B : Z) (RNG' : footprint) : Prop :=
    @GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.

   
  #[local] Abbreviation bmapD d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

  

  Definition freed_postA (d d' : DSA) (LBL LBL' : list ablk3) (F : list N) : Prop :=
    d' = DState.sd_blocks d (DState.d_blocks d')
    /\ (forall x, ZHooksD.blk_lookup x (DState.d_blocks d')
                  = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x (DState.d_blocks d))
    /\ (forall k, In k LBL -> (forall b, In b F -> bmapD d LBL b <> Some k) -> In k LBL')
    /\ (forall x k, ~ In x F -> bmapD d LBL x = Some k -> bmapD d' LBL' x = Some k).

   
  Definition ids_listedA (d : DSA) (LBL : list ablk3) (F : list N) : Prop :=
    NoDup F
    /\ forall b, In b F -> ZHooksD.blk_lookup b (DState.d_blocks d) <> None
                           /\ exists k, bmapD d LBL b = Some k /\ In k LBL.

  

  Definition callee_postA (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout)
      (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (m : mem) (d : DSA) (X : Z -> Prop)
      (F : list N) (R : mem -> Prop) {A : Type} : (A * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '(_, d') := res in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS)
      /\ cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'
      /\ freed_postA d d' LBL LBL' F
      /\ R m'.

   
   
   
  Definition free_spec_zSAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (b : N) (k : ablk3) (lo B : Z),
      ids_listedA d LBL [b] -> bmapD d LBL b = Some k ->
      bv_unsigned a0 = LibBlkMapA.ab3_addr k ->
      bv_unsigned s0 <= bv_unsigned sp ->
      In [ABase.AFREE_PC; bv_unsigned ra] (ABase.al_U L) ->
      4096 <= bv_unsigned ra -> bv_unsigned ra <> ABase.AFREE_PC ->
      cpreA FREE_DEPTH_SAU 0 L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => ZHooksS.gh_free hk b) d) st
        (callee_postA FREE_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
           (GzStateBlkA.gz_blks_fpA (bmapD d LBL) [b]) [b] (fun _ => True))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ABase.AFREE_SYM) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS)).

   
   
   
  Definition free_spec_zSAU_stmtF : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (b : N) (k : ablk3) (lo B : Z),
      ids_listedA d LBL [b] -> bmapD d LBL b = Some k ->
      bv_unsigned a0 = LibBlkMapA.ab3_addr k ->
      bv_unsigned s0 <= bv_unsigned sp ->
      In [ABase.AFREE_PC; bv_unsigned ra] (ABase.al_U L) ->
      4096 <= bv_unsigned ra -> bv_unsigned ra <> ABase.AFREE_PC ->
      cpreA FREE_DEPTH_SAU 0 L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => ZHooksS.gh_free hk b) d) st
        (fun res st' RNG' ms' =>
           callee_postA FREE_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
             (GzStateBlkA.gz_blks_fpA (bmapD d LBL) [b]) [b] (fun _ => True) res st' RNG' ms'
           /\ ms_fregs ms' = F)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ABase.AFREE_SYM) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS)).

   
  Lemma free_F_plainAU : free_spec_zSAU_stmtF -> free_spec_zSAU_stmt.
  Proof.
    intros H. unfold free_spec_zSAU_stmt. intros. unfold ImplA.implMDA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono; [eapply H; eassumption|].
    intros p RNG' ms' HQ. exact (proj1 HQ).
  Qed.
End GzCloseCalleeSAU.
