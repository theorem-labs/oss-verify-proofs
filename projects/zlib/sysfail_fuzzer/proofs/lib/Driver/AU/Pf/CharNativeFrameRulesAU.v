(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzWriteRun LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AFake_iface.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU.
#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
Local Notation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation shadow_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
Local Notation stk_shz0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0.
Local Notation stk_shw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.stk_shw.
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
Local Notation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
Section CharNativeFrameRulesAU.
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
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
  #[local] Notation cpreA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation blocksA := GzCallAU.gz_blocksA.
  Definition gz_fk_okA (L : alayout) (lo sp : Z) (W : list (Z * Z)) : Prop :=
    Forall (fun iv => (lo <= fst iv /\ snd iv <= sp)
                      \/ (al_fake L <= fst iv /\ snd iv <= al_fake L + FAKESZ)
                      \/ (shadow_of (al_fake L) <= fst iv /\ snd iv <= shadow_of (al_fake L) + FAKESZ / 8)) W.
  
  Definition GZA_RAUXV_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (B : Z),
      rauxv_okA m B -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 -> sp <= B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> rauxv_okA m' B.
  
  Definition GZA_SCHED_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (d : DSA),
      sched_rep m d -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> sched_rep m' d.
  
  Definition GZA_SYS_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (z : SysState.sysS),
      sys_cellsA m z -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> sys_cellsA m' z.
  
  Definition GZA_ERRNO_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp errv : word),
      rw_cells psegsAUS m (errno_addrA tp) [C4 errv] -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> tp = Z_to_bv 64 RATPA ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      rw_cells psegsAUS m' (errno_addrA tp) [C4 errv].
  
  Definition GZA_RT_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      rt_cellsS m -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> rt_cellsS m'.
  
  Definition GZA_GLOB_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      glob_shzS m -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> glob_shzS m'.
  
  Definition GZA_STKSH_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (D : Z),
      stk_shz0 psegsAUS m sp D -> stk_shw psegsAUS m sp D -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> lo <= sp - D ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      stk_shz0 psegsAUS m' sp D /\ stk_shw psegsAUS m' sp D.
  
  Definition GZA_LOCALE_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      GzLocaleP.LOCALE_OK psegsAUS m (Z_to_bv 64 RATPA) -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      GzLocaleP.LOCALE_OK psegsAUS m' (Z_to_bv 64 RATPA).

  
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis FK_RAUXV : GZA_RAUXV_FKWR.
  Hypothesis FK_SCHED : GZA_SCHED_FKWR.
  Hypothesis FK_SYS : GZA_SYS_FKWR.
  Hypothesis FK_ERRNO : GZA_ERRNO_FKWR.
  Hypothesis FK_RT : GZA_RT_FKWR.
  Hypothesis FK_GLOB : GZA_GLOB_FKWR.
  Hypothesis FK_STKSH : GZA_STKSH_FKWR.
  Hypothesis FK_LOCALE : GZA_LOCALE_FKWR.
  Lemma fk_pre_keepA : forall (D TICKS : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK FK' : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (W : list (Z * Z)),
    cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo (bv_unsigned sp) W ->
    AHEAPS L RNG (psa_m st) (blocksA LB LBL FK') m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    cpreA D TICKS L RNG m' st d LB LBL FK' ra sp tp fc lo B.
  Proof.
    intros D TICKS L RNG m m' st d LB LBL FK FK' ra sp tp fc lo B W Hpre MU WM OK AH' MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    pose proof (L2 _ _ _ _ _ P7) as EC.
    set (spz := bv_unsigned sp) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
    destruct (FK_STKSH L RNG _ _ m m' lo spz W D P13 P14 P1 P9 S47 LD MU WM OK) as [E1 E2].
    assert (SC1 : sys_cellsA m' (DslZlibS.zt_sys (DState.d_t d)))
      by exact (FK_SYS L RNG _ _ m m' lo spz W _ SC P1 P9 S47 MU WM OK).
    assert (EC1 : rw_cells psegsAUS m' (errno_addrA tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))])
      by exact (FK_ERRNO L RNG _ _ m m' lo spz W tp _ EC P1 P9 S47 X1 MU WM OK).
    assert (LOC1 : GzLocaleP.LOCALE_OK psegsAUS m' tp).
    { rewrite X1 in *. exact (FK_LOCALE L RNG _ _ m m' lo spz W X6 P1 P9 S47 MU WM OK). }
    split.
    - split; [exact AH'|]. split; [exact P2|]. split; [exact P3|].
      split; [exact (FK_RAUXV L RNG _ _ m m' lo spz W B P4 P1 P9 S47 P5 MU WM OK)|]. split; [exact P5|].
      split; [exact (N_SYS D D m m' _ _ sp tp lo P6 SC1 ST' MI' ltac:(lia))|].
      split; [exact (N_ERRNO D D m m' sp tp _ _ P7 EC1 ltac:(lia))|].
      split; [exact (FK_SCHED L RNG _ _ m m' lo spz W d P8 P1 P9 S47 MU WM OK)|]. split; [exact P9|].
      split; [exact MI'|].
      split; [exact (FK_RT L RNG _ _ m m' lo spz W P11 P1 P9 S47 MU WM OK)|].
      split; [exact (FK_GLOB L RNG _ _ m m' lo spz W P12 P1 P9 S47 MU WM OK)|].
      split; [exact E1|]. split; [exact E2|]. split; [exact P15 | exact P16].
    - split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|].
      split; [exact LOC1|]. exact (conj X7 (conj X8 (conj X9 (conj X10 (conj X11 (conj X12 (conj X13 X14))))))).
  Qed.

  
End CharNativeFrameRulesAU.
