(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDriverInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzPutSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemWriteBindingA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require NativeWriteSpecA PinnedSequenceA LocPin0SA LocPin0InstSA GzBufAsanKeepA GzPostFoldA GzFpKeepSA GzRclientLawsA GzAclientDownA GzKeepTransA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WriterClientA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterDirectA PublicWriteModelA GzErrorCaseStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzWriteRunNoWf.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzReadSA ZliftSKitA GzWriteDSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsNrPfA GzAvailIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteLeafPfA GzWriteFPfA GzWriteIdleWalk2A GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzDpostSeqA ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePf2A GzWriteWPreWalkA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).

#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PublicWriteBindingA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA GzCallInstSA GzWDepthBindA GzStackDepthsSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.

Section Entry.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation gd := GzRepsCA.gz_defrepCA.
  #[local] Abbreviation gi := GzRepsCA.gz_infrepCA.
  #[local] Abbreviation gr := GzRhinvCA.gz_rhinvCA.
  #[local] Abbreviation state_blocks d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
  #[local] Abbreviation handle := (GzWriteSA.gz_ahandleA gd gi gr).
  #[local] Abbreviation depth := (GzPutSA.GZFWRITE_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation entry_pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (GzCallInstSA.gzc_AHEAPA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation wpost := (@GzWriteSA.gz_w_postA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
     GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
     GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation keep := (GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
        GzCallInstSA.gzc_sys_fpA (GzCallInstSA.gzc_aclientA AI)).
  Definition entry : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf sz ni : Z) (src : list Z) (lo B : Z),
      let len:=sz*ni in bv_unsigned a3=p -> 0<p -> bv_unsigned a0=buf -> bv_unsigned a1=sz -> bv_unsigned a2=ni -> (len<2^64 -> len<2^31) ->
      handle m d LBL p g ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 ->
         0 < buf /\ bytes_at psegsAS m buf (zbytes src) /\ len <= Z.of_nat (length src) /\ Forall (fun b => 0 <= b < 256) src
         /\ keep (GzCallA.gz_blocksA LB LBL FK) sp tp buf (Z.of_nat(length src))
         /\ (buf < AddrAS.img_hi ->
             buf + len <= AddrAS.img_hi
             /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
                  (forall (LBs : list ablock) (s : Z),
                     (GzCallInstSA.gzc_aclientA AI) LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a))
                  \/ (forall mm : mem, GzCallInstSA.gzc_glob_shzA mm ->
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAS mm
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a) 1))
         /\ TrampSysStmt2SA.buf_asanA m RNG buf len
         /\ (forall x, buf <= x < buf + Z.of_nat(length src) -> ~ GzStateBlkA.gzfpA (state_blocks d LBL) p g x)) ->
      (0 < len < 2 ^ 31 -> GzipDriverInputA.permitted AL buf len) ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX) ->
      (gz_size g = 0 -> 2 * gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX) ->
      GzipPrintShadowA.prefix_clean m -> (LocPin0SA.gz_locale_pin0A psegsAS AciLocaleSA.LOCP_SA) m tp ->
      entry_pre depth GzPutSA.GZFWRITE_TICKS_A AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG ((GzPutSA.gzfwrite_zA resv) g buf src sz ni d) st
        (wpost depth handle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p
           m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzfwrite) fc None m (seg_rom psegsAS)).
  Theorem call (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv) (errors:ItemWriteBindingA.error_spec resv) : entry.
  Proof.
    intros until B. intros len P P0 BUF SIZ NI SMALL H SRC origin POS SIZE PREFIX PIN PRE.
    assert (S0:0<=sz) by (rewrite <-SIZ;apply (proj1 (bv_unsigned_in_range 64 a1))).
    assert (N0:0<=ni) by (rewrite <-NI;apply (proj1 (bv_unsigned_in_range 64 a2))).
    assert (nonneg:0<=len) by (unfold len;apply Z.mul_nonneg_nonneg;assumption).
    pose proof (GzipRuntimePinA.make_pin _ _ _ _ PIN PREFIX) as runtime.
    destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [MODE|MODE].
    2:{ eapply (ItemWriteBindingA.wrong_mode resv);eassumption. }
    destruct (Z.eq_dec (gz_again g) 0) as [AG|AG].
    1:destruct (Z.eq_dec (gz_err g) ZIface.Z_OK) as [E|E].
    2:{ eapply (ItemWriteBindingA.sticky resv);eassumption. }
    1:assert (GO:gz_err g=ZIface.Z_OK \/ gz_again g<>0) by (now left).
    2:assert (GO:gz_err g=ZIface.Z_OK \/ gz_again g<>0) by (now right).
    all:destruct (Z_lt_ge_dec len (2^64)) as [LOW|HIGH].
    all:try (eapply (ItemWriteBindingA.sentinel resv errors);eassumption || lia).
    all:destruct (Z.eq_dec len 0) as [Z|NZ].
    all:try (eapply (ItemWriteBindingA.zero resv);eassumption).
    all:assert (R:0<len<2^31) by (pose proof (SMALL LOW);lia);destruct (SRC MODE R) as (BP & BY & LS & BS & KEPT & HULL & BA & SEP);
      eapply (ItemWriteBindingA.positive resv comp init);first [eassumption|exact (origin R)|exact (POS MODE R)].
  Qed.
End Entry.
