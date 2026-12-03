(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzDpostSeqAU.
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

Section GzErrorMsgPreMallocSAU.
  Context {rc : runConstT}.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.

  #[local] Abbreviation cpreS :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).

  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_LOC : @GzCallAU.GZA_LOCALE_WR rc psegsAUS AHEAPS RATPA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.

  Lemma gecdo_pre_mallocA :
    forall (D : Z) (L : alayout) (RNG : footprint) (m m1 m3 : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
           (W : list (Z * Z)),
      cpreS D GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK <= D ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK ->
      lo <= bv_unsigned sp - D ->
      munch W m m1 -> wmono psegsAUS m m1 ->
      GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 80) (bv_unsigned sp) X W ->
      mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp) ->
      GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) m1 m3 -> mem_inv psegsAUS m3 ->
      stk psegsAUS m3 lo (bv_unsigned sp - 80) ->
      cpreS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK 1 L RNG m3 st d LB LBL FK
        (Z_to_bv 64 (AddrAUS.f_gz_error + 248)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B.
  Proof.
    intros D L RNG m m1 m3 st d LB LBL FK ra sp tp fc lo B X W PRE HD HMP HLO MU1 WM1 WFX MI1 ST1 CHG MI3 ST3.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (proj1 ST1) as LO0.
    assert (SP80 : 80 <= bv_unsigned sp) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    assert (TK : 1 <= GzOpenS.GZERROR_TICKS) by (unfold GzOpenS.GZERROR_TICKS; lia).
     
    assert (P1 : cpreS (D - 80) GzOpenS.GZERROR_TICKS L RNG m1 st d LB LBL FK
                   (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B).
    { eapply (GzDpostSeqAU.gz_call_pre_push_wA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                W_AHEAP W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_LOC L1 L2 W_SYS W_ERRNO N_SYS N_ERRNO P_SYS P_ERRNO
                D GzOpenS.GZERROR_TICKS (D - 80) GzOpenS.GZERROR_TICKS L RNG m m1 st d LB LBL FK ra
                (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) sp tp fc (bv_unsigned sp - 80) lo B X W PRE).
      - lia.
      - lia.
      - lia.
      - lia.
      - replace (bv_unsigned sp - (bv_unsigned sp - 80)) with 80 by lia. reflexivity.
      - lia.
      - rewrite unsigned_lit by first [ lia | (split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity) ].
        vm_compute. reflexivity.
      - exact MU1.
      - exact WM1.
      - exact WFX.
      - exact MI1.
      - exact ST1. }
     
    assert (P2 : cpreS (D - 80) GzOpenS.GZERROR_TICKS L RNG m3 st d LB LBL FK
                   (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B).
    { apply (HPF (D - 80) GzOpenS.GZERROR_TICKS L RNG m1 m3 st d LB LBL FK _ _ tp fc lo B P1);
        [rewrite USP; lia | exact MI3 | rewrite USP; exact CHG]. }
     
    eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
              errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
              (D - 80) GzOpenS.GZERROR_TICKS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK 1 L RNG m3 m3
              st d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (AddrAUS.f_gz_error + 248))
              (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc (bv_unsigned sp - 80) lo B P2).
    - exact HMP.
    - rewrite USP. lia.
    - rewrite USP. lia.
    - lia.
    - rewrite USP. replace (bv_unsigned sp - 80 - (bv_unsigned sp - 80)) with 0 by lia. reflexivity.
    - lia.
    - rewrite unsigned_lit by first [ lia | (split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity) ].
      vm_compute. reflexivity.
    - rewrite USP. split; [exact (wmono_refl psegsAUS m3)| intros x _; reflexivity].
    - exact MI3.
    - exact ST3.
  Qed.

   
  Lemma gecdo_pre_push1A :
    forall (D : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
           (W : list (Z * Z)),
      cpreS D GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK <= D ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK ->
      lo <= bv_unsigned sp - D ->
      munch W m m1 -> wmono psegsAUS m m1 ->
      GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 80) (bv_unsigned sp) X W ->
      mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp) ->
      cpreS (D - 80) GzOpenS.GZERROR_TICKS L RNG m1 st d LB LBL FK
        (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B.
  Proof.
    intros D L RNG m m1 st d LB LBL FK ra sp tp fc lo B X W PRE HD HMP HLO MU1 WM1 WFX MI1 ST1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (proj1 ST1) as LO0.
    assert (SP80 : 80 <= bv_unsigned sp) by lia.
    assert (TK : 1 <= GzOpenS.GZERROR_TICKS) by (unfold GzOpenS.GZERROR_TICKS; lia).
    eapply (GzDpostSeqAU.gz_call_pre_push_wA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
              errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
              W_AHEAP W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_LOC L1 L2 W_SYS W_ERRNO N_SYS N_ERRNO P_SYS P_ERRNO
              D GzOpenS.GZERROR_TICKS (D - 80) GzOpenS.GZERROR_TICKS L RNG m m1 st d LB LBL FK ra
              (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) sp tp fc (bv_unsigned sp - 80) lo B X W PRE).
    - lia.
    - lia.
    - lia.
    - lia.
    - replace (bv_unsigned sp - (bv_unsigned sp - 80)) with 80 by lia. reflexivity.
    - lia.
    - rewrite unsigned_lit by first [ lia | (split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity) ].
      vm_compute. reflexivity.
    - exact MU1.
    - exact WM1.
    - exact WFX.
    - exact MI1.
    - exact ST1.
  Qed.

   
  Lemma gecdo_pre_malloc3A :
    forall (D : Z) (L : alayout) (RNG : footprint) (m3 : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (sp tp : word) (fc : bv 32) (lo B : Z),
      cpreS (D - 80) GzOpenS.GZERROR_TICKS L RNG m3 st d LB LBL FK
        (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B ->
      80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK <= D ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK ->
      lo <= bv_unsigned sp - D -> 80 <= bv_unsigned sp ->
      mem_inv psegsAUS m3 -> stk psegsAUS m3 lo (bv_unsigned sp - 80) ->
      cpreS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK 1 L RNG m3 st d LB LBL FK
        (Z_to_bv 64 (AddrAUS.f_gz_error + 248)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B.
  Proof.
    intros D L RNG m3 st d LB LBL FK sp tp fc lo B P2 HD HMP HLO SP80 MI3 ST3.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    assert (TK : 1 <= GzOpenS.GZERROR_TICKS) by (unfold GzOpenS.GZERROR_TICKS; lia).
    eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
              errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
              (D - 80) GzOpenS.GZERROR_TICKS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK 1 L RNG m3 m3
              st d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (AddrAUS.f_gz_error + 248))
              (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc (bv_unsigned sp - 80) lo B P2).
    - exact HMP.
    - rewrite USP. lia.
    - rewrite USP. lia.
    - lia.
    - rewrite USP. replace (bv_unsigned sp - 80 - (bv_unsigned sp - 80)) with 0 by lia. reflexivity.
    - lia.
    - rewrite unsigned_lit by first [ lia | (split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity) ].
      vm_compute. reflexivity.
    - rewrite USP. split; [exact (wmono_refl psegsAUS m3)| intros x _; reflexivity].
    - exact MI3.
    - exact ST3.
  Qed.
End GzErrorMsgPreMallocSAU.
