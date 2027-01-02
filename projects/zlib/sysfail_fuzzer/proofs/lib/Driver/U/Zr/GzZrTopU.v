(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrWU GzZrC0U GzZrC0bU GzZrC1bU GzZrC8mU GzZrC8U GzZrC9aU GzZrC9cU GzZrC0dU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Section ZeroTop.
  Context {rc : runConstT}.

  Lemma sys_wf_pre : forall D T m st (d : DS) LB LBL ra sp tp fc lo B, GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _]. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold sys_pre, sys_cells in SY.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    assumption.
  Qed.

  Variables (Dz Tz Dc Tc Di Ti : Z).
  Hypothesis HCOMP : GzZrC0bU.zcomp_at5 Dc Tc.
  Hypothesis HINIT : GzZrC0bU.zinit_at5 Di Ti.
  Hypothesis CNZ : GzZrC0U.CNZ_stmt.
  Hypothesis F2G8 : GzZrC0dU.F2G8_stmt.
  Hypothesis WANT8 : forall g, gz_wok g -> 8 <= gz_want g.
  Hypothesis HB : 48 <= Dz /\ 0 <= Dc /\ Dc + 48 <= Dz /\ 0 <= Di /\ Di + 48 <= Dz /\ 0 <= Tc /\ 0 <= Ti /\ Ti <= Tz
                  /\ 7 + Tc <= Tz.

  Theorem gz_zero_at : GzZrC0bU.zzero_at5 Dz Tz.
  Proof.
    destruct HB as (HDz & HDc0 & HDc & HDi0 & HDi & HTc & HTi & HTiz & HTcz).
    assert (HTz : 0 <= Tz) by lia.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g lo B Ha0 HW Hsk PRE.
    assert (Ea0 : a0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (GzZrC1bU.zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (RH & _ & _ & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (_ & _ & Hra & _ & HB47 & _ & _ & _ & Han & Hbud & _).
    pose proof (sys_wf_pre Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as SW.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
     
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik')) as Hpos.
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik'))
      as (_ & _ & Hbel).
    assert (Hsk64 : gz_skip g < 2^63).
    { pose proof Hr as Hr0. unfold gz_ranges, gz_s64 in Hr0. clear - Hr0.
      repeat match goal with H : _ /\ _ |- _ => destruct H end. lia. }
     
    assert (Hp : 0 < p) by (clear - Eka Hpos; lia).
     
    assert (P8 : p mod 8 = 0).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH
                    ltac:(apply in_or_app; right; exact Ik')) as (_ & A16 & _).
      clear - A16 Eka. lia. }
    assert (HPH : p + 248 <= 2^47) by (clear - Eka Hks Hbel AH; lia).
    assert (HLO : 0 <= lo) by (clear - HAT AL; lia).
    assert (HLS : lo + 48 <= bv_unsigned sp) by (clear - Hlo HDz; lia).
    assert (HSH : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (PSP : p + 248 <= bv_unsigned sp - 48) by (clear - Eka Hks Hbel HAT Hlo HDz; lia).
    assert (HbI : DState.d_alloc_n d + Ti < 2^31) by (clear - Hbud HTiz; lia).
    assert (Hb7 : DState.d_alloc_n d + 7 + Tc < 2^31) by (clear - Hbud HTcz; lia).
    assert (HbC : DState.d_alloc_n d + Tc < 2^31) by (clear - Hbud HTcz; lia).
    assert (Hb0 : DState.d_alloc_n d + 0 < 2^31) by (clear - Hbud HTz Han; lia).
    assert (HD0 : 0 <= Dz - 48) by (clear - HDz; lia).
    assert (HD1 : Dz - 48 + 48 <= Dz) by (clear; lia).
    assert (HskR : 0 < gz_skip g < 2^63) by (clear - Hsk Hsk64; lia).
    set (Q := GzZrC0bU.ZWPOST5 GzZrC0U.ZWH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d).
    set (ra1 := Z_to_bv 64 (AddrUS.f_gz_zero + 52)).
    destruct (Z.eq_dec (gz_size g) 0) as [Hs0|Hs0].
    -  
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (GzZrWU.zero_to_init ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _ Hp HPH Hs0 Hc
                L1 L2 L3 L4 ST HLO HLS HSH (or_introl PSP) MI P8).
      intros m1 j FR1 ST1 MU1 WM1 MI1 _.
      pose proof (GzZrC9aU.zpre_push Dz Tz (Dz - 48) 0 m m1 st d LB LBL ra ra1 sp tp fc lo B PRE HD0 HD1 HTz
                    Hb0 GzZrC8U.ra44_even MU1 WM1 MI1 ST1) as PRE1.
      destruct (GzZrC9cU.inv_init Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz ra1 PRE1 HTz MU1 WM1
                  HW MI1 ST1 FR1) as (INV1 & HW1).
      exact (GzZrC8U.zfrom_init Dc Tc Di Ti HCOMP HINIT CNZ F2G8 WANT8 HTc gp tp s4 s5 s6 s7 s8 s9 s10 s11 sp p LB lo B
               Hp HPH Q (GzZrC9cU.INVC Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_mi Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_heap Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_ids Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_store Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz ra1 PRE1)
               (fun m' st' d' LBL' fc' g' ra' INV' Hb Hra' =>
                  GzZrC9cU.inv_pre Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1 Dc Tc m' st' d' LBL' fc' g' ra'
                    HDc0 HDc HTc INV' Hb Hra')
               (GzZrC9cU.inv_post Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz)
               (GzZrC9cU.inv_exit Dz Tz m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz MU1 WM1
                  s4 s5 s6 s7 s8 s9 s10 s11)
               (GzZrC9cU.inv_store_in Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz ra1 PRE1)
               (fun m' st' d' LBL' fc' g' ra' INV' Hb Hra' =>
                  GzZrC9cU.inv_pre Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1 Di Ti m' st' d' LBL' fc' g' ra'
                    HDi0 HDi HTi INV' Hb Hra')
               g m1 st d LBL fc t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 F INV1 HW1 Hs0 HskR
               HbI Han Hb7 SW).
    -  
      pose proof (proj1 (proj1 Hwh)) as W. pose proof (GzZrC8mU.wok_want g W) as HWt.
      unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
      destruct (W10 Hs0) as (Esw & _).
      assert (Hsz : 0 < gz_size g < 2^31) by (clear - Esw HWt; lia).
      assert (Hsz8 : 8 <= gz_size g < 2^31)
        by (pose proof (WANT8 g (proj1 (proj1 Hwh))) as HW8; clear - Esw HWt HW8; lia).
      apply (GzZrC8mU.zero_noinit g d st Q _ Hs0).
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (GzZrWU.zero_entry_sized ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _ Hp HPH
                Hsz Hc L1 L2 L3 L4 ST HLO HLS HSH (or_introl PSP) MI P8).
      intros m1 j a0' FR1 ST1 MU1 WM1 MI1 _.
      pose proof (GzZrC9aU.zpre_push Dz Tz (Dz - 48) 0 m m1 st d LB LBL ra ra1 sp tp fc lo B PRE HD0 HD1 HTz
                    Hb0 GzZrC8U.ra44_even MU1 WM1 MI1 ST1) as PRE1.
      destruct (GzZrC9cU.inv_init Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz ra1 PRE1 HTz MU1 WM1
                  HW MI1 ST1 FR1) as (INV1 & HW1).
      exact (GzZrC8U.zfrom52 Dc Tc HCOMP CNZ F2G8 HTc gp tp s4 s5 s6 s7 s8 s9 s10 s11 sp p LB lo B
               Hp HPH Q (GzZrC9cU.INVC Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_mi Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_heap Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_ids Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1)
               (GzZrC9cU.inv_store Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz ra1 PRE1)
               (fun m' st' d' LBL' fc' g' ra' INV' Hb Hra' =>
                  GzZrC9cU.inv_pre Dz d LB LBL ra sp tp lo B p g s0 s1 s2 s3 j m1 Dc Tc m' st' d' LBL' fc' g' ra'
                    HDc0 HDc HTc INV' Hb Hra')
               (GzZrC9cU.inv_post Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz)
               (GzZrC9cU.inv_exit Dz Tz m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz MU1 WM1
                  s4 s5 s6 s7 s8 s9 s10 s11)
               (GzZrC9cU.inv_store_in Dz Tz m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 j m1 PRE HDz ra1 PRE1)
               g m1 st d LBL fc ra t0 t1 t2 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 F INV1 HW1 Hsz8
               HskR HbC Han SW).
  Qed.
End ZeroTop.
