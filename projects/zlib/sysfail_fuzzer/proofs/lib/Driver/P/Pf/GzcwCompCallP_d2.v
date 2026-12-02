(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzRunS GzRunFacts GzWriteRun GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzWriteS AddrPS GzKeepSeqP GzZrC0 GzZrC0b
  GzZrC1 GzZrC5d GzZrC8 GzZrC9h GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzcwSeqP_d1 GzcwSeq2P_d1 GzcwSeq3P_d2 GzcwInvP_d2 GzCompAt5P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

 
Lemma wok_gpat_all : forall g a, gz_wok g -> gz_next_in g = GpAt a -> gz_avail_in g = 0.
Proof.
  intros g a W E. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & H0 & _).
  destruct (Z.eq_dec (gz_size g) 0) as [Z0|Z0].
  - exact (proj2 (proj2 (proj2 (H0 Z0)))).
  - exact (GzZrC8.wok_gpat g a W Z0 E).
Qed.

Section CwComp.
  Context {rc : runConstT}.
  Variables (Dc Tc Dcb Tcb : Z).
  Hypothesis HCOMP : GzZrC0b.zcomp_at5 Dc Tc.
  Hypothesis HCOMPB : GzCompAt5P.zcomp_at5_bufs Dcb Tcb.
  Hypothesis CRES : GzcwSeq2P_d1.comp_res_stmt.
  Hypothesis HBc : 0 <= Dc /\ Dc + 32 <= GzCloseS.GZCLOSE_STACK_S /\ 0 <= Dcb /\ Dcb + 32 <= GzCloseS.GZCLOSE_STACK_S
                   /\ 0 <= Tc /\ 0 <= Tcb /\ 7 + Tc <= GzCloseM.GZCLOSE_TICKS_S /\ 8 + Tcb <= GzCloseM.GZCLOSE_TICKS_S.
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem).
  Hypothesis PRE0 : GzZrC0.ZCPRE GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HPR : 0 <= p < 2 ^ 64.
  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -32)).
  #[local] Notation INV := (GzcwInvP_d2.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1).
  Variable Q : Z * DS -> PState -> machine_state -> Prop.

  Lemma cw_comp_call : forall (raC : word) (ret0 : Z) (g1 : gzst) (mC : mem) (stC : PState) (dC : DS)
      (LBLC : list block) (fcC : bv 32) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FC : bvmap 5 word),
    INV mC stC dC LBLC fcC g1 -> GzZrC0.ZWH mC dC LBLC p g1 ->
    bv_unsigned raC mod 2 = 0 ->
    DState.d_alloc_n dC <= DState.d_alloc_n d0 + (if gz_size g1 =? 0 then 7 else 8) ->
    (forall (r : Z) (g2 : gzst) (dR : DS) (stR : PState) (mR : mem) (LBLR : list block) (fcR : bv 32)
            (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word) (FR' : bvmap 5 word),
       INV mR stR dR LBLR fcR g2 -> GzZrC0.ZWH mR dR LBLR p g2 -> (r = 0 \/ r = -1) ->
       gz_self g2 = gz_self g1 ->
       (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n dC <= Z.of_N b) ->
       (GzStateS.gz_s32 (gz_err g1) -> GzStateS.gz_s32 (gz_err g2)) ->
       DState.d_alloc_n dC <= DState.d_alloc_n dR ->
       DState.d_alloc_n dR <= DState.d_alloc_n dC + (if gz_size g1 =? 0 then 8 else 1) ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => GzcwSeqP_d1.cw_k2 (if r =? -1 then gz_err g2 else ret0) g2 hk) dR) stR Q
         (MS (mkR raC spk gp tp u0 u1 u2 (Z_to_bv 64 p) (Z_to_bv 64 ret0) (Z_to_bv 64 r) ua1 ua2 ua3 ua4 ua5 ua6 ua7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             FR' (ret_pc raC) fcR None mR (seg_rom PS))) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzcwSeqP_d1.cw_k1 ret0 g1 hk) dC) stC Q
      (MS (mkR raC spk gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 ret0) (Z_to_bv 64 p) (Z_to_bv 64 4) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FC (Z_to_bv 64 AddrPS.f_gz_comp) fcC None mC (seg_rom PS)).
  Proof.
    intros raC ret0 g1 mC stC dC LBLC fcC t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FC INV1 HW1 Hra HTK K.
    destruct HBc as (HDc0 & HDc & HDb0 & HDb & HTc0 & HTb0 & HTc & HTb).
    assert (T15 : GzCloseM.GZCLOSE_TICKS_S = 15) by reflexivity.
    assert (S20 : GzCloseS.GZCLOSE_STACK_S = 20480) by reflexivity.
    pose proof PRE0 as [_ (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & ATK & _)].
    pose proof HW1 as (Hmd & Hrep & Hhv & Hwh & HIH).
    assert (WW1 : GzWriteRun.gz_wokw g1) by exact (proj1 Hwh).
    destruct (GzcwInvP_d2.invw_ids _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1) as (ND1 & LT1).
    destruct (GzZrC9h.zwh_blks mC dC LBLC p g1 HW1) as (NDG & INCG).
    pose proof INV1 as (_ & _ & _ & _ & _ & _ & _ & AN1 & _).
    assert (TR : DState.d_alloc_n dC + 8 < 2^32) by (destruct (gz_size g1 =? 0); lia).
    assert (EXT1 : forall a, gz_next_in g1 = GpAt a -> 0 < gz_avail_in g1 -> False)
      by (intros a E Hlt; pose proof (wok_gpat_all g1 a (proj1 WW1) E); lia).
    apply (GzcwSeq3P_d2.cw_comp_seq_r2 CRES ret0 g1 dC stC Q _
             (GzZrC0b.ZCPOST5 raC spk gp tp (Z_to_bv 64 p) (Z_to_bv 64 ret0) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBLC lo B p
                mC g1 dC)
             WW1 NDG INCG ND1 LT1 ltac:(lia) TR).
    -  
      destruct (Z.eqb_spec (gz_size g1) 0) as [Z1|Z1].
      + cbv iota in HTK.
        exact (HCOMP raC spk gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 ret0) (Z_to_bv 64 p) (Z_to_bv 64 4) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FC fcC mC stC dC LB LBLC p g1 4 [] lo B
                 ltac:(apply unsigned_lit; lia) eq_refl ltac:(lia) HW1
                 ltac:(intros a E Hlt; exfalso; exact (EXT1 a E Hlt)) (fun _ => eq_refl)
                 (GzcwInvP_d2.invw_pre GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1
                    Dc Tc mC stC dC LBLC fcC g1 raC HDc0
                    ltac:(lia) HTc0 INV1 ltac:(lia) Hra)).
      + cbv iota in HTK.
        exact (HCOMPB raC spk gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 ret0) (Z_to_bv 64 p) (Z_to_bv 64 4) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FC fcC mC stC dC LB LBLC p g1 4 [] lo B
                 ltac:(apply unsigned_lit; lia) eq_refl ltac:(lia) HW1 Z1
                 ltac:(intros a E Hlt; exfalso; exact (EXT1 a E Hlt)) (fun _ => eq_refl)
                 (GzcwInvP_d2.invw_pre GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1
                    Dcb Tcb mC stC dC LBLC fcC g1 raC HDb0
                    ltac:(lia) HTb0 INV1 ltac:(lia) Hra)).
    -  
      intros r g2 ext' es d1 st1 ms1 Hw RES EV OK REM SELF Ent Ean Esc1 Ecf1 HQ1.
      unfold GzZrC0b.ZCPOST5, GzZrC0b.ZWPOST5 in HQ1. cbv beta iota in HQ1.
      destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                       & Ems & CP & BK & LK & HW2 & BUFK & IBK).
      subst ms1.
      pose proof Hw as (WW2 & PERM & Eself & S32). cbn [snd] in WW2, PERM, Eself, S32.
      assert (BREL : forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n dC <= Z.of_N b).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (GzZrC5d.kept_fresh es (DState.d_alloc_n dC) (gz_blks g1) b0 ltac:(lia)
                 ltac:(destruct (gz_size g1 =? 0); lia) EV Hb0). }
      assert (AM : DState.d_alloc_n dC <= DState.d_alloc_n d1).
      { rewrite Ean. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n dC) ltac:(lia)
                   ltac:(destruct (gz_size g1 =? 0); lia)). lia. }
      assert (AB : DState.d_alloc_n d1 <= DState.d_alloc_n dC + (if gz_size g1 =? 0 then 8 else 1)).
      { rewrite Ean. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n dC)
                   ltac:(lia) ltac:(destruct (gz_size g1 =? 0); lia)). destruct (gz_size g1 =? 0); lia. }
      pose proof (GzcwInvP_d2.invw_post GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp tp fc0
                    lo B p g0 s0 s1 j m1 PRE0 ltac:(lia)
                    mC stC dC LBLC fcC m2 st1 d1 LBL2 fc' g1 g2 INV1 CP BK LK OK REM SELF HW2 Eself BREL Esc1 Ecf1 AM)
        as INV2.
      exact (K r g2 d1 st1 m2 LBL2 fc' u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV2 HW2 RES Eself BREL S32
               AM AB).
  Qed.
End CwComp.
