(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzRepsC GzCallConcP GzZrC0 GzCompAtCP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC0b GzZrC1b GzZrC9a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCompGenP GzCompAt5P GzCompBody5P GzCompAtCPg GzCompBodyTopP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation ZCPOSTCP := (GzWriteS.gz_c_post_c PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                                     GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap
                                     GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
                                     GzRepsC.gz_defrepC GzRepsC.gz_infrepC).

Section GzCompBridgeP.
  Context {rc : runConstT}.

   
  Lemma zcomp_body_at5_of_c : forall D T, @GzCompAtCP.zcomp_body_at5_c rc D T -> @GzCompBody5P.zcomp_body_at5 rc D T.
  Proof.
    intros D T H ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 f1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
      t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B HF1 HFL HW HS HINB HE2 PRE MU WM MI STK RW.
    pose proof HW as (_ & _ & _ & (WW & _) & _).
    eapply implM_mono.
    - apply (H ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 f1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
               t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B HF1 HFL
               (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW) HS).
      + intros a Ea Pa. exfalso. exact (GzCompAtCPg.wok_gpat0P g a (proj1 WW) Ea Pa).
      + intros a Ea _. exact (GzCompAtCPg.wok_gpat_sized g a (proj1 WW) HS Ea).
      + exact HE2.
      + exact PRE.
      + exact MU.
      + exact WM.
      + exact MI.
      + exact STK.
      + exact RW.
    - intros [[[r g'] x] d'] st' ms' HQ.
      unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HQ.
      unfold GzZrC0b.ZCPOST5, GzZrC0b.ZWPOST5.
      destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & LBL'
                      & E & CP & BK & LK & (_ & BF & STR & _ & _ & IBK)).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m', LBL'.
      exact (conj E (conj CP (conj BK (conj LK (conj (STR HW) (conj BF IBK)))))).
  Qed.

   
  Lemma zcomp_at5_bufs_of_body : forall D T Db Tb, @GzCompAtCP.zcomp_body_at5_c rc Db Tb -> 0 <= Db <= D -> 0 <= Tb <= T ->
    96 <= D -> @GzCompAt5P.zcomp_at5_bufs rc D T.
  Proof.
    intros D T Db Tb HBODYC [HDb0 HDb] [HTb0 HTb] HD96.
    unfold GzCompAt5P.zcomp_at5_bufs.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g flush ext lo B Ha0 Ha1 HFL HWs Hsn HINB HE2 PRE.
    pose proof HWs as (_ & _ & _ & (WWs & _) & _).
    pose proof (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HWs) as HW.
    assert (HE1 : GzCompAtCP.zinbuf_c m d LB LBL sp tp p g ext).
    { intros a Ea Pa. exfalso. exact (GzCompAtCPg.wok_gpat0P g a (proj1 WWs) Ea Pa). }
    assert (HAt0 : forall a, gz_next_in g = GpAt a -> gz_avail_in g = 0 -> a = 0).
    { intros a Ea _. exact (GzCompAtCPg.wok_gpat_sized g a (proj1 WWs) Hsn Ea). }
    eapply implM_mono.
    - assert (Ea0 : a0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
      pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
      pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
      destruct (GzZrC1b.zcpre_mem D T m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
      pose proof PRE as [DP XP]. destruct DP as (RH & LR0 & ND0 & _ & HSPB & _ & _ & _ & HAT & _).
      destruct XP as (Etp & HSP16 & Hra & _ & HB47 & _ & _ & _ & Han & Hbud & _ & IDS0).
      pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
      pose proof HS as (k & Ek & Eka & Hks).
      pose proof HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
      rewrite Ek in Ek'. injection Ek' as <-.
      pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik')) as Hpos.
      destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik'))
        as (_ & _ & Hbel).
      assert (Hp : 0 < p) by (clear - Eka Hpos; lia).
      assert (HPH : p + 248 <= 2^47) by (clear - Eka Hks Hbel AH; lia).
      assert (HLO : 0 <= lo) by (clear - HAT AL; lia).
      assert (HLS : lo + 96 <= bv_unsigned sp) by (clear - Hlo HD96; lia).
      assert (HSH : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
      assert (PSP : p + 248 <= bv_unsigned sp - 96) by (clear - Eka Hks Hbel HAT Hlo HD96; lia).
      pose proof (proj1 (proj1 Hwh)) as WK.
      assert (Hsz : 0 < gz_size g < 2^31).
      { unfold GzWokC.gz_wokc in WK. destruct WK as (_ & HW8 & HW2 & _ & _ & _ & _ & _ & _ & HNZ).
        destruct (HNZ Hsn) as (Eszw & _). clear - Eszw HW8 HW2. lia. }
      assert (PREb : GzZrC0.ZCPRE Db Tb m st d LB LBL ra sp tp fc lo B).
      { exact (GzZrC9a.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (fun _ => False) st d m LBL fc PRE
                 (GzZrC1b.cpost_refl D T m st d LB LBL ra sp tp fc lo B (fun _ => False) PRE ltac:(lia))
                 (fun a H => False_ind _ H) HDb Hra eq_refl eq_refl (Z.le_refl _) ltac:(clear - Hbud HTb HTb0; lia)). }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g ext flush d) st
                                         (ZCPOSTCP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (GzCompGenP.comp_entry_sized ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _ Hp HPH Hsz Hc L1 L2 L3 L4 ST
               HLO HLS HSH (or_introl PSP) MI).
      intros m' j a0' FR ST' MU WM MI' _.
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in FR, ST' |- * by lia.
      exact (HBODYC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 a1 a0' a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 F fc m m' j st d LB LBL p g flush ext lo B
               Ha1 HFL HW Hsn HE1 HAt0 HE2 PREb MU WM MI' ST' FR).
    - intros [[[r g'] x] d'] st' ms' HQ.
      unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HQ.
      unfold GzZrC0b.ZCPOST5, GzZrC0b.ZWPOST5.
      destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & LBL'
                      & E & CP & BK & LK & (_ & BF & STR & _ & _ & IBK)).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m', LBL'.
      exact (conj E (conj CP (conj BK (conj LK (conj (STR HWs) (conj BF IBK)))))).
  Qed.

   
  Theorem zcomp_at5_bufs_ok : forall D T, 16576 <= D -> 1 <= T -> @GzCompAt5P.zcomp_at5_bufs rc D T.
  Proof.
    intros D T HD HT.
    apply (zcomp_at5_bufs_of_body D T D 1 (@GzCompBodyTopP.zcomp_body_at5_c_ok rc D 1 HD (Z.le_refl 1))); lia.
  Qed.

   
  Theorem zcomp_body_at5_ok : forall D T, 16576 <= D -> 1 <= T -> @GzCompBody5P.zcomp_body_at5 rc D T.
  Proof.
    intros D T HD HT. apply zcomp_body_at5_of_c. exact (@GzCompBodyTopP.zcomp_body_at5_c_ok rc D T HD HT).
  Qed.
End GzCompBridgeP.
