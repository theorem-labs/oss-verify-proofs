(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFkwrInstA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeMemoryA CharNativePostA CharNestedRulesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.

From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg TrampSysStmtSA RTlsA SchedRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzPrintfFkA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Section FkwrA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  
  Variables top fake:Z.
  Definition gzv_fk_safeA (sp a : Z) : Prop :=
    a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= a /\ sp <= a)
    \/ (exists y, (0 <= y < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= y < 2 ^ 47 /\ (fake<>0 \/ y<top-64)) /\ a = AsanEmbed.shad y).

  Lemma gzv_fk_outsideA : forall L RNG s LBs m lo sp W,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + GzCallA.GZA_PAGE <= lo ->
    CharNestedRulesA.gz_fk_okA top fake L lo sp W -> forall a, gzv_fk_safeA sp a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof.
    intros L R st bs m lo sp W HP LOW (ROOM & TOP & SP & ALIGN & ->) a SAFE.
    pose proof (@RunDraw.atop_range rc) as ATR. change (RunConst.ATOP+4096<=lo) in LOW.
    assert (basic:GzFkwrInstA.gzv_fk_safeA sp a).
    { destruct SAFE as [C|[C|(y & [C|[C _]] & E)]];[left|right;left|right;right;exists y|right;right;exists y];tauto. }
    pose proof (GzFkwrInstA.gzv_fk_outsideA AI L R st bs m lo sp _ HP LOW (CharNativePostA.clean L lo sp) a basic) as DATA.
    unfold CharNativeMemoryA.entered. destruct (Z.eq_dec fake 0) as [->|N].
    - rewrite Z.eqb_refl. unfold CharNativeMemoryA.windows,CharNativeMemoryA.ranges.
      unfold CharNativeMemoryA.completed in DATA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd] in DATA |- *.
      assert (EX:a<shadow_of (top-64) \/ shadow_of (top-64)+8<=a).
      { destruct SAFE as [LOWER|[[UPPER ABOVE]|(y & [Y|[Y MORE]] & ->)]].
        - left. unfold ABase.AIMG_HI in LOWER. unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
        - right. unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
        - left. unfold ABase.AIMG_HI in Y. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB. rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
        - destruct MORE as [F|D];[contradiction|]. left. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB. rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
      intuition lia.
    - rewrite (proj2 (Z.eqb_neq fake 0) N). exact DATA.
  Qed.

  Lemma gzv_fk_magreeA : forall L RNG s LBs m m' lo sp W,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + GzCallA.GZA_PAGE <= lo -> CharNestedRulesA.gz_fk_okA top fake L lo sp W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono GzCallInstSA.gzc_psegsA m m' ->
    DrvAgree.magree GzCallInstSA.gzc_psegsA (gzv_fk_safeA sp) m m'.
  Proof.
    intros L RNG s LBs m m' lo sp W H LA WR MU WM a Ha SA.
    exact (DrvAgree.magree_of_munch _ W m m' MU WM a Ha (gzv_fk_outsideA L RNG s LBs m lo sp W H LA WR a SA)).
  Qed.

  Lemma gzv_rauxv_fkwrA : CharNestedRulesA.GZA_RAUXV_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_rauxv_okA top fake.
  Proof.
    unfold CharNestedRulesA.GZA_RAUXV_FKWR. intros L RNG s LBs m m' lo sp W B H HH LA S47 SB MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.rauxv_okA in *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha. left.
      match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate) end. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha. right. left. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha. right. left. lia.
  Qed.

  Lemma gzv_sched_fkwrA : CharNestedRulesA.GZA_SCHED_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_sched_repA top fake.
  Proof.
    unfold CharNestedRulesA.GZA_SCHED_FKWR. intros L RNG s LBs m m' lo sp W d H HH LA S47 MU WM WR.
    refine (SchedRepSA.sched_repSA_magree _ m m' d (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Ha. left. unfold SchedRepSA.sched_fpSA in Ha.
    destruct Ha as [Ha|Ha];
      (match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate) end; lia).
  Qed.

  Lemma gzv_sys_fkwrA : CharNestedRulesA.GZA_SYS_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_sys_cellsA top fake.
  Proof.
    unfold CharNestedRulesA.GZA_SYS_FKWR. intros L RNG s LBs m m' lo sp W z H HH LA S47 MU WM WR.
    assert (SE : TrampSysStmt.SYS_END AddrAS.d_fabsent <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    refine (SysCellsP.sys_cells_magree _ _ _ m m' z (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Ha. left. lia.
  Qed.

  Lemma gzv_errno_fkwrA : CharNestedRulesA.GZA_ERRNO_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA top fake.
  Proof.
    unfold CharNestedRulesA.GZA_ERRNO_FKWR. intros L RNG s LBs m m' lo sp W tp errv H HH LA S47 TP MU WM WR. subst tp.
    assert (TU : bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) + (-164) + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    cbv beta in *.
    remember (bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP)) as E eqn:HE. clear HE.
    refine (DrvAgree.rw_cells_magree _ _ m m' _ _ (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) H _).
    intros a Ha. left. cbn in Ha. lia.
  Qed.

  Lemma gzv_rt_fkwrA : CharNestedRulesA.GZA_RT_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_rt_cellsA top fake.
  Proof.
    unfold CharNestedRulesA.GZA_RT_FKWR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (gzv_fk_outsideA L RNG s LBs m lo sp W HH LA WR) as OUT.
    assert (AO : MemRel.agree_out (GzCallInstSA.gzc_fr W) m m').
    { intros x NI. apply MU. apply GzCallInstSA.gzc_fr_outside. exact NI. }
    destruct H as (H & cnt & HB). split; [|exists cnt].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_asan_mem, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.uar_on in *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha; left;
                  match type of Ha with _ <= _ < ?Bd =>
                    let HB := fresh "HB" in assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate); lia end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply GzCallInstSA.gzc_outside_fr; apply OUT; left;
              match type of Hx with _ <= _ < ?Bd =>
                let HB := fresh "HB" in assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate); lia end
            | vm_compute; discriminate | vm_compute; discriminate ]).
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StrErrorStmtSA.strerror_cellsSA in HB |- *. destruct HB as (B1 & B2 & B3 & B4).
      refine (conj _ (conj _ (conj _ B4))).
      all: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
            let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
            left; match type of Ha with _ <= _ < ?Bd =>
              let HB := fresh "HB" in assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate); lia end).
  Qed.

  Lemma gzv_glob_fkwrA : CharNestedRulesA.GZA_GLOB_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_glob_shzA top fake.
  Proof.
    unfold CharNestedRulesA.GZA_GLOB_FKWR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    refine (GzFkwrInstA.gzv_glob_shz_imgA (gzv_fk_safeA sp) m m' (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros y Hy. right. right. exists y. split; [left; exact Hy | apply GzCallInstSA.gzc_shadow_of_shad].
  Qed.

  Lemma gzv_stksh_fkwrA : CharNestedRulesA.GZA_STKSH_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) top fake.
  Proof.
    unfold CharNestedRulesA.GZA_STKSH_FKWR. intros L RNG s LBs m m' lo sp W q D SZ SW HH LA S47 LD CAP POS MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_lo rc) as ALO. unfold GzCallA.GZA_PAGE in LA.
    destruct WR as (ROOM & TOP & SP & ALIGN & WR).
    assert (QSP:q<=sp) by (destruct (fake=?0);lia).
    split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro in *.
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG SZ _). intros a Ha. right. right.
      rewrite repeat_length in Ha.
      exists (8 * (a - AsanEmbed.ASHOFF)). split; [right|symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.shad_unshad].
      assert (E : AsanEmbed.ASHOFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB) by reflexivity.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      assert (INQ : 8*(a-AsanEmbed.ASHOFF)<q) by (Z.div_mod_to_equations;lia).
      split;[Z.div_mod_to_equations;lia|]. destruct (Z.eq_dec fake 0) as [->|N];[right;rewrite Z.eqb_refl in CAP;lia|left;exact N].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.stk_shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw in *. destruct SW as (W0 & W1 & Wr).
      split; [exact W0|]. split; [exact W1|].
      intros i Hi. apply WM. apply Wr. exact Hi.
  Qed.

  Lemma gzv_locale_fkwrA : CharNestedRulesA.GZA_LOCALE_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_RATPA top fake.
  Proof.
    unfold CharNestedRulesA.GZA_LOCALE_FKWR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    unfold GzLocaleP.LOCALE_OK in *. destruct H as (T & Lc & c & H1 & H2 & H3).
    assert (TU : bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) - 48 + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    remember (bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP)) as E eqn:HE. clear HE.
    split; [exact T|]. exists Lc, c.
    split; [|split; [|exact H3]].
    - destruct H1 as [WF BA]. split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. left.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
    - pose proof H2 as H2'. destruct H2' as [WF BA]. pose proof BA as (B0 & B1 & _).
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ WF) in B1. cbn in B1.
      assert (L7 : bv_unsigned Lc + 40 + 7 < AddrAS.img_hi).
      { destruct (Z_lt_le_dec (bv_unsigned Lc + 40 + 7) AddrAS.img_hi) as [Q|Q]; [exact Q|]. exfalso.
        apply (H3 7 ltac:(lia)). apply DASImg.ref_seg_rom_none. right.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia. exact Q. }
      split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. left.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ WF) in Ha. cbn in Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI. lia.
  Qed.
End FkwrA.
