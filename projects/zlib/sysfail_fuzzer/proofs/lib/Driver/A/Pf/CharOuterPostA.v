(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState Frame Mem Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA GzOpenSA GzCallA GzCallInstSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeStartA CharCalleePreA CharNativeEntryA CharPrivateFrameA
  CharLiveReturnA CharNativeCleanupA CharNativeMemoryA CharReturnClientsA CharNestedRulesA CharNestedReadsA WriterHandleA CharEffectsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseDepthA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation top := CharNativeStartA.aligned.
#[local] Abbreviation base := CharNativeStartA.local_base.
#[local] Abbreviation localsp := CharNativeStartA.local_sp.
#[local] Abbreviation fs := CharCalleePreA.nested_fake.
#[local] Abbreviation blocks := GzCallA.gz_blocksA.
#[local] Abbreviation live fake bs := (if fake=?0 then bs else ABase.mkABlock (ABase.ABFake 0) fake 64::bs).
#[local] Abbreviation fp d bs p g := (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g).

Lemma stack_agrees q sp m m' :
  stk psegsAS m q sp -> DrvAgree.magree psegsAS (fun a=>q<=a<sp) m m' -> stk psegsAS m' q sp.
Proof.
  intros (LO & HI & ST) KEPT. split;[exact LO|]. split;[exact HI|]. intros a A.
  destruct (ST a A) as [WR [b RD]]. destruct (KEPT a ltac:(lia) A) as [E W].
  split;[exact (W WR)|exists b;unfold mrd in *;now rewrite E].
Qed.
Section Caller.
  Context {rc:runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation heap := (AMalloc_iface.AHEAP AI).
  #[local] Abbreviation post := (@GzOpenSA.cpostA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  Lemma pop (inner:Z->Prop) resv D T L R R' m mm m' mf st st' d d' LB bs bs' FK lo B sp p g g' fake fc fc' ra tp
    s0 s1 s2 s3 s4 s5 s6 s7 :
    let t:=top sp in let q:=localsp t fake in let shadow:=shadow_of (base t fake) in
    0<=sp<2^64 -> write_prekit44 AI resv DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartA.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    (forall a, inner a -> fp d bs p g a \/ ~GzCallInstSA.gzc_aclientA AI (blocks LB bs FK) sp a) ->
    CharEffectsA.effects_at inner D (wz q) tp L R LB bs (fs fake FK) g d lo mm st' d' m' bs' fc' B R' g' ->
    stk psegsAS m' q sp -> mem_inv psegsAS mf -> wmono psegsAS m' mf ->
    munch (CharNativeCleanupA.writes L t fake) m' mf ->
    rw_cells psegsAS mf shadow (repeat (C1 (Z_to_bv 8 (if fake=?0 then 0 else 245))) 8) ->
    heap L R' (psa_m st') (blocks LB bs' FK) mf ->
    post DriverCloseDepthA.depth (wz sp) tp L R LB bs FK (fp d bs p g) lo m st' d' mf bs' fc' B R'.
  Proof.
    intros t q sh SP PRE FR NARROW (CP & BK & LK & _) HIGH VALID WM MU MARK FINAL.
    pose proof (CharNativeEntryA.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as ENTRY.
    pose proof (Mem.wa_unsigned sp SP) as SP64. cbv zeta in ENTRY. rewrite SP64 in ENTRY. fold t in ENTRY.
    destruct ENTRY as (HE0 & _ & _ & _ & TP & LOW & ROOM & S47 & _ & _ & _ & _ & _ & _ & ZERO).
    assert (TBOUND:sp-127<=t<=sp-96 /\ t mod 32=0).
    { unfold t,top. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia. Z.div_mod_to_equations;lia. }
    assert (AL:t mod 8=0) by (clear -TBOUND;Z.div_mod_to_equations;lia).
    assert (QR:lo<=q<=sp) by (unfold q,localsp,base;destruct (fake=?0);lia).
    pose proof (@RunDraw.atop_range rc) as ATR.
    assert (Q64:bv_unsigned (wz q)=q) by (apply Mem.wa_unsigned;lia).
    pose proof PRE as [(_ & _ & _ & _ & SB & SYS0 & _ & _ & _ & _ & _ & _ & SH0 & SW0 & _) _]. rewrite SP64 in SB,SH0,SW0.
    pose proof (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ SYS0) as (_ & _ & FLOOR).
    change (lo<=bv_unsigned (wz sp)-DriverCloseDepthA.depth) in FLOOR. rewrite SP64 in FLOOR.
    destruct FR as [_ [[REP _] IH] _ OPENW OPEN FK0 REG _ _ _ _ _].
    destruct CP as [(PK & _ & ST & RX & HE & LR & AP & SYS & ERR & SCH & KEEP & RT & GL & _) (FRM & ND & IDS)].
    rewrite Q64 in ST,AP. assert (HE1:heap L R' (psa_m st') (live fake (blocks LB bs' FK)) m').
    { unfold fs,blocks in HE|-*. destruct (fake=?0);[exact HE|]. eapply AMalloc_iface.AI_perm;[apply Permutation_sym,Permutation_middle|exact HE]. }
    set (W:=CharNativeMemoryA.windows (ABase.al_fake L) lo sp t).
    assert (COARSE:munch W m' mf) by (eapply (CharLiveReturnA.coarsen L R' (psa_m st') (blocks LB bs' FK) m' mf lo sp t fake);try eassumption;lia).
    assert (OK:CharNestedRulesA.gz_fk_okA t 0 L lo sp W) by (repeat split;try assumption;try reflexivity;lia).
    set (X:=fp d bs p g) in *.
    assert (RETAIN:forall k, In k bs -> In k bs' \/ forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> X a).
    { intros k member. destruct (KEEP k member) as [retained|gone];[now left|right].
      intros a range. destruct (NARROW a (gone a range)) as [yes|no];[exact yes|exfalso;apply no].
      eapply (GzCallInstSA.gzc_aclient_heapA AI _ sp a k);[unfold blocks;apply in_or_app;left;apply in_map;apply in_or_app;now right|exact range]. }
    assert (CLIENT:GzCallInstSA.gzc_apresA AI (blocks LB bs FK) sp (fun a=>X a \/ GzCallA.gz_xsysA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA tp a) m mf).
    { eapply (CharReturnClientsA.return_clients L R' (psa_m st') LB bs bs' FK lo sp q t fake m mm m' mf);
        try solve [eassumption|lia].
      - intros a [hit|sys];[destruct (NARROW a hit) as [yes|no];[left;now left|now right]|left;now right].
      - intros k I. destruct (RETAIN k I) as [still|gone];[now left|right;intros a A;left;exact (gone a A)].
      - intros ->. exact MARK. }
    assert (SHADOW:GzDpostSeqA.shok psegsAS mf (sp-DriverCloseDepthA.depth) DriverCloseDepthA.depth).
    { eapply GzDpostSeqA.shok_agree;[exact (conj SH0 SW0)|]. intros x range.
      destruct (GzDpostSeqA.shrun_rep (sp-DriverCloseDepthA.depth) DriverCloseDepthA.depth x ltac:(lia) ltac:(apply Z.ltb_lt;reflexivity) range) as (y & Y & ->).
      apply CLIENT;[apply GzDpostSeqA.sh_addrA;lia|apply GzCallInstSA.gzc_aclient_stkshA;lia|].
      intros [touch|sys].
      - destruct (WriterHandleA.hnd_fp_blkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA _ p g bs mm _ REP IH touch) as (k & mem & range').
        eapply (GzCallInstSA.gzc_aheap_off_shadowA AI L R _ _ m k y HE0);[|lia|exact range'].
        apply in_or_app;left;apply in_map;apply in_or_app;now right.
      - rewrite TP in sys. apply (GzCallInstSA.gzc_xsys_off_stkshA _ y sys);[lia|reflexivity]. }
    unfold GzOpenSA.cpostA,GzCallA.gz_call_postA,GzCallA.gz_dpostA. rewrite SP64. split;[|exact (conj FRM (conj ND IDS))].
    split;[exact PK|]. split;[exact VALID|]. split.
    - eapply A_dkitF.stk_wmonoA;[eapply stk_merge;[exact ST|exact HIGH|lia]|lia|exact WM].
    - split;[exact (CharNestedReadsA.gzv_rauxv_fkwrA AI t 0 L R' _ _ m' mf lo sp W B RX HE LOW ltac:(lia) SB COARSE WM OK)|].
      split;[exact FINAL|]. split;[exact LR|]. split;[exact CLIENT|].
      split;[exact (CharNestedReadsA.gzv_sys_fkwrA AI t 0 L R' _ _ m' mf lo sp W _ SYS HE LOW ltac:(lia) COARSE WM OK)|].
      split;[exact (CharNestedReadsA.gzv_errno_fkwrA AI t 0 L R' _ _ m' mf lo sp W tp _ ERR HE LOW ltac:(lia) TP COARSE WM OK)|].
      split;[exact (CharNestedReadsA.gzv_sched_fkwrA AI t 0 L R' _ _ m' mf lo sp W d' SCH HE LOW ltac:(lia) COARSE WM OK)|].
      split;[exact RETAIN|]. split;[exact (CharNestedReadsA.gzv_rt_fkwrA AI t 0 L R' _ _ m' mf lo sp W RT HE LOW ltac:(lia) COARSE WM OK)|].
      split;[exact (CharNestedReadsA.gzv_glob_fkwrA AI t 0 L R' _ _ m' mf lo sp W GL HE LOW ltac:(lia) COARSE WM OK)|exact SHADOW].
  Qed.
End Caller.
