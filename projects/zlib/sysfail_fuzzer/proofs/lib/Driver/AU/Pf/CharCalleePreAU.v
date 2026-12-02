(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeMemoryAU CharNestedReadsAU CharNestedRulesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Definition nested_fake fake (FK:list ABase.ablock) :=
  if fake=?0 then FK else ABase.mkABlock (ABase.ABFake 0) fake 64::FK.
Section Caller.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
  Local Notation heap:=(AMalloc_iface.AHEAP AI).
  Local Notation blocks:=GzCallAU.gz_blocksA.
  Local Notation wz z:=(Z_to_bv 64 z).
  Local Notation active fake bs:=(if fake=?0 then bs else ABase.mkABlock (ABase.ABFake 0) fake 64::bs).
  Local Notation writes L lo sp top fake:=(CharNativeMemoryAU.entered (ABase.al_fake L) lo sp top fake).
  Lemma reorder L R st LB LBL FK m fake :
    heap L R st (active fake (blocks LB LBL FK)) m ->
    heap L R st (blocks LB LBL (nested_fake fake FK)) m.
  Proof.
    unfold nested_fake,blocks. destruct (fake=?0);[tauto|]. intros H.
    eapply AMalloc_iface.AI_perm;[apply Permutation_middle|exact H].
  Qed.
  Lemma push resv D ticks D' ticks' L R m mm st d LB LBL FK ra ra' sp tp fc lo B top fake q :
    write_prekit44 AI resv D ticks L R m st d LB LBL FK ra sp tp fc lo B ->
    heap L R (psa_m st) (active fake (blocks LB LBL FK)) mm ->
    mem_inv psegsAUS mm -> wmono psegsAUS m mm -> munch (writes L lo (bv_unsigned sp) top fake) m mm ->
    lo+4096<=top -> top<=bv_unsigned sp-96 -> bv_unsigned sp<2^47 -> top mod 8=0 ->
    0<D' -> bv_unsigned sp-D<=q-D' -> lo<=q -> q<=(if fake=?0 then top-64 else top) ->
    q mod 16=0 -> ticks'<=ticks -> bv_unsigned ra' mod 2=0 ->
    write_prekit44 AI resv D' ticks' L R mm st d LB LBL (nested_fake fake FK) ra' (wz q) tp fc lo B.
  Proof.
    intros PRE HE MI WM MU ROOM TOP SP T8 POS DEP LO CAP Q16 TICK RA.
    destruct PRE as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    set (sz:=bv_unsigned sp) in *. set (W:=writes L lo sz top fake) in *.
    pose proof (@RunDraw.atop_range rc) as ATR. assert (LOW:ATOP+4096<=lo) by exact P9.
    assert (QSP:q<=sz) by (destruct (fake=?0);lia).
    assert (S47:sz<=2^47) by lia.
    assert (BQ:bv_unsigned (wz q)=q) by (change (bv_unsigned (wa q)=q);apply wa_unsigned;lia).
    assert (AREA:CharNestedRulesAU.gz_fk_okA top fake L lo sz W) by (repeat split;try assumption;reflexivity).
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC & ST & LD).
    pose proof (GzCallInstSAU.gzc_errno_cell_lawA _ _ _ _ _ P7) as EC.
    assert (ST':stk psegsAUS mm lo sz) by (eapply A_dkitF.stk_wmonoA;[exact ST|lia|exact WM]).
    pose proof (proj1 (stk_split psegsAUS mm lo q sz ST' ltac:(lia))) as STQ.
    pose proof (CharNestedReadsAU.gzv_sys_fkwrA AI top fake L R _ _ m mm lo sz W _ SC P1 P9 S47 MU WM AREA) as SC'.
    pose proof (CharNestedReadsAU.gzv_errno_fkwrA AI top fake L R _ _ m mm lo sz W tp _ EC P1 P9 S47 X1 MU WM AREA) as EC'.
    pose proof (GzCallInstSAU.gzc_sys_nextA D D m mm _ _ sp tp lo P6 SC' ST' MI ltac:(lia)) as OLD_SYS.
    pose proof (GzCallInstSAU.gzc_errno_nextA D D m mm sp tp _ _ P7 EC' ltac:(lia)) as OLD_ERR.
    pose proof (GzCallInstSAU.gzc_sys_pushA D D' mm _ sp tp lo q OLD_SYS ltac:(lia) ltac:(lia) DEP QSP LO STQ) as SYS.
    pose proof (GzCallInstSAU.gzc_errno_pushA D D' mm sp tp _ q OLD_ERR ltac:(lia) DEP QSP) as ERR.
    pose proof (GzDpostSeqAU.shok_sub psegsAUS m (sz-D) D (q-D') D' (conj P13 P14) ltac:(lia) DEP POS ltac:(lia)) as [SZ SW].
    pose proof (CharNestedReadsAU.gzv_stksh_fkwrA AI top fake L R _ _ m mm lo sz W q D' SZ SW P1 P9 S47 ltac:(lia) CAP POS MU WM AREA) as [SH' SW'].
    assert (LOC:GzLocaleP.LOCALE_OK psegsAUS mm tp).
    { rewrite X1 in X6 |- *. exact (CharNestedReadsAU.gzv_locale_fkwrA AI top fake L R _ _ m mm lo sz W X6 P1 P9 S47 MU WM AREA). }
    split.
    - unfold GzCallAU.gz_dpreA. rewrite BQ.
      split;[apply reorder;exact HE|]. split;[exact P2|]. split;[exact P3|].
      split;[exact (CharNestedReadsAU.gzv_rauxv_fkwrA AI top fake L R _ _ m mm lo sz W B P4 P1 P9 S47 P5 MU WM AREA)|]. split;[lia|].
      split;[exact SYS|]. split;[exact ERR|].
      split;[exact (CharNestedReadsAU.gzv_sched_fkwrA AI top fake L R _ _ m mm lo sz W d P8 P1 P9 S47 MU WM AREA)|].
      split;[exact P9|]. split;[exact MI|].
      split;[exact (CharNestedReadsAU.gzv_rt_fkwrA AI top fake L R _ _ m mm lo sz W P11 P1 P9 S47 MU WM AREA)|].
      split;[exact (CharNestedReadsAU.gzv_glob_fkwrA AI top fake L R _ _ m mm lo sz W P12 P1 P9 S47 MU WM AREA)|].
      exact (conj SH' (conj SW' (conj P15 P16))).
    - unfold GzCallAU.gz_xpreA. rewrite BQ.
      split;[exact X1|]. split;[exact Q16|]. split;[exact RA|]. split;[exact X4|]. split;[exact X5|].
      split;[exact LOC|]. split;[exact X7|]. split;[exact X8|]. split;[lia|]. split;[exact X10|].
      split;[exact X11|]. split;[lia|]. exact (conj X13 X14).
  Qed.
End Caller.
