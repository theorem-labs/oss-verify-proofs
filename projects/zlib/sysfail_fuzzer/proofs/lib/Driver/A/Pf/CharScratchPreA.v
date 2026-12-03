(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeMemoryA CharNestedReadsA CharNestedRulesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeStartA CharNativeRepresentationA CharScratchSlotA CharCalleePreA
  CharCalleePinA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AsanW.AciLocaleSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Import ListNotations.
Open Scope Z_scope.
Section Store.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSA.AI_SA rc).
  Local Notation heap:=(AMalloc_iface.AHEAP AI).
  Local Notation blocks:=GzCallA.gz_blocksA.
  Local Notation wz z:=(Z_to_bv 64 z).
  Local Notation base:=CharNativeStartA.local_base.
  Local Notation localsp:=CharNativeStartA.local_sp.
  Local Notation nest:=CharCalleePreA.nested_fake.
  Local Notation active f bs:=(if f=?0 then bs else ABase.mkABlock (ABase.ABFake 0) f 64::bs).
  Local Notation gd:=GzRepsCA.gz_defrepCA.
  Local Notation gi:=GzRepsCA.gz_infrepCA.
  Local Notation writer:=(GzWriteSA.gz_whandleA gd gi).
  Local Notation handle:=(GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
  Local Notation pin:=(GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).

  Lemma store resv D T L R m mw st d LB bs FK ra tp fc lo B sp t f p g :
    let q:=localsp t f in let b:=base t f in let fs:=nest f FK in
    write_prekit44 AI resv D T L R m st d LB bs fs ra (wz q) tp fc lo B ->
    pin m tp -> writer m d bs p g -> 0<D -> lo+4096<=t -> t<=sp-96 -> sp<2^47 -> sp<=B -> t mod 8=0 ->
    mem_inv psegsAS mw -> wmono psegsAS m mw -> munch [(b+32,b+33)] m mw ->
    write_prekit44 AI resv D T L R mw st d LB bs fs ra (wz q) tp fc lo B /\ pin mw tp /\ writer mw d bs p g.
  Proof.
    intros q b fs [(HE & P2 & P3 & P4 & P5 & P6 & P7 & P8 & LOW & _ & P11 & P12 & P13 & P14 & P15 & P16)
                   (TP & AL & RA & FC & B47 & LOC & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)]
       PIN WH DEP ROOM TOP HIGH BOUND T8 MI WM MU.
    change (ATOP+4096<=lo) in LOW. pose proof (@RunDraw.atop_range rc).
    assert (QCAP:q=(if f=?0 then t-64 else t)) by (unfold q,localsp,base;destruct (f=?0);reflexivity).
    assert (Q64:bv_unsigned (wz q)=q) by (apply Mem.wa_unsigned;rewrite QCAP;destruct (f=?0);lia).
    assert (H0:heap L R (ModelA.psa_m st) (active f (blocks LB bs FK)) m).
    { unfold fs,nest,blocks in HE |- *. destruct (f=?0);[exact HE|]. eapply AMalloc_iface.AI_perm;[apply Permutation_sym,Permutation_middle|exact HE]. }
    destruct (CharScratchSlotA.write L R _ (blocks LB bs FK) m mw lo sp t f H0 LOW ROOM TOP HIGH WM MU) as [HN CHANGED].
    set (W:=CharNativeMemoryA.entered (ABase.al_fake L) lo sp t f) in *.
    assert (AREA:CharNestedRulesA.gz_fk_okA t f L lo sp W) by (repeat split;auto).
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC & ST & FLOOR).
    pose proof (GzCallInstSA.gzc_errno_cell_lawA _ _ _ _ _ P7) as EC.
    assert (STACK:stk psegsAS mw lo (bv_unsigned (wz q))) by
      (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_dkitF.stk_wmonoA;[exact ST|lia|exact WM]).
    pose proof (CharNestedReadsA.gzv_sys_fkwrA AI t f L R _ _ m mw lo sp W _ SC HE LOW ltac:(lia) CHANGED WM AREA) as SC'.
    pose proof (CharNestedReadsA.gzv_errno_fkwrA AI t f L R _ _ m mw lo sp W tp _ EC HE LOW ltac:(lia) TP CHANGED WM AREA) as EC'.
    pose proof (GzCallInstSA.gzc_sys_nextA D D m mw _ _ (wz q) tp lo P6 SC' STACK MI ltac:(lia)) as SYS.
    pose proof (GzCallInstSA.gzc_errno_nextA D D m mw (wz q) tp _ _ P7 EC' ltac:(lia)) as ERR.
    rewrite Q64 in P13,P14,FLOOR. pose proof (CharNestedReadsA.gzv_stksh_fkwrA AI t f L R _ _ m mw lo sp W q D P13 P14 HE LOW
      ltac:(lia) ltac:(lia) ltac:(rewrite QCAP;destruct (f=?0);lia) DEP CHANGED WM AREA) as [SH SW].
    assert (LOC':GzLocaleP.LOCALE_OK psegsAS mw tp).
    { rewrite TP in LOC |- *. exact (CharNestedReadsA.gzv_locale_fkwrA AI t f L R _ _ m mw lo sp W LOC HE LOW ltac:(lia) CHANGED WM AREA). }
    split.
    - split.
      + unfold GzCallA.gz_dpreA.
        split;[apply CharCalleePreA.reorder;exact HN|]. split;[exact P2|]. split;[exact P3|].
        split;[exact (CharNestedReadsA.gzv_rauxv_fkwrA AI t f L R _ _ m mw lo sp W B P4 HE LOW ltac:(lia) BOUND CHANGED WM AREA)|].
        split;[exact P5|]. split;[exact SYS|]. split;[exact ERR|].
        split;[exact (CharNestedReadsA.gzv_sched_fkwrA AI t f L R _ _ m mw lo sp W d P8 HE LOW ltac:(lia) CHANGED WM AREA)|].
        split;[exact LOW|]. split;[exact MI|].
        split;[exact (CharNestedReadsA.gzv_rt_fkwrA AI t f L R _ _ m mw lo sp W P11 HE LOW ltac:(lia) CHANGED WM AREA)|].
        split;[exact (CharNestedReadsA.gzv_glob_fkwrA AI t f L R _ _ m mw lo sp W P12 HE LOW ltac:(lia) CHANGED WM AREA)|].
        rewrite Q64;exact (conj SH (conj SW (conj P15 P16))).
      + exact (conj TP (conj AL (conj RA (conj FC (conj B47 (conj LOC' (conj X7 (conj X8 (conj X9 (conj X10 (conj X11 (conj X12 (conj X13 X14))))))))))))).
    - split.
      + rewrite TP in PIN |- *. exact (CharCalleePinA.preserve L R _ (blocks LB bs fs) m mw lo sp t f HE LOW AREA CHANGED WM PIN).
      + destruct WH as (mode & rep & empty & inv & own).
        assert (HA:handle m d bs p g).
        { split;[split;[exact rep|split]|exact own]. intros read;rewrite mode in read;discriminate. intros _;exact (conj empty inv). }
        pose proof (CharNativeMemoryA.allocated_bytes L R (ModelA.psa_m st) (blocks LB bs fs) m mw lo sp t HE LOW ROOM TOP HIGH T8
          (CharNativeMemoryA.entered_within _ _ _ _ _ _ _ CHANGED)) as KEEP.
        destruct (CharNativeRepresentationA.handle_kept m mw d LB bs fs p g HA WM KEEP) as [[rep' [_ yes]] own'].
        destruct (yes mode) as [empty' inv']. exact (conj mode (conj rep' (conj empty' (conj inv' own')))).
  Qed.
End Store.
