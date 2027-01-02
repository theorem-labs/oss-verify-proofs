(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Mem Step MState ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputTail GzipInputOrigin GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzDeflCvSA ArmStmtSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBufferMemoryA GzipDriverInputA GzipExternalInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WriterClientA.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.

Section Input.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation kept := (GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
    GzCallInstSA.gzc_sys_fpA (GzCallInstSA.gzc_aclientA AI)).
  #[local] Abbreviation hull := (GzipDriverInputA.hull GzCallInstSA.gzc_glob_shzA (GzCallInstSA.gzc_aclientA AI)).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSA.cpostA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).

  Definition window L R m LB LBL FK sp tp a n ext :=
    0<a /\ 0<n<2^31 /\ n<=Z.of_nat (length ext) /\ GzWrite_m.byte_list ext /\
    Mem.bytes_at psegsAS m a (GzStateP.zbytes (GzWrite_m.zfirst n ext)) /\
    TrampSysStmt2SA.buf_asanA m R a n /\ kept (GzCallA.gz_blocksA LB LBL FK) sp tp a n /\ hull a n /\
    (a+n <= Layout.al_fake L \/ Layout.al_fake L + Fake.FAKESZ <= a).

  Lemma consume L R m LB LBL FK sp tp a n ext count :
    window L R m LB LBL FK sp tp a n ext -> 0<=count<n ->
    window L R m LB LBL FK sp tp (a+count) (n-count) (GzWrite_m.zskip count ext).
  Proof.
    intros (pos & bound & enough & each & bytes & asan & keep & static & fake) consumed.
    split; [lia|]. split; [lia|]. split; [unfold GzWrite_m.zskip; rewrite length_skipn; lia|].
    split; [apply GzCompRunCPf.Forall_skipn_c; exact each|]. split.
    - now apply GzipInputTail.suffix_bytes; try lia.
    - split.
      + right. destruct (GzipExternalInputA.slices m R a n pos ltac:(lia) asan) as (limit & piece).
        destruct (piece (a+count) (n-count) ltac:(lia) ltac:(lia) ltac:(lia)) as (shadow & valid & read & shread).
        exact (conj shadow (conj valid (conj shread read))).
      + split; [intros x hx; apply keep; lia|]. split; [|lia].
        intros low. destruct (static ltac:(lia)) as [end_ writable]. split; [lia|].
        intros x hx. apply writable. assert (H : a/64<=(a+count)/64) by (apply Z.div_le_mono; lia).
        replace (a+count+(n-count)+63) with (a+n+63) in hx by lia. lia.
  Qed.

  Lemma across D T L R R' st st' d d' LB LBL LBL' FK m m' lo B ra sp tp fc fc' X a n ext :
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> 0<=D ->
    cpost D sp tp L R LB LBL FK X lo m st' d' m' LBL' fc' B R' ->
    window L R m LB LBL FK sp tp a n ext -> (forall x, a<=x<a+n -> ~ X x) ->
    (forall x, X x -> LayoutA.amem_rng x 1) -> window L R' m' LB LBL' FK sp tp a n ext.
  Proof.
    intros pre depth post (pos & count & enough & each & bytes & asan & keep & static & fake) apart app.
    pose proof post as [(_ & _ & _ & _ & _ & _ & preserved & _ & _ & _ & listed & _) _].
    pose proof (proj1 (GzipExternalInputA.slices m R a n pos ltac:(lia) asan)) as limit.
    split; [exact pos|]. split; [exact count|]. split; [exact enough|]. split; [exact each|]. split.
    - eapply GzipBufferMemoryA.bytes_same; [exact bytes|]. intros i idx.
      unfold GzStateP.zbytes, GzWrite_m.zfirst in idx. rewrite length_map,length_firstn in idx.
      assert (inside : a<=a+Z.of_nat i<a+n) by lia. destruct (keep _ inside) as [client safe].
      apply (proj1 (GzCallInstSA.gzc_apres_clientA AI _ _ _ _ _ (a+Z.of_nat i) preserved ltac:(lia) client ltac:(intros [h|h]; [exact (apart _ inside h)|exact (safe h)]))).
    - split.
      + exact (GzipBufferMemoryA.buf_asan resv D T L R R' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X a n pre depth ltac:(lia) post keep static apart app asan).
      + split; [|exact (conj static fake)]. intros x inside. destruct (keep x inside) as [client safe]. split; [|exact safe].
        eapply WriterClientA.aclient_addr_relistA; [exact client|]. intros k included range.
        destruct (listed k included) as [survives|owned]; [exact survives|exfalso; exact (apart x inside (owned x range))].
  Qed.
End Input.
