(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf2A GzipCompEntryA
  GzipCompressErrorStateA GzipFinishRestoreA.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Return.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  Variables (ra : word) (sp : Z) (gp tp t0 t1 t2 s1 : word) (p avail r : Z).
  Variables (a2 a3 a4 a5 a6 a7 saved x26 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).

  Definition site a1 s5 pc m :=
    GzCompPfA.gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p x26 (wz r) a1 a2 a3 a4 a5 a6 a7
      (wz (shadow_of p+18)) (wz (p+144)) s5 saved s11 t3 t4 t5 t6 F pc fc m.

  Definition target := if r =? -1 then GzCompPfA.GZC_1712 else GzCompPf2A.GZC_608.

  Lemma resume L R st lb lbl fk m0 d0 lbl0 g m d h gh unused post a1 s5 :
    let blocks := GzCallA.gz_blocksA lb lbl fk in
    Heap.AHEAP AI L R st blocks m -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> mem_inv psegsAS m ->
    handle m0 d0 lbl0 p g -> GzipCompressErrorStateA.state m0 d0 lbl0 g m d lbl h p ->
    gz_size g <> 0 -> gz_direct g = 0 -> avail = gz_avail_in g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((r,h,unused),post) ->
    evtF psegsAS R (fun next => exists m' y11,
      FR.munch [(p+144,p+148)] m m' /\ FR.wmono psegsAS m m' /\ mem_inv psegsAS m' /\
      Heap.AHEAP AI L R st blocks m' /\ rw_cells psegsAS m' (p+144) [GzStateP.c4 avail] /\
      GzipCompressErrorStateA.state m0 d0 lbl0 g m' d lbl (GzipFinishModel.restore g h) p /\
      next = site y11 (wz (-1)) target m')
      (site a1 s5 GzCompPf2A.GZC_588 m).
  Proof.
    intros blocks heap image inv entry inner size direct count sys run.
    pose proof inner as ((mode & rep & _) & _).
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (_ & _ & old & _ & block).
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      (k & mapped & addr & span) & _).
    assert (listed : In (GzCallA.to_ablockS k) blocks).
    { apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact mapped. }
    assert (above : AddrAS.img_hi <= ab3_addr k) by exact (GzCallInstSA.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed).
    rewrite addr in above. assert (pos : 0 < p) by (eapply Z.lt_le_trans; [|exact above]; reflexivity).
    destruct (GzCallInstSA.gzc_aheap_fp_lawA AI _ _ _ _ _ k heap listed) as [read shadow].
    rewrite addr in read,shadow.
    assert (fp : gz_fpA R p).
    { split; [eapply rng_sub; [exact read|lia|lia]|].
      pose proof (GzipCompEntryA.gzcm_nshz_leA p 248 (ab3_size k) ltac:(lia) ltac:(lia)).
      eapply rng_sub; [exact shadow|lia|lia]. }
    assert (code : r = 0 \/ r = -1).
    { destruct (Z.eq_dec r (-1)) as [fail|ok]; [now right|left].
      exact (proj1 (GzipFinishModel.inner_success_state _ _ _ _ _ _ size direct ok run)). }
    unfold site at 1 2.
    eapply (GzCompPf2A.gzc_p588A R _ p avail r sp m F fc);
      [exact image|exact inv|exact pos|exact block|exact fp|exact old|exact code|].
    intros m' changed mono valid block' stored.
    assert (heap' : Heap.AHEAP AI L R st blocks m').
    { eapply Heap.AI_frame; [exact heap|exact changed|exact mono|].
      constructor; [|constructor]. right; left. exists (GzCallA.to_ablockS k); split; [exact listed|].
      change (ab3_addr k <= p+144 /\ p+144+(p+148-(p+144)) <= ab3_addr k+ab3_size k). lia. }
    assert (state : GzipCompressErrorStateA.state m0 d0 lbl0 g m' d lbl (GzipFinishModel.restore g h) p).
    { eapply GzipFinishRestoreA.after; [exact heap|exact heap'|exact entry|exact inner|exact size|
        exact sys|exact run|exact changed|exact mono|now rewrite <- count]. }
    split; intros result y11; apply evtF_done; exists m',y11.
    all: refine (conj changed (conj mono (conj valid (conj heap' (conj stored (conj state _)))))).
    all: unfold target; now rewrite result.
  Qed.
End Return.
