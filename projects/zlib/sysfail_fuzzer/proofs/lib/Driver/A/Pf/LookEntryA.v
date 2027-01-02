(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg AddrAS GzRepsCA GzEntryKitA GzCallInstSA ArmStmtSA GzStateA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA GzRdOpsNrLeafPfA GzipRuntimeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA ShadowA.
Import ListNotations.
Open Scope Z_scope.
Module G := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Section Entry.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzCallA.gz_call_preA rc DASImg.psegsAS AddrAS.img_lo AddrAS.img_hi
    (G.gzc_AHEAPA AI) G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA G.gzc_errno_addrA
    G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  Lemma inputs depth L RNG m st d LB LBL FK ra sp tp fc lo B a0 p g :
    96 <= depth -> bv_unsigned a0 = p ->
    pre depth GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    rep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadM.gz_rhinv g ->
    Walk.glk_entry_preA a0 sp p (gz_size g) m RNG lo
    /\ rw_cells DASImg.psegsAS m (p + 44) [C4 (Z_to_bv 64 (gz_want g))] /\ 0 <= gz_want g < 2 ^ 31
    /\ p + 248 <= bv_unsigned sp - 96.
  Proof.
    intros room arg PC REP (unique & owns & distinct) RI.
    assert (owned : GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL).
    { split; [exact unique|]. split; [|exact distinct]. intros b inside.
      destruct (owns b inside) as (blk & found & _). exists blk. split; [exact found|eapply LibBlkMapA.bmapA_In;exact found]. }
    pose proof (GzEntryKitA.gz_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _
      G.gzc_sys_pre_lawA (G.gzc_aheap_below_lawA AI) (G.gzc_aheap_fp_lawA AI) G.gzc_rt_shbase_lawA
      depth GzReadP.GZLOOK_TICKS_S 96 L RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) PC REP owned)
      as (MI & STACK & floor & atop & limit & stack_range & image_range & shadow & handle_range & apart & handle_bound & _).
    destruct REP as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
      & self & cells & _ & _ & _ & _ & range & _ & _ & _ & _ & block).
    pose proof (GzqRepCellsP.rw_cells_slice DASImg.psegsAS m p _ 7 1 cells) as sizecell.
    pose proof (GzqRepCellsP.rw_cells_slice DASImg.psegsAS m p _ 8 1 cells) as wantcell.
    destruct (GzReadM.gz_rhinv_want g RI) as (want & size).
    destruct range as (_ & _ & _ & _ & size_u & _). unfold gz_u32 in size_u.
    split; [|split;[exact wantcell|split;lia]].
    destruct PC as ((_ & _ & _ & _ & spb & _) & _ & align & _ & _ & maxb & _).
    unfold Walk.glk_entry_preA. split;[exact arg|]. split;[lia|]. split;[exact sizecell|].
    split;[exact block|]. split;[exact MI|]. split;[exact STACK|]. split.
    - unfold GzRdOpsNrLeafPfA.nrl_geoA. pose proof (@ATOP_lo rc).
      unfold HIGHMEM_LO. assert (img : AddrAS.img_hi <= 0x7fff7f800000) by (vm_compute;congruence). repeat split;lia.
    - split;[split;[exact image_range|eapply ExecF.rng_sub;[exact stack_range|lia|lia]]|].
      split;[exact apart|]. exact (conj shadow handle_range).
  Qed.
End Entry.
