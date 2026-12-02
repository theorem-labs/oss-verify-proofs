(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfStrings.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import AddrAS DASImg LayoutA ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzVprintfSA GzCallA GzCallInstSA GzStateA LibRepFullA
  ZtRepA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AHeapSlackSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA LibRepAP LblNoDupA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzArmCallSAf GzipPrintfArgumentsA SA_A48_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz := (Z_to_bv 64).
Module S := GzipPrintfStrings.
Module P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Globals := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Lbl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.
Module LibRep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module RepLaws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module V := GzVprintfSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation check := (V.arg_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI)).
Local Notation checks := (V.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI)).
Local Ltac layout := first [solve [apply Z.leb_le; vm_compute; reflexivity] | solve [apply Z.ltb_lt; vm_compute; reflexivity] | vm_compute; reflexivity].

Section Memory.
  Context {rc : runConstT}.

  Lemma footprint_in gd gi m entries lib pv g :
    GzStateA.gzrepA gd gi m (bmapA entries lib) pv g ->
    forall x, gzfpA (bmapA entries lib) pv g x -> in_ablk3 lib x.
  Proof.
    intros rep x [self|(b & k & _ & _ & mapped & range)].
    - destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & (k & mapped & addr & size) & _).
      exists k. split; [eapply LibBlkMapA.bmapA_In; exact mapped|].
      change (ab3_addr k = pv) in addr. change (248 <= ab3_size k) in size. change (ab3_addr k <= x < ab3_addr k + ab3_size k). change (pv <= x < pv+248) in self. clear -self addr size. lia.
    - exists k. split; [eapply LibBlkMapA.bmapA_In; exact mapped|exact range].
  Qed.

  Lemma from_lib F la lib k :
    In k lib -> In (GzCallA.to_ablockS k) (I.LBa F la lib).
  Proof. intros listed. apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; right. exact listed. Qed.

  Local Lemma precision_arg F R st m la lib entries pv g sp :
    H.AHEAP AI (ac_L F) R st (I.LBa F la lib) m ->
    (forall x, gzfpA (bmapA entries lib) pv g x -> in_ablk3 lib x) ->
    astr_okSA m -> rw_cells psegsAS m AddrAS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
    check m (bmapA entries lib) pv g (I.LBa F la lib) sp (wz RATP_A) (wz AddrAS.d_sc_astr)
          (P.PA_s S.precision_data).
  Proof.
    intros heap fp inv first.
    destruct (S.precision_A _ inv first) as (slack & bytes & len & pad).
    cbn [V.arg_vpA]. rewrite (unsigned_lit AddrAS.d_sc_astr) by (split; layout).
    exists slack. split; [exact bytes|]. split.
    { apply Forall_forall. intros b inside. apply repeat_spec in inside. subst; lia. }
    rewrite S.precision_length in *. split; [lia|]. split; [layout|]. split.
    { rewrite len. layout. }
    split; [left; rewrite len; transitivity ATOP_MIN; [layout|exact (@ATOP_lo rc)]|].
    split.
    { intros x range seen. destruct (fp x seen) as ([[id addr] size] & listed & r).
      pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap (from_lib F la lib _ listed)) as (bot & _).
      change (B.AIMG_HI <= addr) in bot. change (addr <= x < addr+size) in r.
      assert (AddrAS.d_sc_astr + 40008 <= B.AIMG_HI) by layout. lia. }
    left. split.
    { exists AddrAS.d_sc_astr,40001. split.
      - assert (row : existsb (fun v : Z*Z => (fst v =? AddrAS.d_sc_astr) && (snd v =? 40001)) Globals.ASAN_GLOBALS_A = true) by (vm_compute; reflexivity).
        apply existsb_exists in row as ([addr size] & listed & eq). apply andb_true_iff in eq as [ea es].
        apply Z.eqb_eq in ea, es. cbn in ea, es; subst. exact listed.
      - split; [unfold Globals.relro_globA; intros [a b]; apply Z.leb_le in a; apply Z.ltb_lt in b; vm_compute in a, b; discriminate|lia]. }
    right. intros x range. split.
    - assert (aci : exists iv, In iv (H.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) by operation_cell.
      destruct aci as (iv & listed & lo & hi). right; left. exists iv. split; [exact listed|].
      pose proof (GzArmCallSAf.dslcb_ok AddrAS.d_sc_astr 40001 x ltac:(layout) range). lia.
    - exact (GzArmCallSAf.xoffb_ok AddrAS.d_sc_astr 40001 x ltac:(layout) range).
  Qed.

  Local Lemma arena_arg F R st m id head raw more lib entries pv g sp :
    H.AHEAP AI (ac_L F) R st (I.LBa F ((id,head,16+zlength raw)::more) lib) m ->
    (forall x, gzfpA (bmapA entries lib) pv g x -> in_ablk3 lib x) ->
    0 < head -> rw_cells psegsAS m (head+16) [CB (length raw) (F_fmt_fp_lib.zb raw)] ->
    Forall (fun x => 0 <= x < 256) raw -> In 0 raw ->
    check m (bmapA entries lib) pv g (I.LBa F ((id,head,16+zlength raw)::more) lib)
      sp (wz RATP_A) (wz (head+16)) (P.PA_s (GzPutArmsS.cstr_before_nul raw)).
  Proof.
    intros heap fp positive cells valid nul.
    pose (str := GzPutArmsS.cstr_before_nul raw). fold str.
    destruct (S.arena_bytes _ _ _ _ cells valid nul) as (prefix & proper & fits). fold str in prefix, proper, fits.
    set (size := 16+zlength raw) in *. set (blk := (id,head,size) : ablk3) in *.
    set (blocks := I.LBa F (blk::more) lib) in *.
    assert (inside : In (GzCallA.to_ablockS blk) blocks).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. left; reflexivity. }
    pose proof (H.AI_block AI _ _ _ _ _ id head size heap inside) as (_ & (_ & _ & top & aligned) & _).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap inside) as (low & _).
    change (B.AIMG_HI <= head) in low.
    pose proof (@ATOP_range rc) as (_ & upper). unfold ATOP_MAX in upper.
    assert (nonneg : 0 <= zlength str) by (unfold zlength; lia).
    destruct (AHeapSlackSA.AI_SA_slack8 _ _ _ _ _ id head size (head+16+zlength str+1) heap inside
              ltac:(unfold size; lia)) as (slack & extra & endaddr & pad & _).
    cbn [V.arg_vpA]. rewrite (unsigned_lit (head+16)) by (unfold size in top; lia).
    exists slack. split.
    - change (F_fmt_fp_lib.zb str ++ Z_to_bv 8 0 :: slack) with (F_fmt_fp_lib.zb str ++ [Z_to_bv 8 0] ++ slack).
      rewrite app_assoc. apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact prefix|].
      rewrite length_app, F_fmt_fp_lib.zb_length, Nat2Z.inj_add. change (Z.of_nat (length str)) with (zlength str).
      change (Z.of_nat (length [Z_to_bv 8 0])) with 1. replace (head+16+(zlength str+1)) with (head+16+zlength str+1) by lia. exact extra.
    - split; [exact proper|]. split; [exact pad|]. split; [lia|].
      assert (bound : head+16+zlength str+1+zlength slack <= ATOP).
      { pose proof (@ATOP_al16 rc) as atop16. clear -endaddr top atop16. Z.div_mod_to_equations; lia. }
      split; [lia|]. split; [now left|]. split.
      + intros x xr seen. destruct (fp x seen) as ([[kid ka] kn] & listed & kr).
        set (other := (kid,ka,kn) : ablk3).
        assert (other_in : In (GzCallA.to_ablockS other) blocks) by exact (from_lib F (blk::more) lib other listed).
        assert (neq : GzCallA.to_ablockS blk <> GzCallA.to_ablockS other).
        { pose proof (H.AI_blocks_nodup AI _ _ _ _ _ heap) as unique.
          unfold blocks, I.LBa in unique. rewrite map_app in unique. rewrite <- app_assoc in unique.
          apply NoDup_app_remove_l in unique. cbn [map app] in unique. apply NoDup_cons_iff in unique as [only _].
          intros same. apply only. change (In (GzCallA.to_ablockS blk) (map GzCallA.to_ablockS (more++lib) ++ ac_fk F)). rewrite same. apply in_or_app; left. apply in_map. apply in_or_app; right. exact listed. }
        pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap inside other_in neq) as apart.
        change (head+size <= ka \/ ka+kn <= head) in apart.
        pose proof (H.AI_block AI _ _ _ _ _ kid ka kn heap other_in) as (_ & (_ & _ & _ & align) & _).
        change (ka <= x < ka+kn) in kr.
        clear -xr endaddr kr apart align. Z.div_mod_to_equations; lia.
      + right. split.
        * exists blk. split; [exact inside|]. change (head <= head+16 /\ head+16+(zlength str+1) <= head+size).
          unfold size; lia.
        * intros x xr. split.
          -- eapply (C.gzc_aclient_heapA AI) with (k:=blk); [exact inside|].
             change (head <= x < head+size). unfold size; lia.
          -- apply (GzArmCallSAf.xoffb_ok B.AIMG_HI (ATOP_MAX-B.AIMG_HI) x); [layout|].
             unfold ATOP_MAX. unfold size in top. lia.
  Qed.

  Theorem call_arguments F R d s m c la lib err slot pv g id tail head raw k n width sp a1 a2 a3 a4 a5 a6 a7 :
    I.MemInvAo LibRepFullA.librepFullA LibRep.hpA AI F R d s m c la lib err -> dinv d ->
    (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> nthN slot (pws c) 0 = pv ->
    d_arena d = (id,16+zlength raw)::tail -> mv_arena c = head ->
    rw_cells psegsAS m (head+16) [CB (length raw) (F_fmt_fp_lib.zb raw)] ->
    Forall (fun x => 0 <= x < 256) raw -> In 0 raw ->
    rw_cells psegsAS m AddrAS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
    (k < 9)%N -> 0 <= n < 2^32 -> 0 <= width <= GzPrintfArmS.ASTR_MAX ->
    SA_A48_proof.pf_regs48 k n (head+16) width a1 a2 a3 a4 ->
    checks m (bmapA (d_blocks d) lib) pv g (I.LBa F la lib) sp (wz RATP_A)
      [a2;a3;a4;a5;a6;a7] (GzPrintfArmS.pf_args k n (GzPutArmsS.cstr_before_nul raw) width).
  Proof.
    intros mem dinv slot_range handle ptr ledger <- raw_cell valid nul first k_range n_range width_range regs.
    pose proof mem as (_ & _ & _ & chain & _ & heap & librep & _).
    assert (inv : astr_okSA m) by (unfold I.MemInvAo in mem; tauto).
    destruct (S.arena_head _ _ _ _ _ _ _ _ ledger chain) as (more & -> & pos).
    pose proof (Lbl.lbl_ptr_nodupA _ _ _ _ (H.AI_hb_ids AI _ _ _ _ _ heap)) as unique.
    destruct (RepLaws.LR_GZ_REP_LAW_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
      GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA m d (pws c) _ lib slot g librep
      slot_range (proj2 (di_ids _ dinv)) unique handle) as ([rep _] & _). rewrite ptr in rep.
    pose proof (footprint_in _ _ _ _ _ _ _ rep) as footprint.
    eapply GzipPrintfArgumentsA.call; [exact k_range|exact n_range|exact width_range|exact regs| |].
    - intros _. eapply arena_arg; eassumption.
    - intros _. eapply precision_arg; eassumption.
  Qed.
End Memory.
