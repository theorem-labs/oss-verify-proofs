(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image ZBridge Frame RunConst Arr Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA ShadowWrA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS RTlsA ArmStmtSA GzCallInstSA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA ASpKitE0 A_zallocAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcHkStmtAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA.
Import ListNotations.
Local Open Scope Z_scope.

Definition writes (pv a:Z) := (pv<=a<pv+112) \/ (PAEF_BLOCK+8<=a<PAEF_BLOCK+12) \/ (RTlsA.RERRNO_A<=a<RTlsA.RERRNO_A+4).
Section Frame.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  Variable (blocks : list ABase.ablock) (sp pv : Z) (m m' : word -> option byte).
  Let safe a := GzCallInstSA.gzc_aclientA AI blocks sp a /\ ~ writes pv a.
  Hypothesis frame : GzCallInstSA.gzc_apresA AI blocks sp (writes pv) m m'.
  Hypothesis stream_low : AddrAS.img_hi <= pv.
  Hypothesis stream_high : pv + 112 <= ATOP.
  Hypothesis stream_range : amem_rng pv 112.
  Local Lemma agree : DrvAgree.magree psegsAS safe m m'.
  Proof. intros a range [client outside]. exact (frame a range client outside). Qed.

  Local Ltac constants := unfold PAEF_BLOCK, RTlsA.RERRNO_A in *.
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Lemma static lo n a :
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= lo /\ lo+n <= snd iv) ->
    lo+n <= AddrAS.img_hi -> (lo+n <= PAEF_BLOCK+8 \/ PAEF_BLOCK+12 <= lo) ->
    (lo+n <= RTlsA.RERRNO_A \/ RTlsA.RERRNO_A+4 <= lo) -> lo <= a < lo+n -> safe a.
  Proof.
    intros entry low sched err inside. split.
    - exact (GzCallInstSA.gzc_aci_client AI blocks sp lo n a entry inside).
    - unfold writes. pose proof stream_low. lia.
  Qed.
  Local Ltac numbers := first [apply Z.leb_le; reflexivity |left; apply Z.leb_le; reflexivity |right; apply Z.leb_le; reflexivity].
  Local Lemma above a : ATOP <= a -> sp <= a < 2^47 -> safe a.
  Proof.
    intros heap stack. split; [left; lia|]. pose proof stream_high. pose proof (@ATOP_lo rc).
    unfold writes. constants. unfold ATOP_MIN in *. lia.
  Qed.

  Lemma auxv B : sp <= B -> RTlsA.rauxv_okA m B -> RTlsA.rauxv_okA m' B.
  Proof.
    intros below (av & vals & r & rnd & cell & arg & random & bounds).
    exists av, vals, r, rnd. split; [|split; [|split; [|exact bounds]]].
    - eapply DrvAgree.rw_cells_magree; [exact agree|exact cell|]. intros a range.
      eapply (static RAUXV_CELL 8); [region|numbers|numbers|numbers|exact range].
    - eapply DrvAgree.bytes_at_magree; [exact agree|exact arg|]. intros a range.
      rewrite u64s_length in range. apply above; lia.
    - eapply DrvAgree.bytes_at_magree; [exact agree|exact random|]. intros a range.
      rewrite Mem.length_le8 in range. apply above; lia.
  Qed.

  Lemma system z : GzCallInstSA.gzc_sys_cellsA m z -> GzCallInstSA.gzc_sys_cellsA m' z.
  Proof.
    intros sys. eapply SysCellsP.sys_cells_magree; [exact agree| |exact sys].
    intros a range. eapply (static (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
      (TrampSysStmt.SYS_END AddrAS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)); [region|numbers|numbers|numbers|lia].
  Qed.

  Local Lemma shadow a : 0 <= a < 2^47 ->
    (ATOP <= a \/ ABase.in_ranges (AMalloc_iface.aci AI) a) ->
    m' (wa (shadow_of a)) = m (wa (shadow_of a)) /\
    (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None).
  Proof.
    intros range client. assert (band : SHB <= shadow_of a < HIGHMEM_LO).
    { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
    apply frame.
    - unfold SHB, HIGHMEM_LO in band. lia.
    - right; right; right. exists a. split.
      + destruct client as [heap|global]; [left; lia|right; left; exact global].
      + apply GzCallInstSA.gzc_shadow_of_shad.
    - unfold writes. pose proof stream_range as geometry. unfold amem_rng in geometry.
      constants. unfold SHB, HIGHMEM_LO in *. lia.
  Qed.

  Lemma globals : ArmStmtSA.glob_shzSA m -> ArmStmtSA.glob_shzSA m'.
  Proof.
    intros global. apply (GlobalShadowA.gs_frame_AI_SA m m' global). intros a present.
    apply shadow; [|right; exact present]. destruct present as (iv & member & bounds).
    pose proof (AMalloc_iface.AI_aci_lo AI iv member). pose proof (AMalloc_iface.AI_aci_img AI iv member).
    unfold ABase.AIMG_HI in *. lia.
  Qed.

  Lemma stack D : 0 < D -> ATOP <= sp - D -> sp <= 2^47 ->
    stk_shz0 psegsAS m sp D -> stk_shw psegsAS m sp D ->
    stk_shz0 psegsAS m' sp D /\ stk_shw psegsAS m' sp D.
  Proof.
    intros positive above upper zero writable. pose proof (@ATOP_lo rc) as min. unfold ATOP_MIN in min.
    assert (keep : forall a, sp-D <= a < sp-D+D -> RtCellsHeapA.rd_keep psegsAS m m' (shadow_of a)).
    { intros a bound. assert (valid : 0 <= a < 2^47) by lia. assert (onstack : ATOP <= a) by lia. destruct (shadow a valid (or_introl onstack)) as [same wr]. exact (A_zallocAS.rd_keep_eq m m' _ same wr). }
    split; [eapply ASpKitE0.shz0_keepA; [exact zero|lia|lia|exact keep]
           |eapply ASpKitE0.shw_keepA; [exact writable|lia|lia|exact keep]].
  Qed.

  Lemma runtime L R st R' st' new : AMalloc_iface.AHEAP AI L R st blocks m ->
    AMalloc_iface.AHEAP AI L R' st' new m' ->
    GzCallInstSA.gzc_rt_cellsA m -> GzCallInstSA.gzc_rt_cellsA m'.
  Proof.
    intros before after (runtime & cnt & ptr & tls & _).
    split; [exact (RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ before after runtime)|].
    exists (Z_to_bv 64 0). split; [|split; [|split]].
    - eapply DrvAgree.rw_cells_magree; [exact agree|exact ptr|]. intros a range.
      eapply (static AddrAS.d__ZN14__interception13real_strerrorE 8); [region|numbers|numbers|numbers|exact range].
    - pose proof (AMalloc_iface.AI_relro AI _ _ _ _ _ before) as old.
      pose proof (AMalloc_iface.AI_relro AI _ _ _ _ _ after) as new_ro.
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI in old, new_ro.
      eapply RtCellsHeapA.rw_cells_keep; [exact tls|]. intros a range. cbn in range.
      apply RtCellsHeapA.rd_keep_none; [apply old|apply new_ro]; lia.
    - change (rw_cells psegsAS m' (ABase.ATP+16) [C4 (Z_to_bv 64 0)]). eapply AInstanceFSA.AI_SA_tp16; exact after.
    - vm_compute; reflexivity.
  Qed.
End Frame.
