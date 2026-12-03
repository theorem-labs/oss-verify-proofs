(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image ZBridge Frame RunConst Arr Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ShadowWrA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS RTlsA ArmStmtSAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitE0 A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Import ListNotations.
Local Open Scope Z_scope.

Definition writes (pv a:Z) := (pv<=a<pv+112) \/ (PAEF_BLOCK+8<=a<PAEF_BLOCK+12) \/ (RTlsA.RERRNO_A<=a<RTlsA.RERRNO_A+4).
Section Frame.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Variable (blocks : list ABase.ablock) (sp pv : Z) (m m' : word -> option byte).
  Let safe a := GzCallInstSAU.gzc_aclientA AI blocks sp a /\ ~ writes pv a.
  Hypothesis frame : GzCallInstSAU.gzc_apresA AI blocks sp (writes pv) m m'.
  Hypothesis stream_low : AddrAUS.img_hi <= pv.
  Hypothesis stream_high : pv + 112 <= ATOP.
  Hypothesis stream_range : amem_rng pv 112.
  Local Lemma agree : DrvAgree.magree psegsAUS safe m m'.
  Proof. intros a range [client outside]. exact (frame a range client outside). Qed.

  Local Ltac constants := unfold PAEF_BLOCK, RTlsA.RERRNO_A in *.
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Lemma static lo n a :
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= lo /\ lo+n <= snd iv) ->
    lo+n <= AddrAUS.img_hi -> (lo+n <= PAEF_BLOCK+8 \/ PAEF_BLOCK+12 <= lo) ->
    (lo+n <= RTlsA.RERRNO_A \/ RTlsA.RERRNO_A+4 <= lo) -> lo <= a < lo+n -> safe a.
  Proof.
    intros entry low sched err inside. split.
    - exact (GzCallInstSAU.gzc_aci_client AI blocks sp lo n a entry inside).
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

  Lemma system z : GzCallInstSAU.gzc_sys_cellsA m z -> GzCallInstSAU.gzc_sys_cellsA m' z.
  Proof.
    intros sys. eapply SysCellsP.sys_cells_magree; [exact agree| |exact sys].
    intros a range. eapply (static (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)); [region|numbers|numbers|numbers|lia].
  Qed.

  Local Lemma shadow a : 0 <= a < 2^47 ->
    (ATOP <= a \/ ABase.in_ranges (AMalloc_iface.aci AI) a) ->
    m' (wa (shadow_of a)) = m (wa (shadow_of a)) /\
    (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None).
  Proof.
    intros range client. assert (band : SHB <= shadow_of a < HIGHMEM_LO).
    { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
    apply frame.
    - unfold SHB, HIGHMEM_LO in band. lia.
    - right; right; right. exists a. split.
      + destruct client as [heap|global]; [left; lia|right; left; exact global].
      + apply GzCallInstSAU.gzc_shadow_of_shad.
    - unfold writes. pose proof stream_range as geometry. unfold amem_rng in geometry.
      constants. unfold SHB, HIGHMEM_LO in *. lia.
  Qed.

  Lemma globals : ArmStmtSAU.glob_shzSAU m -> ArmStmtSAU.glob_shzSAU m'.
  Proof.
    intros global. apply (GlobalShadowAU.gs_frame_AI_SA m m' global). intros a present.
    apply shadow; [|right; exact present]. destruct present as (iv & member & bounds).
    pose proof (AMalloc_iface.AI_aci_lo AI iv member). pose proof (AMalloc_iface.AI_aci_img AI iv member).
    unfold ABase.AIMG_HI in *. lia.
  Qed.

  Lemma stack D : 0 < D -> ATOP <= sp - D -> sp <= 2^47 ->
    stk_shz0 psegsAUS m sp D -> stk_shw psegsAUS m sp D ->
    stk_shz0 psegsAUS m' sp D /\ stk_shw psegsAUS m' sp D.
  Proof.
    intros positive above upper zero writable. pose proof (@ATOP_lo rc) as min. unfold ATOP_MIN in min.
    assert (keep : forall a, sp-D <= a < sp-D+D -> RtCellsHeapA.rd_keep psegsAUS m m' (shadow_of a)).
    { intros a bound. assert (valid : 0 <= a < 2^47) by lia. assert (onstack : ATOP <= a) by lia. destruct (shadow a valid (or_introl onstack)) as [same wr]. exact (A_zallocA.rd_keep_eq m m' _ same wr). }
    split; [eapply ASpKitE0.shz0_keepA; [exact zero|lia|lia|exact keep]
           |eapply ASpKitE0.shw_keepA; [exact writable|lia|lia|exact keep]].
  Qed.

  Lemma runtime L R st R' st' new : AMalloc_iface.AHEAP AI L R st blocks m ->
    AMalloc_iface.AHEAP AI L R' st' new m' ->
    GzCallInstSAU.gzc_rt_cellsA m -> GzCallInstSAU.gzc_rt_cellsA m'.
  Proof. exact (RtCellsHeapA.rt_cellsA_heap AI L R st blocks m L R' st' new m'). Qed.
End Frame.
