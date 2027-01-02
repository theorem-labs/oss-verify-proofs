(*                         (                   ; the SI / SD tops' strm->msg string,                   ): NEW AU text,
   tree path D17b/DUAU/Tr2/Sp/A_serKstrA.v. The K kit's kstrA (A_serKkitA l.203, the string dsl_ser_str hands to strlen,
   an ASan interceptor) for the two kinds of strm->msg pointer:
     [kstr_nullA]: msg = Z_NULL (no premise: the string clauses ask p <> 0);
     [kstr_romA]: a C string of the image (inflate's texts, MsgsTopA / A_msgbA; z_errmsg's, ErrMsgsA / A_errmsgbA): the
       bytes law MSB (A_msgbA.msgb_A / A_errmsgbA.errmsgb_A in A_notemsgS.msg_strA form, at EVERY memory with its
       shadow and window), the text's shadow and window at the base memory m0 (the law at glob_shzA), the runtime
       cells at m0 with its heap, the walk's window WT apart from the text and its shadow bytes, the stack below sp - 32
       (lo <= sp - 32 - 4096, above HIGHMEM_LO), and the footprint (the image, its shadow, strlen's stack window). strlen's facts at
       each later memory m' come from MSB at m' (bytes), shz carried by the munch over WT, asan_win by wmono,
       RtCellsHeapA.rt_cellsA_heap / RtStrlenA.rt_real_slotsA (runtime cells), ZdDeflRepA.mapped_of_stkA (stack).
   Local: kst_len, kst_rdn_nth. Statements                   *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA Callee6a CalleeI6a CalleeF6a RtCellsA RtCellsHeapA RtStrlenA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serStrA A_serKeptA A_notemsgS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKkitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Local Lemma kst_len : forall strz, length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes strz) = length strz.
Proof. intros strz. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes. apply length_map. Qed.

(** a read of n bytes gives each byte *)
Local Lemma kst_rdn_nth : forall segs (m : mem) n a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.rdn segs m (wa a) n = Some bs ->
  forall i, (i < n)%nat -> mrd segs m (wa (a + Z.of_nat i)) = nth_error bs i.
Proof.
  intros segs m n. induction n as [|n IH]; intros a bs R i Hi; [lia|].
  rewrite rdn_unfold in R. destruct (mrd segs m (wa a)) as [b|] eqn:E; [|discriminate R].
  rewrite wa_succ in R. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.rdn segs m (wa (a + 1)) n) as [r|] eqn:R'; [|discriminate R].
  injection R as <-. destruct i as [|i].
  - rewrite Z.add_0_r. exact E.
  - cbn [nth_error]. replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. exact (IH (a + 1) r R' i ltac:(lia)).
Qed.

Section KstrA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** strm->msg = Z_NULL *)
  Lemma kstr_nullA : forall L RNG st LB LB1 WT (sp lo : Z) (m0 : mem) (str slack : list byte),
    kstrA AI L RNG st LB LB1 WT sp lo m0 0 str slack.
  Proof.
    intros L RNG st LB LB1 WT sp lo m0 str slack. unfold kstrA.
    split; [lia|]. split; intros H; exfalso; exact (H eq_refl).
  Qed.

  (** strm->msg = a C string of the image *)
  Lemma kstr_romA : forall L RNG st LB LB1 WT (sp lo : Z) (m0 : mem) (p : Z) (strz : list Z),
    (forall m : mem, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
       shz psegs m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m p strz) ->
    0 < p ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m0 ->
    shz psegs m0 p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m0 p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m0 -> AHEAPa L RNG st LB1 m0 ->
    (forall x, p <= x < p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1 -> outside WT x) ->
    disjoint_from WT (shadow_of p) (Z.of_nat (nshz p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> lo <= sp - 32 - 4096 ->
    HIGHMEM_LO <= sp - 32 - 4096 -> sp - 32 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 32 - 4096) 4096 ->
    exists slack, kstrA AI L RNG st LB LB1 WT sp lo m0 p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes strz) slack.
  Proof.
    intros L RNG st LB LB1 WT sp lo m0 p strz MSB P0 MI0 SHZ0 AW0 RT0 HP0 OUT DSH ILO LOS HMS SPH RIMG RISH RSTK.
    destruct (MSB m0 MI0 SHZ0 AW0) as (sl0 & RD0 & NZ0 & SL0 & RG0 & IL0 & IH0 & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
    exists sl0. unfold kstrA. rewrite kst_len.
    split; [lia|].
    split.
    { intros _. split; [lia|]. split.
      { left. unfold SHB. lia. }
      split.
      { left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia. }
      split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at. rewrite length_app, kst_len. cbn [length].
        split; [lia|]. split; [lia|].
        intros i Hi.
        rewrite (kst_rdn_nth psegs m0 _ p _ RD0 i ltac:(lia)).
        destruct (Nat.lt_ge_cases i (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes strz))) as [L1|L1].
        - rewrite !nth_error_app1 by exact L1. reflexivity.
        - rewrite kst_len in L1. rewrite !nth_error_app2 by (rewrite kst_len; exact L1). rewrite kst_len.
          replace (i - length strz)%nat with 0%nat by lia. reflexivity. }
      intros x Hx. left. apply OUT. lia. }
    intros _ m' HP' MU WM _ MI' STK' SS'.
    assert (SHZ' : shz psegs m' p (Z.of_nat (length strz) + 1)).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.shz_munch WT m0 m' p); [lia| lia| exact SHZ0| exact MU| exact DSH]. }
    assert (AW' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m' p (Z.of_nat (length strz) + 1)).
    { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.asan_win_wmono m0 m' p _ AW0 WM). }
    destruct (MSB m' MI' SHZ' AW') as (sl & RD & NZ & SL & RG & IL & IH & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
    exists sl. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serStrA.strlen_okA. rewrite kst_len.
    split; [exact RD|].
    split; [exact NZ|].
    split; [exact SL|].
    split; [lia|].
    split; [lia|].
    split; [exact SHZ'|].
    split; [exact AW'|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m0 _ _ _ _ m' HP0 HP' RT0)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtStrlenA.rt_real_slotsA m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP'))|].
    split; [exact MI'|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia|].
    split; [lia|].
    split; [exact SS'|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.mapped_of_stkA m' lo (sp - 32));
            [exact STK'| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia| exact ILO]|].
    split; [left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO in *; lia|].
    split; [exact RIMG|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; exact RSTK|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RIMG| lia| lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serStrA.shadow_of_divT in RISH. unfold SHB in RISH.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RISH| |]; clear - IL IH P0; Z.div_mod_to_equations; lia.
  Qed.
End KstrA.
