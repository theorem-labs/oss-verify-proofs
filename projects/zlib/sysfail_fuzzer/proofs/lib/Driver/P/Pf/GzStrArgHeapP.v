(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMalloc_ifaceP GzRheapLawsP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzStateP GzVprintfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
Import ListNotations.
Open Scope Z_scope.

 
Lemma pad8_le_heapP : forall y T, y <= T -> T mod 8 = 0 -> y + (- y) mod 8 <= T.
Proof. intros y T H HT. Z.div_mod_to_equations. lia. Qed.
Lemma mod16_mod8_heapP : forall x, x mod 16 = 0 -> x mod 8 = 0.
Proof. intros x H. Z.div_mod_to_equations. lia. Qed.

Section StrArgHeap.
  Context {rc : runConstT}.

  Lemma strarg_heapP : forall (st : PState) (LB LBs : list block) (m : word -> option byte) (p : bptr) (A n : Z)
      (str : list Z) (L : N -> option block) (pv : Z) (g : gzst) (sp tp : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP st LB m ->
    In (p, A, 16 + n) LB -> In (p, A, 16 + n) LBs ->
    Z.of_nat (length str) + 1 <= n ->
    bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS m (A + 16) (map (Z_to_bv 8) (str ++ [0])) ->
    Forall (fun v => 0 < v < 256) str ->
    (forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
       ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp x) ->
    (forall a, GzStateP.gzfp L pv g a ->
       exists k, In k LB /\ blk_id k <> blk_id (p, A, 16 + n) /\ blk_addr k <= a < blk_addr k + blk_size k) ->
    GzVprintfS.arg_vp GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient
      m L pv g LBs sp tp (Z_to_bv 64 (A + 16)) (Printf_model.PA_s str).
  Proof.
    intros st LB LBs m p A n str L pv g sp tp HP INB INBs SLEN BYS STRB XS0 FPK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB)
      as (BRa & BRb & BRc & BRd & BRe).
    cbn [blk_addr blk_size blk_id fst snd] in BRa, BRb, BRc, BRd, BRe, FPK.
    pose proof (@ATOP_range rc) as ARx. unfold ATOP_MIN, ATOP_MAX in ARx.
    cbn [GzVprintfS.arg_vp].
    assert (UAS : bv_unsigned (Z_to_bv 64 (A + 16)) = A + 16) by (apply unsigned_lit; lia).
    rewrite UAS.
    pose proof BYS as BYS2. rewrite map_app in BYS2. cbn [map] in BYS2.
    destruct (GzRheapLawsP.gz_rheap_slack_P st LB m (p, A, 16 + n) (A + 16) (map (Z_to_bv 8) str) HP INB BYS2
                ltac:(cbn [blk_addr fst snd]; lia)
                ltac:(cbn [blk_addr blk_size fst snd]; rewrite length_map; lia))
      as (slk & BSLK & LSLK).
    rewrite length_map in LSLK.
    remember ((- (A + 16 + Z.of_nat (length str) + 1)) mod 8) as nS eqn:ENS.
    pose proof (Z.mod_pos_bound (- (A + 16 + Z.of_nat (length str) + 1)) 8 ltac:(lia)) as NBS.
    rewrite <- ENS in NBS.
    assert (SLKE : slk = firstn (Z.to_nat nS) slk ++ skipn (Z.to_nat nS) slk) by (symmetry; apply firstn_skipn).
    assert (LFS : length (firstn (Z.to_nat nS) slk) = Z.to_nat nS) by (apply firstn_length_le; lia).
     
    assert (PADA : A + 16 + Z.of_nat (length str) + 1 + nS <= ATOP).
    { rewrite ENS. apply pad8_le_heapP; [lia| exact (mod16_mod8_heapP _ ATOP_al16)]. }
     
    assert (NOTFP : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 + nS -> ~ GzStateP.gzfp L pv g x).
    { intros x Hx FP. destruct (FPK x FP) as (k & INK & NE & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INK)
        as (_ & KAL & _).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _
                  (p, A, 16 + n) k HP INB INK (fun E => NE (eq_sym E))) as [DJ|DJ];
        cbn [blk_addr blk_size fst snd] in DJ.
      - assert (PADK : A + 16 + Z.of_nat (length str) + 1 + nS <= blk_addr k).
        { rewrite ENS. apply pad8_le_heapP; [lia| exact (mod16_mod8_heapP _ KAL)]. }
        lia.
      - lia. }
    exists (firstn (Z.to_nat nS) slk).
    split.
    { rewrite SLKE in BSLK. rewrite app_comm_cons, app_assoc in BSLK.
      exact (proj1 (proj1 (bytes_at_app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS m (A + 16) _ _) BSLK)). }
    split; [exact STRB|].
    unfold Prelim.zlength. rewrite LFS. rewrite Z2Nat.id by lia.
    split; [lia|].
    split; [lia|].
    split; [lia|].
    split.
    { unfold GzCallP.gz_str_kept. intros x Hx.
      assert (Hx' : A + 16 <= x < A + 16 + Z.of_nat (length str) + 1) by lia.
      split; [right; right; exists (p, A, 16 + n); split; [exact INBs| cbn [blk_addr blk_size fst snd]; lia]
             | exact (XS0 x Hx')]. }
    split; [left; exact PADA|].
    intros x Hx. exact (NOTFP x ltac:(lia)).
  Qed.
End StrArgHeap.
