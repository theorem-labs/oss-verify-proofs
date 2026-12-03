(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation REP := (gzrep PS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).

 
Definition gz_err0U (g : gzst) : gzst := gz_error_m g Z_OK None None.
Lemma gz_err0U_eq : forall g, gz_err0U g = gz_set_msg GzNoMsg (gz_set_err 0 g).
Proof. reflexivity. Qed.

 
Lemma gzrep_fieldsCU : forall m L p g, REP m L p g ->
  exists pa ma ia oa : Z,
    rw_cells PS m (p + 120) [c4 (gz_err g)]
    /\ rw_cells PS m (p + 128) [c8 ma]
    /\ gzrest PS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g pa ma ia oa
    /\ blk_is L (gz_self g) p 248 /\ gz_ranges g /\ gz_apart L g p.
Proof.
  intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                  & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
  exists pa, ma, ia, oa.
  unfold gz_cells in CL.
  match type of CL with rw_cells _ _ _ ?cs =>
    assert (E : cs = firstn 23 cs ++ [c4 (gz_err g)] ++ [CB 4 pad2] ++ [c8 ma] ++ skipn 26 cs) by reflexivity end.
  rewrite E in CL. cbn [firstn skipn] in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m p _ _)) in CL. destruct CL as [_ CL].
  cbn [cells_size csize c4 c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + (4 + (4 + (8 + (4 + (4 + (8 + (8 + (4 + (4 + (4 + (4 + (8 + (4 + (4 + (4
           + (4 + (4 + (4 + (8 + 0)))))))))))))))))))))))) with (p + 120) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m (p + 120) _ _)) in CL. destruct CL as [C120 CL].
  cbn [cells_size csize c4 c8] in CL. replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m (p + 124) _ _)) in CL. destruct CL as [_ CL].
  cbn [cells_size csize c4 c8] in CL. replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m (p + 128) _ _)) in CL. destruct CL as [C128 _].
  exact (conj C120 (conj C128 (conj RS (conj BS (conj RG AP))))).
Qed.

 
Lemma buf_ok_agree_vU : forall (m m' : mem) L L' o ba lo hi,
  buf_ok PS m L o ba lo hi ->
  (forall b s, o = Some (b, s) -> L' b = L b) ->
  (forall b s k a, o = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
     m' (wa a) = m (wa a)) ->
  buf_ok PS m' L' o ba lo hi.
Proof.
  intros m m' L L' o ba lo hi H HL Ha. destruct o as [[b s]|]; [|exact I].
  destruct H as ((k & Hk & HA & Hn) & Hlh & Hh & j1 & j2 & Hc).
  split; [exists k; rewrite (HL b s eq_refl); auto|]. split; [exact Hlh|]. split; [exact Hh|]. exists j1, j2.
  apply (GzReadFrameU.grfu_rw_cells_agree PS m m' ba _ Hc). intros a Hr. apply (Ha b s k a eq_refl Hk).
  cbn [cells_size csize] in Hr. lia.
Qed.



Lemma gzrep_err0U : forall (m m2 : mem) (L L' : N -> option block) (p : Z) (g : gzst),
  REP m L p g ->
  (forall b0, b0 = gz_self g \/ In b0 (gz_owned (gz_set_msg GzNoMsg g)) -> L' b0 = L b0) ->
  (forall a, gzfp L p (gz_set_msg GzNoMsg g) a -> ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
     m2 (wa a) = m (wa a)) ->
  rw_cells PS m2 (p + 120) [c4 0] -> rw_cells PS m2 (p + 128) [c8 0] ->
  REP m2 L' p (gz_err0U g).
Proof.
  intros m m2 L L' p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) HL Ha N120 N128.
  rewrite gz_err0U_eq.
  pose proof (rw_cells_bound PS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
   
  assert (OW : forall b0, In b0 (gz_owned (gz_set_msg GzNoMsg g)) -> In b0 (gz_owned g) /\ b0 <> gz_self g).
  { intros b0 H0. pose proof (owned_drop_msg g b0 H0) as H1. split; [exact H1|].
    exact (owned_not_self L g p b0 Hap Hs H1). }
  assert (AW : forall b0 k a, In b0 (gz_owned (gz_set_msg GzNoMsg g)) -> L b0 = Some k ->
               blk_addr k <= a < blk_addr k + blk_size k -> m2 (wa a) = m (wa a)).
  { intros b0 k a H0 Hk Hr2. destruct (OW b0 H0) as [Ho NE].
    pose proof (Hap b0 k Ho Hk) as AP0.
    apply Ha.
    - right. exists b0, k.
      split; [change (gz_blks (gz_set_msg GzNoMsg g)) with (gz_self (gz_set_msg GzNoMsg g) :: gz_owned (gz_set_msg GzNoMsg g));
              right; exact H0|].
      split; [exact NE|]. split; [exact Hk| exact Hr2].
    - lia.
    - lia. }
  assert (AS : forall a, p <= a < p + 248 -> ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
               m2 (wa a) = m (wa a)).
  { intros a Hr2 H1 H2. apply Ha; [left; exact Hr2| exact H1| exact H2]. }
   
  unfold gz_cells in Hc.
  match type of Hc with rw_cells _ _ _ ?cs =>
    assert (E : cs = firstn 23 cs ++ [c4 (gz_err g)] ++ [CB 4 pad2] ++ [c8 ma] ++ skipn 26 cs) by reflexivity end.
  rewrite E in Hc. clear E. cbn [firstn skipn] in Hc.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m p _ _)) in Hc. destruct Hc as [CA Hc].
  cbn [cells_size csize c4 c8] in Hc.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + (4 + (4 + (8 + (4 + (4 + (8 + (8 + (4 + (4 + (4 + (4 + (8 + (4 + (4 + (4
           + (4 + (4 + (4 + (8 + 0)))))))))))))))))))))))) with (p + 120) in Hc by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m (p + 120) _ _)) in Hc. destruct Hc as [_ Hc].
  cbn [cells_size csize c4 c8] in Hc. replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) in Hc by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m (p + 124) _ _)) in Hc. destruct Hc as [CP2 Hc].
  cbn [cells_size csize c4 c8] in Hc. replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) in Hc by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app PS m (p + 128) _ _)) in Hc. destruct Hc as [_ CZ].
  cbn [cells_size csize c4 c8] in CZ. replace (p + 128 + Z.of_nat (8 + 0)) with (p + 136) in CZ by lia.
  pose proof (rw_cells_bound PS _ _ _ CA) as [BA0 BA1]. cbn [cells_size csize c4 c8] in BA1.
  pose proof (rw_cells_bound PS _ _ _ CZ) as [BZ0 BZ1]. cbn [cells_size csize c4 c8] in BZ1.
  assert (CA2 := GzReadFrameU.grfu_rw_cells_agree PS m m2 p _ CA
                   ltac:(intros a Hr2; cbn [cells_size csize c4 c8] in Hr2; apply AS; lia)).
  assert (CP22 := GzReadFrameU.grfu_rw_cells_agree PS m m2 (p + 124) _ CP2
                    ltac:(intros a Hr2; cbn [cells_size csize c4 c8] in Hr2; apply AS; lia)).
  assert (CZ2 := GzReadFrameU.grfu_rw_cells_agree PS m m2 (p + 136) _ CZ
                   ltac:(intros a Hr2; cbn [cells_size csize c4 c8] in Hr2; apply AS; lia)).
  assert (Hc2 : rw_cells PS m2 p (gz_cells (gz_set_msg GzNoMsg (gz_set_err 0 g)) pa 0 ia oa nx st jk hw ef rs fn ni no ao
                                    pad1 pad2 zr1 zr2)).
  { unfold gz_cells.
    match goal with |- rw_cells _ _ _ ?cs =>
      assert (E : cs = firstn 23 cs ++ [c4 0] ++ [CB 4 pad2] ++ [c8 0] ++ skipn 26 cs) by reflexivity end.
    rewrite E. clear E. cbn [firstn skipn].
    apply (proj2 (Malloc_ifaceP.rw_cells_app PS m2 p _ _)). split; [exact CA2|].
    cbn [cells_size csize c4 c8].
    replace (p + Z.of_nat (4 + (4 + (8 + (8 + (4 + (4 + (8 + (4 + (4 + (8 + (8 + (4 + (4 + (4 + (4 + (8 + (4 + (4 + (4
             + (4 + (4 + (4 + (8 + 0)))))))))))))))))))))))) with (p + 120) by lia.
    apply (proj2 (Malloc_ifaceP.rw_cells_app PS m2 (p + 120) _ _)). split; [exact N120|].
    cbn [cells_size csize c4 c8]. replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) by lia.
    apply (proj2 (Malloc_ifaceP.rw_cells_app PS m2 (p + 124) _ _)). split; [exact CP22|].
    cbn [cells_size csize c4 c8]. replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) by lia.
    apply (proj2 (Malloc_ifaceP.rw_cells_app PS m2 (p + 128) _ _)). split; [exact N128|].
    cbn [cells_size csize c4 c8]. replace (p + 128 + Z.of_nat (8 + 0)) with (p + 136) by lia.
    exact CZ2. }
  assert (Hap' : gz_apart L' (gz_set_msg GzNoMsg (gz_set_err 0 g)) p).
  { intros b0 k H0 Hk. rewrite (HL b0 (or_intror H0)) in Hk. exact (Hap b0 k (proj1 (OW b0 H0)) Hk). }
  assert (Hs' : blk_is L' (gz_self (gz_set_msg GzNoMsg (gz_set_err 0 g))) p 248).
  { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_introl eq_refl)). auto. }
  assert (Hrest' : gzrest PS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 L' p (gz_set_msg GzNoMsg (gz_set_err 0 g)) pa 0 ia oa).
  { destruct Hrest as (Hpb & Hpc & _ & Hbuf & Hst).
    split.
    { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_intror (in_owned_path _))). auto. }
    split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (GzReadFrameU.grfu_rw_cells_agree PS m m2 pa _ Hpc). intros a Hr2.
      apply (AW _ k a (in_owned_path _) Hk). cbn [cells_size csize] in Hr2. lia. }
    split; [reflexivity|].
    split.
    { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
      - apply (buf_ok_agree_vU m m2 L L' _ _ _ _ Hi).
        + intros b0 s0 E. exact (HL b0 (or_intror (in_owned_in (gz_set_msg GzNoMsg (gz_set_err 0 g)) b0 s0 E))).
        + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_in (gz_set_msg GzNoMsg (gz_set_err 0 g)) b0 s0 E) Hk Hr2).
      - apply (buf_ok_agree_vU m m2 L L' _ _ _ _ Ho).
        + intros b0 s0 E. exact (HL b0 (or_intror (in_owned_out (gz_set_msg GzNoMsg (gz_set_err 0 g)) b0 s0 E))).
        + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_out (gz_set_msg GzNoMsg (gz_set_err 0 g)) b0 s0 E) Hk Hr2). }
    { unfold gz_strm_ok in *. cbn [gz_set_msg gz_set_err gz_strm] in *. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
      - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
        apply (GzReadFrameU.gz_defrepC_agree m m2 L L' (p + 136) z ds Hd).
        + intros b0 Hb0. apply HL. right. apply in_owned_strm. cbn [gz_set_msg gz_set_err gz_strm]. rewrite Es. exact Hb0.
        + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
          * apply AS; lia.
          * assert (Ho : In b0 (gz_owned (gz_set_msg GzNoMsg (gz_set_err 0 g))))
              by (apply in_owned_strm; cbn [gz_set_msg gz_set_err gz_strm]; rewrite Es; exact Hb0).
            exact (AW b0 k a Ho Hk2 Hr2).
      - apply (GzReadFrameU.gz_infrepC_agree m m2 L L' (p + 136) z st0 Hst).
        + intros b0 Hb0. apply HL. right. apply in_owned_strm. cbn [gz_set_msg gz_set_err gz_strm]. rewrite Es. exact Hb0.
        + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
          * apply AS; lia.
          * assert (Ho : In b0 (gz_owned (gz_set_msg GzNoMsg (gz_set_err 0 g))))
              by (apply in_owned_strm; cbn [gz_set_msg gz_set_err gz_strm]; rewrite Es; exact Hb0).
            exact (AW b0 k a Ho Hk2 Hr2). } }
  exists pa, 0, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact Hs'|]. split; [exact Hc2|].
  do 4 (split; [assumption|]).
  split.
  { clear - Hr. assert (S0 : gz_s32 0) by (unfold gz_s32; lia).
    revert Hr. unfold gz_ranges, gz_bytes_ok. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
  split; [exact Hrest'|].
  split; [exact Hb|]. split; [exact Hm|]. exact Hap'.
Qed.
