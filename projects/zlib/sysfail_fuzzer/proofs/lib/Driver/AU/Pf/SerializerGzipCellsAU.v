(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).

Local Lemma bytes_of_known : forall segs (m : mem) (k : nat) a, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  (forall i, (i < k)%nat -> exists b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (a + Z.of_nat i)) = Some b) ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m a bs /\ length bs = k.
Proof.
  intros segs m k. induction k as [|k IH]; intros a H0 H1 H.
  - exists []. split; [| reflexivity]. split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. cbn [length] in Hi. lia.
  - destruct (H 0%nat ltac:(lia)) as (b & Hb). rewrite Z.add_0_r in Hb.
    assert (H' : forall i, (i < k)%nat -> exists b', mrd segs m (wa (a + 1 + Z.of_nat i)) = Some b').
    { intros i Hi. destruct (H (S i) ltac:(lia)) as (b' & E). exists b'.
      replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. exact E. }
    destruct (IH (a + 1) ltac:(lia) ltac:(lia) H') as (bs & (B0 & B1 & B2) & L).
    exists (b :: bs). split; [| cbn [length]; lia].
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact Hb.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B2. cbn [length] in Hi. lia.
Qed.

Local Lemma heap_byte : forall (m : mem) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= x < 2 ^ 64 -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) <> None ->
  exists b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = Some b.
Proof.
  intros m x Hx W. unfold AIMG_HI in Hx. unfold mrd. destruct (m (wa x)) as [b|] eqn:E; [exists b; reflexivity|].
  exfalso. apply W. unfold wview. rewrite E. rewrite wa_unsigned by lia.
  rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Section GzSite.
  Context {rc : runConstT}.
  Variable AI : AMallocIface.
  Hypothesis TAIL8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMallocTail.ablock_tail8 AI.

  Local Lemma ablock_upto8 : forall L RNG st LB m p A n x,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.HB p A n) LB -> A <= x <= A + n ->
    exists sl, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m x sl /\ Z.of_nat (length sl) = (- x) mod 8
               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG A (x - A + Z.of_nat (length sl)).
  Proof using TAIL8.
    intros L RNG st LB m p A n x AH Hin Hx.
    pose proof (AI_block AI L RNG st LB m p A n AH Hin) as (Hn & _ & _ & _ & _ & WR & _).
    pose proof (AI_block_bounds AI L RNG st LB m (HB p A n) AH Hin) as (B1 & B2 & B3).
    cbn [ab_addr ab_size] in B1, B2, B3.
    pose proof (@ATOP_hi rc) as AH2.
    destruct (TAIL8 L RNG st LB m p A n AH Hin) as (bt & BT & LBT & RT).
    destruct WR as (W0 & W1 & W2).
    pose proof (Z.mod_pos_bound (- x) 8 ltac:(lia)) as KB.
    pose proof (Z.mod_pos_bound (- (A + n)) 8 ltac:(lia)) as TB.
    assert (INB : forall j, (j < Z.to_nat (A + n - x))%nat -> exists b, mrd asegs m (wa (x + Z.of_nat j)) = Some b).
    { intros j Hj. apply heap_byte; [try unfold AIMG_HI in *; lia|].
      replace (x + Z.of_nat j) with (A + (x - A + Z.of_nat j)) by lia. apply W2. lia. }
    destruct (Z_le_gt_dec (x + (- x) mod 8) (A + n)) as [IN|OUT].
    - destruct (bytes_of_known asegs m (Z.to_nat ((- x) mod 8)) x ltac:(lia) ltac:(lia)
                  (fun j Hj => INB j ltac:(lia))) as (sl & SB & SL).
      exists sl. split; [exact SB|]. split; [lia|].
      eapply rng_sub; [exact RT | lia | lia].
    - assert (EQ : x + (- x) mod 8 = A + n + (- (A + n)) mod 8) by (clear - OUT Hx; Z.div_mod_to_equations; lia).
      destruct (bytes_of_known asegs m (Z.to_nat (A + n - x)) x ltac:(lia) ltac:(lia) INB) as (s1 & SB1 & SL1).
      exists (s1 ++ bt). split.
      + apply bytes_at_app. split; [exact SB1|]. rewrite SL1. replace (x + Z.of_nat (Z.to_nat (A + n - x))) with (A + n)
          by lia. exact BT.
      + rewrite length_app. split; [lia|]. eapply rng_sub; [exact RT | lia | lia].
  Qed.

  Lemma gz_message_slackSAU : forall L RNG st LB m bm g ma b s,
    AHEAP AI L RNG st LB m ->
    (forall p a n, bm b = Some (p,a,n) -> In (HB p a n) LB) ->
    GzStateS.gz_msg g = GzStateS.GzMsg b s -> GzStateAU.msg_okA m bm g ma ->
    exists sl, bytes_at asegs m ma (GzStateP.zbytes s ++ Z_to_bv 8 0 :: sl) /\
      Z.of_nat (length sl) = (- (ma + Z.of_nat (length s) + 1)) mod 8 /\
      rng RNG ma (Z.of_nat (length s) + 1 + Z.of_nat (length sl)) /\
      ShadowA.shz asegs m ma (Z.of_nat (length s) + 1).
  Proof using TAIL8.
    intros L RNG st LB m bm g ma b s HA INC MSG OK. unfold GzStateAU.msg_okA in OK.
    rewrite MSG in OK. destruct OK as (_ & (((p & A) & n) & KEY & BASE & SIZE) & CELLS & SH & _).
    change (A = ma) in BASE. change (Z.of_nat (length s) + 1 <= n) in SIZE. subst A.
    destruct (ablock_upto8 L RNG st LB m p ma n (ma + Z.of_nat (length s) + 1) HA (INC p ma n KEY) ltac:(lia)) as (sl & T & LEN & R).
    exists sl. split.
    - destruct CELLS as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
      unfold GzStateP.zbytes in B |- *. rewrite map_app in B. cbn [map] in B.
      rewrite <- app_assoc in B || idtac.
      change (bytes_at asegs m ma (map (Z_to_bv 8) s ++ [Z_to_bv 8 0])) in B.
      change (bytes_at asegs m ma (map (Z_to_bv 8) s ++ [Z_to_bv 8 0] ++ sl)). rewrite app_assoc.
      apply bytes_at_app; split; [exact B|]. rewrite length_app, length_map. cbn [length].
      replace (ma + Z.of_nat (length s + 1)) with (ma + Z.of_nat (length s) + 1) by lia. exact T.
    - split; [exact LEN|]. split; [|exact SH].
      replace (Z.of_nat (length s) + 1) with (ma + Z.of_nat (length s) + 1 - ma) by lia. exact R.
  Qed.
End GzSite.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
Section GzRepInputs.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.

  #[local] Abbreviation gzrep := (GzStateAU.gzrepA gz_defrep gz_infrep).

  Lemma gzrep_boundsSAU : forall m L p g, gzrep m L p g -> 0 <= p /\ p + 248 <= 2^64 /\ gz_ranges g.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     Hs & Hc & L1 & L2 & L3 & L4 & Hr & _).
    pose proof (rw_cells_bound asegs _ _ _ Hc) as [B0 B1]. cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    split; [lia| split; [lia| exact Hr]].
  Qed.

  Lemma gzrep_gzeof_cellsSAU : forall m L p g, gzrep m L p g -> 0 < p ->
    GzqLeaf.gzeof_cells asegs m p (gz_mode g) (gz_past g).
  Proof.
    intros m L p g HR P0. pose proof (gzrep_boundsSAU m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges in Hr. unfold GzqLeaf.gzeof_cells.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
    split.
    - pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 4 1 Hc) as X. cbn in X. exact X.
    - pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 17 1 Hc) as X. cbn in X. exact X.
  Qed.

  Lemma gzrep_gztell_cellsSAU : forall m L p g, gzrep m L p g -> 0 < p ->
    GzqLeaf.gztell_cells asegs m p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g).
  Proof.
    intros m L p g HR P0. pose proof (gzrep_boundsSAU m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges, gz_s32, gz_s64 in Hr. unfold GzqLeaf.gztell_cells, gz_s32.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [tauto|]. split; [tauto|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 3 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 4 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 17 1 Hc) as X; cbn in X; exact X|].
    pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 22 1 Hc) as X; cbn in X; exact X.
  Qed.

Lemma gzrep_gzerror_cellsSAU : forall m L p g,
  gzrep m L p g -> 0 < p ->
  exists ma, GzStateAU.msg_okA m L g ma
    /\ (0 <= ma < 2 ^ 64 -> GzqLeaf.gzerror_cells asegs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma).
Proof.
  intros m L p g HR P0.
  pose proof (gzrep_boundsSAU m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _ & (Hpb & Hpc & Hsh & Hmsg & _) & _).
  exists ma. split; [exact Hmsg|]. intros MR.
  unfold GzStateS.gz_ranges, GzStateS.gz_s32, GzStateS.gz_s64 in Hr. unfold GzqLeaf.gzerror_cells, GzStateS.gz_s32.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [exact MR|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 25 1 Hc) as X; cbn in X; exact X.
Qed.

End GzRepInputs.
