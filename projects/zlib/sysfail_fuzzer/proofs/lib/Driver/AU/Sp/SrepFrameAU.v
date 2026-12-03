(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU DAUSImg ShadowA ZRepA GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
 
 

Lemma wa_bvSF : forall x : word, Mem.wa (bv_unsigned x) = x.
Proof.
  intros x. unfold Mem.wa. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma wr_at_agreeSF : forall segs (m m' : mem) A n, Mem.wr_at segs m A n ->
  (forall x, A <= x < A + n -> m' (Mem.wa x) = m (Mem.wa x)) -> Mem.wr_at segs m' A n.
Proof.
  intros segs m m' A n (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (A + i)) by lia. exact W.
Qed.

Lemma bytes_at_agreeSF : forall segs (m m' : mem) A bs, Mem.bytes_at segs m A bs ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> m' (Mem.wa x) = m (Mem.wa x)) -> Mem.bytes_at segs m' A bs.
Proof.
  intros segs m m' A bs (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  rewrite <- (H i Hi). unfold Mem.mrd. rewrite (AG (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma rw_cells_agreeSF : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (Mem.wa x) = m (Mem.wa x)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - apply (bytes_at_agreeSF segs m m' A _ Hb). intros x Hx. apply AG.
    rewrite cells_bytes_length in Hx by exact Hwf. exact Hx.
  - exact (wr_at_agreeSF segs m m' A _ Hw AG).
Qed.

 
Definition cplSF (S n : Z) : MemRel.franges := [(0, S); (S + n, 2^64 - (S + n))].

Lemma cpl_agreeSF : forall (m m' : mem) S n, 0 <= S -> S + n <= 2^64 ->
  (forall x, S <= x < S + n -> m' (Mem.wa x) = m (Mem.wa x)) ->
  MemRel.agree_out (cplSF S n) m m' /\ MemRel.disj_franges (cplSF S n) S n.
Proof.
  intros m m' S n H0 H1 AG. split.
  - intros x NI. unfold cplSF in NI. cbn [MemRel.in_franges] in NI.
    assert (R : 0 <= bv_unsigned x < 2^64) by exact (bv_unsigned_in_range 64 x).
    assert (Hx : S <= bv_unsigned x < S + n) by (clear - NI R H0 H1; lia).
    rewrite <- (wa_bvSF x). exact (AG _ Hx).
  - intros x Hx NI. unfold cplSF in NI. cbn [MemRel.in_franges] in NI. clear - Hx NI H0 H1. lia.
Qed.

Section Cells.
  Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

  Lemma cells_agreeSF : forall segs (m m' : mem) P st w n f, MemRel.cells segs m P st w n f ->
    Z.of_nat w <= st -> 0 <= P -> P + st * n <= 2^64 ->
    (forall x, P <= x < P + st * n -> m' (Mem.wa x) = m (Mem.wa x)) -> MemRel.cells segs m' P st w n f.
  Proof.
    intros segs m m' P st w n f C W P0 P1 AG.
    destruct (cpl_agreeSF m m' P (st * n) P0 P1 AG) as [AO DJ].
    exact (MemRel.cells_agree_out segs _ m m' P st w n f AO DJ W P0 P1 C).
  Qed.
End Cells.

 
Lemma shadow_rangeSF : forall x, 0 <= x < 2^64 -> 0 <= ShadowA.shadow_of x < 2^64.
Proof.
  intros x Hx. unfold ShadowA.shadow_of, ShadowA.SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

 
 
 

Lemma keepsA_agreeSF : forall (m m' : mem) (Pr : Z -> Prop), LibRepA.keepsA m m' (LibRepA.with_shadowA Pr) ->
  forall x, 0 <= x < 2^64 -> Pr x -> m' (Mem.wa x) = m (Mem.wa x).
Proof. intros m m' Pr K x Hx Px. exact (proj1 (K x Hx (or_introl Px))). Qed.

Lemma keepsA_shadowSF : forall (m m' : mem) (Pr : Z -> Prop), LibRepA.keepsA m m' (LibRepA.with_shadowA Pr) ->
  forall x, 0 <= x < 2^64 -> Pr x -> m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x)).
Proof.
  intros m m' Pr K x Hx Px. apply (proj1 (K (ShadowA.shadow_of x) (shadow_rangeSF x Hx) (or_intror (ex_intro _ x (conj Px eq_refl))))).
Qed.

 
 
 

Lemma grant_fpSF : forall hdr L b ptr n ids x, 0 <= hdr -> ZRepA.grant_atA hdr L b ptr n -> In b ids ->
  ptr <= x < ptr + n -> LibRepA.fp_blksA L ids x.
Proof.
  intros hdr L b ptr n ids x H0 (blk & LB & E & R) Hin Hx. exists b, blk. split; [exact Hin|]. split; [exact LB|].
  unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size. lia.
Qed.

 
Lemma zsrep_pvSF : forall mok za zf (m : mem) pv S z, ZRepA.zsrepA mok za zf m pv S z -> 0 < pv /\ pv + 2^8 <= 2^64.
Proof.
  intros mok za zf m pv S z ZS. unfold ZRepA.zsrepA in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & _ & P1). exact (conj P0 P1).
Qed.

Lemma zsrep_agreeSF : forall mok za zf (m m' : mem) pv S z, ZRepA.zsrepA mok za zf m pv S z ->
  (forall x, pv <= x < pv + 112 -> m' (Mem.wa x) = m (Mem.wa x)) -> ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ZS AG. unfold ZRepA.zsrepA in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9)
                  & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells DAUSImg.psegsAUS m (pv + off) cs -> 0 <= off /\ off + Z.of_nat (cells_size cs) <= 112 ->
                rw_cells DAUSImg.psegsAUS m' (pv + off) cs).
  { intros off cs H O. apply (rw_cells_agreeSF DAUSImg.psegsAUS m m' _ cs H). intros x Hx. apply AG. clear - O Hx. lia. }
  split; [apply T; [exact C1| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C2| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C3| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C4| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C5| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C6| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C7| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C8| cbn [cells_size csize]; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| cbn [cells_size csize]; lia]]|].
  split; [|exact R].
  exists ni, ai, no, ao, rs.
  split; [apply T; [exact D1| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D2| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D3| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D4| cbn [cells_size csize]; lia]|].
  apply T; [exact D5| cbn [cells_size csize]; lia].
Qed.

 
 
 

Lemma in_def_selfSF : forall ds, In (ds_self_blk ds) (LibRepA.def_blksA ds).
Proof. intros ds. left. reflexivity. Qed.

Lemma in_def_optSF : forall ds b, (ds_window_blk ds = Some b \/ ds_prev_blk ds = Some b \/ ds_head_blk ds = Some b
                                    \/ ds_pending_buf_blk ds = Some b) -> In b (LibRepA.def_blksA ds).
Proof.
  intros ds b H. unfold LibRepA.def_blksA. right. rewrite !in_app_iff.
  destruct H as [E|[E|[E|E]]]; rewrite E; cbn [LibRepA.oblkA In].
  - left. left. reflexivity.
  - right. left. left. reflexivity.
  - right. right. left. left. reflexivity.
  - right. right. right. left. reflexivity.
Qed.

 
Lemma deq_def_blksSF : forall ds ds', ZdDeqU.DEQs ds ds' -> LibRepA.def_blksA ds' = LibRepA.def_blksA ds.
Proof. intros ds ds' DQ. exact (ZdTwinU.DEQs_def_blks ds ds' DQ). Qed.

Lemma sgrant_agreeSF : forall (m m' : mem) L ids hdr ob ptr n,
  (forall x, 0 <= x < 2^64 -> LibRepA.fp_blksA L ids x -> m' (Mem.wa x) = m (Mem.wa x)) ->
  0 <= hdr -> ZdRepA.sgrant_atA hdr L ob ptr n -> (forall b, ob = Some b -> In b ids) -> 0 <= ptr -> ptr + n <= 2^64 ->
  forall x, ptr <= x < ptr + n -> m' (Mem.wa x) = m (Mem.wa x).
Proof.
  intros m m' L ids hdr ob ptr n AG H0 (b & Eb & G) IN P0 P1 x Hx. apply AG; [lia|].
  exact (grant_fpSF hdr L b ptr n ids x H0 G (IN b Eb) Hx).
Qed.

Lemma sgrant_shadowSF : forall (m m' : mem) L ids hdr ob ptr n,
  (forall x, 0 <= x < 2^64 -> LibRepA.fp_blksA L ids x -> m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x))) ->
  0 <= hdr -> ZdRepA.sgrant_atA hdr L ob ptr n -> (forall b, ob = Some b -> In b ids) -> 0 <= ptr -> ptr + n <= 2^64 ->
  forall x, ptr <= x < ptr + n -> m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x)).
Proof.
  intros m m' L ids hdr ob ptr n AG H0 (b & Eb & G) IN P0 P1 x Hx. apply AG; [lia|].
  exact (grant_fpSF hdr L b ptr n ids x H0 G (IN b Eb) Hx).
Qed.



Lemma dsl_arrays_agree6a : forall F (m m' : word -> option byte) S ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_arrays OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m S ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges F S 5968 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_arrays OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' S ds.
Proof.
  intros F m m' S ds (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9) Hag Hd H0 H1.
  repeat split; (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells_agree_out; [exact Hag | | | | | eassumption];
                 [intros x Hx; apply Hd; lia | lia | lia | lia]).
Qed.

 
Lemma def_at_frameSF : forall za zf hdr (m m' : mem) L HA pv z ds S p gh, 0 <= hdr ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh ->
  (forall x, 0 <= x < 2^64 -> LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA L (LibRepA.def_blksA ds) x ->
             m' (Mem.wa x) = m (Mem.wa x)) ->
  (forall x, 0 <= x < 2^64 -> LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA L (LibRepA.def_blksA ds) x ->
             m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x))) ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh H0 SAt AG AGS.
  unfold ZdRepA.srep_defA_at_hz in *.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV & SHD).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WLO & WHI & _ & _ & PLO & PHI & _ & _ & HLO & HHI
                    & _ & _ & BLO & BHI & _).
  pose proof DZ as (WBt & HBt & WSz & _ & HSz & _ & _ & LBz & _ & LW & LP & LH & LPB & _).
  assert (BS : 0 <= S /\ S + DS6a.ds6a_SIZE <= 2^64) by (clear - S0 SH; unfold DS6a.ds6a_SIZE; lia).
  assert (BW : 0 <= DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^64) by (clear - WLO WHI; lia).
  assert (BP : 0 <= DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^64) by (clear - PLO PHI; lia).
  assert (BH : 0 <= DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^64) by (clear - HLO HHI; lia).
  assert (BB : 0 <= DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^64)
    by (clear - BLO BHI; lia).
  assert (PW : 0 < 2 ^ ds_w_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (PH : 0 < 2 ^ ds_hash_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (PL : 0 < 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (zsrep_pvSF _ _ _ _ _ _ _ ZS) as BV.
  assert (AGZ : forall x, pv <= x < pv + 112 -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; lia| left; unfold LibRepA.fp_strmA; exact Hx]. }
  assert (AGZS : forall x, pv <= x < pv + 112 -> m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x))).
  { intros x Hx. apply AGS; [clear - BV Hx; lia| left; unfold LibRepA.fp_strmA; exact Hx]. }
  assert (AGB : forall x, 0 <= x < 2^64 -> LibRepA.fp_blksA L (LibRepA.def_blksA ds) x -> m' (Mem.wa x) = m (Mem.wa x))
    by (intros x Hx Hk; apply AG; [exact Hx| right; exact Hk]).
  assert (AGBS : forall x, 0 <= x < 2^64 -> LibRepA.fp_blksA L (LibRepA.def_blksA ds) x ->
                   m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x)))
    by (intros x Hx Hk; apply AGS; [exact Hx| right; exact Hk]).
  assert (AGT : forall x, S <= x < S + DS6a.ds6a_SIZE -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx. apply AGB; [clear - BS Hx; lia|].
    exact (grant_fpSF hdr L _ S _ _ x H0 GS (in_def_selfSF ds) Hx). }
  assert (AGTS : forall x, S <= x < S + DS6a.ds6a_SIZE -> m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x))).
  { intros x Hx. apply AGBS; [clear - BS Hx; lia|].
    exact (grant_fpSF hdr L _ S _ _ x H0 GS (in_def_selfSF ds) Hx). }
  pose proof (sgrant_agreeSF m m' L _ hdr _ _ _ AGB H0 GW (fun b E => in_def_optSF ds b (or_introl E)) (proj1 BW) (proj2 BW))
    as AGW.
  pose proof (sgrant_agreeSF m m' L _ hdr _ _ _ AGB H0 GP (fun b E => in_def_optSF ds b (or_intror (or_introl E)))
                (proj1 BP) (proj2 BP)) as AGP.
  pose proof (sgrant_agreeSF m m' L _ hdr _ _ _ AGB H0 GH (fun b E => in_def_optSF ds b (or_intror (or_intror (or_introl E))))
                (proj1 BH) (proj2 BH)) as AGH.
  pose proof (sgrant_agreeSF m m' L _ hdr _ _ _ AGB H0 GB (fun b E => in_def_optSF ds b (or_intror (or_intror (or_intror E))))
                (proj1 BB) (proj2 BB)) as AGBB.
  pose proof (sgrant_shadowSF m m' L _ hdr _ _ _ AGBS H0 GW (fun b E => in_def_optSF ds b (or_introl E)) (proj1 BW) (proj2 BW))
    as AGWS.
  pose proof (sgrant_shadowSF m m' L _ hdr _ _ _ AGBS H0 GP (fun b E => in_def_optSF ds b (or_intror (or_introl E)))
                (proj1 BP) (proj2 BP)) as AGPS.
  pose proof (sgrant_shadowSF m m' L _ hdr _ _ _ AGBS H0 GH (fun b E => in_def_optSF ds b (or_intror (or_intror (or_introl E))))
                (proj1 BH) (proj2 BH)) as AGHS.
  pose proof (sgrant_shadowSF m m' L _ hdr _ _ _ AGBS H0 GB (fun b E => in_def_optSF ds b (or_intror (or_intror (or_intror E))))
                (proj1 BB) (proj2 BB)) as AGBBS.
  destruct (cpl_agreeSF m m' S DS6a.ds6a_SIZE (proj1 BS) (proj2 BS) AGT) as [AOT DJT].
  unfold DS6a.ds6a_windowA, DS6a.ds6a_prevA, DS6a.ds6a_headA, DS6a.ds6a_pendA in WA, PA, HD, PB.
  unfold DS6a.ds6a_windowA, DS6a.ds6a_prevA, DS6a.ds6a_headA, DS6a.ds6a_pendA.
  split; [exact (zsrep_agreeSF _ za zf m m' pv S z ZS AGZ)|].
  split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [exact (DS6a.ds6a_scalars_agree _ m m' S p _ SC AOT DJT (proj1 BS) (proj2 BS))|].
  split; [unfold DS6a.ds6a_arrays in *; exact (dsl_arrays_agree6a _ m m' S ds AR AOT DJT (proj1 BS) (proj2 BS))|].
  split; [exact TL|]. split; [exact DR|]. split; [exact DZ|]. split; [exact DB|].
  split; [apply (cells_agreeSF _ m m' _ _ _ _ _ WA); [cbn; lia| lia| lia| intros x Hx; apply AGW; lia]|].
  split; [apply (cells_agreeSF _ m m' _ _ _ _ _ PA); [cbn; lia| lia| lia| intros x Hx; apply AGP; lia]|].
  split; [apply (cells_agreeSF _ m m' _ _ _ _ _ HD); [cbn; lia| lia| lia| intros x Hx; apply AGH; lia]|].
  split; [apply (cells_agreeSF _ m m' _ _ _ _ _ PB); [cbn; lia| lia| lia| intros x Hx; apply AGBB; lia]|].
  split; [exact BLK|].
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [apply (wr_at_agreeSF _ m m' S _ W1); intros x Hx; apply AGT; unfold ZdRepA.DS_SIZE_A in Hx; exact Hx|].
    split; [exact (wr_at_agreeSF _ m m' _ _ W2 AGW)|].
    split; [exact (wr_at_agreeSF _ m m' _ _ W3 AGP)|].
    split; [exact (wr_at_agreeSF _ m m' _ _ W4 AGH)|].
    split; [exact (wr_at_agreeSF _ m m' _ _ W5 AGBB)|].
    rewrite PS in W6 |- *. exact (wr_at_agreeSF _ m m' pv 112 W6 AGZ). }
  split; [exact AP|]. split; [exact IV|].
  destruct SHD as (H1 & H2 & H3 & H4 & H5 & H6).
  split; [rewrite PS in H1 |- *; exact (GzStateAU.shz0_agreeA _ m m' pv 112 ltac:(lia) ltac:(lia) H1 AGZS)|].
  split; [apply (GzStateAU.shz0_agreeA _ m m' S ZdRepA.DS_SIZE_A (proj1 BS));
          [unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE; lia| exact H2|
           intros x Hx; apply AGTS; unfold ZdRepA.DS_SIZE_A in Hx; exact Hx]|].
  split; [apply (GzStateAU.shz0_agreeA _ m m' _ (arr_len (ds_window ds)) (proj1 BW)); [lia| exact H3| exact AGWS]|].
  split; [apply (GzStateAU.shz0_agreeA _ m m' _ (2 * arr_len (ds_prev ds)) (proj1 BP)); [lia| exact H4| exact AGPS]|].
  split; [apply (GzStateAU.shz0_agreeA _ m m' _ (2 * arr_len (ds_head ds)) (proj1 BH)); [lia| exact H5| exact AGHS]|].
  apply (GzStateAU.shz0_agreeA _ m m' _ (arr_len (ds_pending_buf ds)) (proj1 BB)); [lia| exact H6| exact AGBBS].
Qed.

 
Lemma def_at_mapSF : forall za zf hdr (m : mem) L L' HA pv z ds S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> (forall b, In b (LibRepA.def_blksA ds) -> L' b = L b) ->
  ZdRepA.srep_defA_at_hz za zf hdr m L' HA pv z ds S p gh.
Proof.
  intros za zf hdr m L L' HA pv z ds S p gh SAt EQ.
  unfold ZdRepA.srep_defA_at_hz in *.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV & SHD).
  assert (MV : forall b ptr n, In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA hdr L b ptr n -> ZRepA.grant_atA hdr L' b ptr n).
  { intros b ptr n Hin (blk & LB & E & R). exists blk. rewrite (EQ b Hin). exact (conj LB (conj E R)). }
  assert (MS : forall ob ptr n, (forall b, ob = Some b -> In b (LibRepA.def_blksA ds)) ->
                 ZdRepA.sgrant_atA hdr L ob ptr n -> ZdRepA.sgrant_atA hdr L' ob ptr n).
  { intros ob ptr n IN (b & Eb & G). exists b. exact (conj Eb (MV b ptr n (IN b Eb) G)). }
  destruct BLK as (GS & GW & GP & GH & GB & BO).
  do 16 (split; [assumption|]).
  split; [|exact (conj WR (conj AP (conj IV SHD)))].
  unfold ZdRepA.dsk_blocksA.
  split; [exact (MV _ _ _ (in_def_selfSF ds) GS)|].
  split; [exact (MS _ _ _ (fun b E => in_def_optSF ds b (or_introl E)) GW)|].
  split; [exact (MS _ _ _ (fun b E => in_def_optSF ds b (or_intror (or_introl E))) GP)|].
  split; [exact (MS _ _ _ (fun b E => in_def_optSF ds b (or_intror (or_intror (or_introl E)))) GH)|].
  split; [exact (MS _ _ _ (fun b E => in_def_optSF ds b (or_intror (or_intror (or_intror E)))) GB)|].
  unfold ZdRepA.dsk_boutA in *. intros b blk Hin Hb. apply (BO b blk Hin). rewrite <- (EQ b Hin). exact Hb.
Qed.

 
Lemma srep_defA_hz_frameA : forall za zf hdr, 0 <= hdr ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_DEF_FRAME_A
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz za zf hdr).
Proof.
  intros za zf hdr H0. unfold LibRepA.SREP_DEF_FRAME_A.
  intros m m' L HA pv z ds H K.
  unfold ZdRepA.srep_defA_hz, ZdRepA.srep_defA0_hz in *.
  destruct H as (ds' & DQ & (S & p & gh & SAt) & RST).
  exists ds'. split; [exact DQ|]. split; [|exact RST]. exists S, p, gh.
  pose proof (deq_def_blksSF ds ds' DQ) as IB.
  apply (def_at_frameSF za zf hdr m m' L HA pv z ds' S p gh H0 SAt).
  - intros x Hx Hk. apply (keepsA_agreeSF m m' _ K x Hx). cbv beta. rewrite <- IB. exact Hk.
  - intros x Hx Hk. apply (keepsA_shadowSF m m' _ K x Hx). cbv beta. rewrite <- IB. exact Hk.
Qed.

Lemma srep_defA_hz_mapA : forall za zf hdr,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_DEF_MAP_A
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz za zf hdr).
Proof.
  intros za zf hdr. unfold LibRepA.SREP_DEF_MAP_A.
  intros m L L' HA pv z ds H EQ.
  unfold ZdRepA.srep_defA_hz, ZdRepA.srep_defA0_hz in *.
  destruct H as (ds' & DQ & (S & p & gh & SAt) & RST).
  exists ds'. split; [exact DQ|]. split; [|exact RST]. exists S, p, gh.
  pose proof (deq_def_blksSF ds ds' DQ) as IB.
  apply (def_at_mapSF za zf hdr m L L' HA pv z ds' S p gh SAt). rewrite IB. exact EQ.
Qed.

 
 
 

Lemma in_inf_selfSF : forall s, In (is_self_blk s) (LibRepA.inf_blksA s).
Proof. intros s. left. reflexivity. Qed.

Lemma in_inf_winSF : forall s b, is_window_blk s = Some b -> In b (LibRepA.inf_blksA s).
Proof. intros s b E. unfold LibRepA.inf_blksA. rewrite E. right. left. reflexivity. Qed.

 
Lemma seq_inf_blksSF : forall s s', ZiSeqR.SEQr s s' -> LibRepA.inf_blksA s' = LibRepA.inf_blksA s.
Proof.
  intros s s' ((E & _) & _). unfold InflateIeq.icoreq in E. injection E. intros.
  unfold LibRepA.inf_blksA. congruence.
Qed.

Lemma inf_at_frameSF : forall za zf hdr (m m' : mem) L HA pv z s S W h, 0 <= hdr ->
  ZiRepA.srep_infA_at_hz za zf hdr m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA L (LibRepA.inf_blksA s) x ->
             m' (Mem.wa x) = m (Mem.wa x)) ->
  (forall x, 0 <= x < 2^64 -> LibRepA.fp_strmA pv x \/ LibRepA.fp_blksA L (LibRepA.inf_blksA s) x ->
             m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x))) ->
  ZiRepA.srep_infA_at_hz za zf hdr m' L HA pv z s S W h.
Proof.
  intros za zf hdr m m' L HA pv z s S W h H0 SAt AG AGS.
  unfold ZiRepA.srep_infA_at_hz in *.
  destruct SAt as (ZS & GZ & SC & LN & WK & CD & WN & RG & BLK & WRb & APt & IV & SHD).
  pose proof BLK as (GS & GW).
  pose proof IV as (_ & SLO & SHI & _ & _ & _ & _ & WP & _).
  assert (BS : 0 <= S /\ S + ISLayout.isl_SIZE <= 2^64)
    by (clear - SLO SHI; unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in *; lia).
  pose proof (zsrep_pvSF _ _ _ _ _ _ _ ZS) as BV.
  assert (AGZ : forall x, pv <= x < pv + 112 -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx. apply AG; [clear - BV Hx; lia| left; unfold LibRepA.fp_strmA; exact Hx]. }
  assert (AGZS : forall x, pv <= x < pv + 112 -> m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x))).
  { intros x Hx. apply AGS; [clear - BV Hx; lia| left; unfold LibRepA.fp_strmA; exact Hx]. }
  assert (AGT : forall x, S <= x < S + ISLayout.isl_SIZE -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx. apply AG; [clear - BS Hx; lia| right].
    exact (grant_fpSF hdr L _ S _ _ x H0 GS (in_inf_selfSF s) Hx). }
  assert (AGTS : forall x, S <= x < S + ISLayout.isl_SIZE -> m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x))).
  { intros x Hx. apply AGS; [clear - BS Hx; lia| right].
    exact (grant_fpSF hdr L _ S _ _ x H0 GS (in_inf_selfSF s) Hx). }
  assert (AGW : W <> 0 -> 0 < arr_len (is_window s) /\ 0 <= W /\ W + arr_len (is_window s) <= 2^64 /\
                  (forall x, W <= x < W + arr_len (is_window s) -> m' (Mem.wa x) = m (Mem.wa x)) /\
                  (forall x, W <= x < W + arr_len (is_window s) ->
                     m' (Mem.wa (ShadowA.shadow_of x)) = m (Mem.wa (ShadowA.shadow_of x)))).
  { intros WNZ. destruct (WP WNZ) as (WB & WL & _ & WLO & WHI & _).
    assert (PWS : 0 < 2 ^ is_wbits s) by (apply Z.pow_pos_nonneg; lia).
    assert (BW : 0 <= W /\ W + arr_len (is_window s) <= 2^64) by (clear - WLO WHI; lia).
    unfold ZRepA.ogrant_atA in GW. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ GW)].
    split; [lia|]. split; [exact (proj1 BW)|]. split; [exact (proj2 BW)|]. split.
    - intros x Hx. apply AG; [clear - BW Hx; lia| right].
      exact (grant_fpSF hdr L b W _ _ x H0 GW (in_inf_winSF s b EB) Hx).
    - intros x Hx. apply AGS; [clear - BW Hx; lia| right].
      exact (grant_fpSF hdr L b W _ _ x H0 GW (in_inf_winSF s b EB) Hx). }
  destruct (cpl_agreeSF m m' S ISLayout.isl_SIZE (proj1 BS) (proj2 BS) AGT) as [AOT DJT].
  split; [exact (zsrep_agreeSF _ za zf m m' pv S z ZS AGZ)|].
  split; [exact GZ|].
  split; [eapply ISLayout.isl_scalars_agree; [exact SC| exact AOT| exact DJT| exact (proj1 BS)| exact (proj2 BS)]|].
  split; [apply (cells_agreeSF _ m m' _ _ _ _ _ LN); [cbn; lia| lia| clear - BS; unfold ISLayout.isl_SIZE in BS; lia|
          intros x Hx; apply AGT; unfold ISLayout.isl_SIZE; lia]|].
  split; [apply (cells_agreeSF _ m m' _ _ _ _ _ WK); [cbn; lia| lia| clear - BS; unfold ISLayout.isl_SIZE in BS; lia|
          intros x Hx; apply AGT; unfold ISLayout.isl_SIZE; lia]|].
  split; [apply (cells_agreeSF _ m m' _ _ _ _ _ CD); [cbn; lia| lia| clear - BS; unfold ISLayout.isl_SIZE in BS; lia|
          intros x Hx; apply AGT; unfold ISLayout.isl_SIZE; lia]|].
  split.
  { intros WNZ. destruct (AGW WNZ) as (WPos & W0 & W1 & AGW' & _).
    apply (cells_agreeSF _ m m' _ _ _ _ _ (WN WNZ)); [cbn; lia| exact W0| lia| intros x Hx; apply AGW'; lia]. }
  split; [exact RG|]. split; [exact BLK|].
  split.
  { destruct WRb as (WS & WW & WZ). split.
    - apply (wr_at_agreeSF _ m m' S _ WS). intros x Hx. apply AGT. unfold ZiRepA.IS_SIZE_A in Hx. exact Hx.
    - split.
      + intros WNZ. destruct (AGW WNZ) as (_ & _ & _ & AGW' & _). exact (wr_at_agreeSF _ m m' W _ (WW WNZ) AGW').
      + exact (wr_at_agreeSF _ m m' pv 112 WZ AGZ). }
  split; [exact APt|]. split; [exact IV|].
  destruct SHD as (H1 & H2 & H3).
  split; [exact (GzStateAU.shz0_agreeA _ m m' pv 112 ltac:(lia) ltac:(lia) H1 AGZS)|].
  split; [apply (GzStateAU.shz0_agreeA _ m m' S ZiRepA.IS_SIZE_A (proj1 BS));
          [unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE; lia| exact H2|
           intros x Hx; apply AGTS; unfold ZiRepA.IS_SIZE_A in Hx; exact Hx]|].
  intros WNZ. destruct (AGW WNZ) as (WPos & W0 & _ & _ & AGWS').
  apply (GzStateAU.shz_agreeA _ m m' W _ W0 (H3 WNZ)); [apply AGWS'; lia| exact AGWS'].
Qed.

Lemma inf_at_mapSF : forall za zf hdr (m : mem) L L' HA pv z s S W h,
  ZiRepA.srep_infA_at_hz za zf hdr m L HA pv z s S W h -> (forall b, In b (LibRepA.inf_blksA s) -> L' b = L b) ->
  ZiRepA.srep_infA_at_hz za zf hdr m L' HA pv z s S W h.
Proof.
  intros za zf hdr m L L' HA pv z s S W h SAt EQ.
  unfold ZiRepA.srep_infA_at_hz in *.
  destruct SAt as (ZS & GZ & SC & LN & WK & CD & WN & RG & BLK & WRb & APt & IV & SHD).
  assert (MV : forall b ptr n, In b (LibRepA.inf_blksA s) -> ZRepA.grant_atA hdr L b ptr n -> ZRepA.grant_atA hdr L' b ptr n).
  { intros b ptr n Hin (blk & LB & E & R). exists blk. rewrite (EQ b Hin). exact (conj LB (conj E R)). }
  destruct BLK as (GS & GW).
  refine (conj ZS (conj GZ (conj SC (conj LN (conj WK (conj CD (conj WN (conj RG (conj _ (conj WRb (conj APt (conj IV SHD)))))))))))).
  unfold ZiRepA.isk_blocksA. split; [exact (MV _ _ _ (in_inf_selfSF s) GS)|].
  unfold ZRepA.ogrant_atA in *. destruct (is_window_blk s) as [b|] eqn:EB.
  - exact (MV _ _ _ (in_inf_winSF s b EB) GW).
  - exact GW.
Qed.

 
Lemma srep_infA_hz_frameA : forall za zf hdr, 0 <= hdr ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_INF_FRAME_A
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_hz za zf hdr).
Proof.
  intros za zf hdr H0. unfold LibRepA.SREP_INF_FRAME_A.
  intros m m' L HA pv z st H K.
  unfold ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz in *.
  destruct H as (s' & SQ & S & W & h & SAt).
  exists s'. split; [exact SQ|]. exists S, W, h.
  pose proof (seq_inf_blksSF st s' SQ) as IB.
  apply (inf_at_frameSF za zf hdr m m' L HA pv z s' S W h H0 SAt).
  - intros x Hx Hk. apply (keepsA_agreeSF m m' _ K x Hx). cbv beta. rewrite <- IB. exact Hk.
  - intros x Hx Hk. apply (keepsA_shadowSF m m' _ K x Hx). cbv beta. rewrite <- IB. exact Hk.
Qed.

Lemma srep_infA_hz_mapA : forall za zf hdr,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_INF_MAP_A
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_hz za zf hdr).
Proof.
  intros za zf hdr. unfold LibRepA.SREP_INF_MAP_A.
  intros m L L' HA pv z st H EQ.
  unfold ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz in *.
  destruct H as (s' & SQ & S & W & h & SAt).
  exists s'. split; [exact SQ|]. exists S, W, h.
  pose proof (seq_inf_blksSF st s' SQ) as IB.
  apply (inf_at_mapSF za zf hdr m L L' HA pv z s' S W h SAt). rewrite IB. exact EQ.
Qed.

 
 
 

Lemma hka_fa_hdr_nonnegSF : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA.
Proof. unfold ZRepA.HKA_FA. cbn [ZRepA.hka_hdr]. unfold A_hookStmt.HOOK_HDR_A. lia. Qed.

Lemma srep_defA_frameA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_DEF_FRAME_A
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA.
Proof. exact (srep_defA_hz_frameA _ _ _ hka_fa_hdr_nonnegSF). Qed.

Lemma srep_infA_frameA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_INF_FRAME_A
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA.
Proof. exact (srep_infA_hz_frameA _ _ _ hka_fa_hdr_nonnegSF). Qed.

Lemma srep_defA_mapA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_DEF_MAP_A
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA.
Proof. exact (srep_defA_hz_mapA _ _ _). Qed.

Lemma srep_infA_mapA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_INF_MAP_A
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA.
Proof. exact (srep_infA_hz_mapA _ _ _). Qed.
