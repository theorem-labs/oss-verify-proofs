(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatSim S8.StoreOk S8.AsanAcct S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import As0Tables.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.ArtMem S9.EbtPoison S8.ArtRuns S8.ArtRunsMem S9.EbtCls S9.EbtFp S8.ArtBridge S9.EbtSecAllocPost S9.EbtSecRSpec S9.EbtAllocate3L S9.EbtMallocTop3L S9.EbrInv S9.EbtInvMallocPure S9.EbtInvMallocFp S9.EbrInvMalloc S9.EbrInvMallocL S9.EbtLift S9.EbtWrapPure S9.EbrWrapKit S9.EbrWrapMallocX.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLiaT. Local Ltac lia := L5FastLiaT.plia1.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Notation "'U' r" := (bv_unsigned r) (at level 10, r at level 9).

Lemma art_gr_grant : forall MAPS0 RESV0 rn log (Mx : word -> option byte) msz r,
  art_run_ok rn -> art_kn_ok MAPS0 RESV0 rn -> 73728 <= msz ->
  art_GR (KN0 MAPS0 RESV0) (rn_HI rn) log Mx msz r ->
  art_sec_grant3 (rn_HI rn) (rn_t rn) (rn_ctx rn) (rn_parr rn) (rn_spb rn) (rn_l2 rn) (rn_blk rn) msz r
  /\ (forall p, In p (art_live log) -> apart r msz (fst p) (snd p))
  /\ apart r msz (ar_fs (rn_ar rn)) FS_BYTES /\ apart r msz (rn_dtls rn) 4096 /\ apart r msz (rn_kbase rn) 0x2000011000.
Proof.
  intros MAPS0 RESV0 rn log Mx msz r ROK KN Hmsz (R1 & R2 & R3 & R4 & R5 & GK & GL).
  assert (OBJ : forall o, In o (art_objs rn) -> apart r msz (fst o) (snd o)).
  { intros o Ho. destruct (KN o Ho) as (qq & Hq & Q1 & Q2). destruct (GK qq Hq) as [Z|Z]; unfold apart; lia. }
  pose proof (OBJ _ (or_introl eq_refl)) as At. pose proof (OBJ _ (or_intror (or_introl eq_refl))) as Ac.
  pose proof (OBJ _ (or_intror (or_intror (or_introl eq_refl)))) as Ak.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Ap.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as Al.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))) as Ab.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))) as Af.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))))) as Ai1.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))))) as Ai2.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))))))) as Ai3.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))))))) as Ai4.
  pose proof (OBJ _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))))))))) as Ad.
  cbn [fst snd] in At, Ac, Ak, Ap, Al, Ab, Af, Ai1, Ai2, Ai3, Ai4, Ad.
  rok_open ROK. geo_open GEO.
  assert (Hri : 0x69c000 <= r) by (clear - Ai1 Ai2 Ai3 Ai4 R2 Hmsz; unfold apart in *; lia).
  split; [|split; [|split; [exact Af|split; [exact Ad|exact Ak]]]].
  - split; [|split; [|split; [exact Al|exact Ab]]].
    + unfold art_sec_grant. split; [exact R1|]. split; [exact R2|]. split; [exact Hri|]. split; [exact R3|].
      split; [clear - R5; unfold appmem, EbtPoison.SB, EbtPoison.kHighMemBeg, SHLO, SHHI in *; lia|]. split; [exact At|]. split; [exact Ac|exact Ap].
    + clear - Ak Kspb Kend Kal. unfold apart in *. lia.
  - intros p Hp. destruct (GL p Hp) as [Z|Z]; unfold apart; lia.
Qed.

Section Credit.
Variable FSG : Type.

#[using="Type"] Lemma art_cost_sec_events : forall msz r parr nch cm, 0 <= msz -> 0 <= art_cost_sum (art_sec_events msz r parr nch cm) <= msz + msz / 8 + 8192 + 131072.
Proof.
  intros msz r parr nch cm Hm. assert (0 <= msz / 8) by (apply Z.div_pos; lia).
  unfold art_sec_events, art_cost_sum. destruct cm; cbn [fold_right art_cost]; lia.
Qed.

End Credit.

Section Lazy.
Variable FSG : Type.

#[using="Type"] Lemma art_wmlx_lazy : forall rn (G : art_gs FSG) A lazy A' lazy' msz r u n (kb : nat),
  art_lazy_ok FSG rn G A lazy -> incl A A' ->
  (forall x : word, mkH lazy' A' x = true -> mkH lazy A x = true) ->
  (forall wd, In wd A' -> In wd A \/ wd = (art_shlo r, art_shhi r msz)) ->
  0x7fff7000 <= art_shlo r -> art_shhi r msz <= 0x10007fff8000 ->
  (forall x : word, page_in_ranges (page_base x) lazy' = true -> page_in_ranges (page_base x) lazy = true) ->
  (forall x : word, rn_parr rn <= U x < rn_parr rn + 131072 -> mkH lazy' A' x = false) ->
  art_lazy_ok FSG rn (art_gs_malloc_sec G (rn_parr rn) msz r u n kb) A' lazy'.
Proof.
  intros rn G A lazy A' lazy' msz r u n kb (L1 & L2 & L3 & L4) INC B2 B4 Wlo Whi B5 VIS.
  split; [|split; [|split]].
  - intros x Hlz. destruct (page_allowedb A' (page_base x)) eqn:EA.
    + unfold page_allowedb in EA. apply existsb_exists in EA. destruct EA as (iv & Hin & Hiv). apply andb_prop in Hiv as [I1 I2].
      apply Z.leb_le in I1. apply Z.leb_le in I2. unfold page_size in I2. pose proof (art_page_base_bounds x) as PB.
      destruct (B4 iv Hin) as [Hold|Enew].
      * destruct (L2 iv Hold) as [Z|[Z|NL]]; [left; lia|right; left; lia|]. exfalso. pose proof (B5 x Hlz) as E0. rewrite (NL x ltac:(lia)) in E0. discriminate E0.
      * subst iv. cbn [fst snd] in I1, I2. left. lia.
    + assert (Hh : mkH lazy' A' x = true) by (unfold mkH; rewrite Hlz, EA; reflexivity).
      pose proof (B2 x Hh) as Hh0. unfold mkH in Hh0. apply andb_prop in Hh0 as [Hl0 _].
      destruct (L1 x Hl0) as [Z|[Z|[Z NC]]]; [left; exact Z|right; left; exact Z|]. right; right. split; [exact Z|].
      intros [RI|[(c0 & Hc0 & Zc)|(_ & P)]]; apply NC.
      * left. exact RI.
      * right; left. exists c0. split; [exact Hc0|exact Zc].
      * exfalso. rewrite (VIS x P) in Hh. discriminate Hh.
  - intros wd Hwd. destruct (B4 wd Hwd) as [Hold|Enew].
    + destruct (L2 wd Hold) as [Z|[Z|NL]]; [left; exact Z|right; left; exact Z|right; right].
      intros x Hx. destruct (page_in_ranges (page_base x) lazy') eqn:E; [|reflexivity]. pose proof (B5 x E) as E0. rewrite (NL x Hx) in E0. discriminate E0.
    + subst wd. cbn [fst snd]. left. lia.
  - intros x Hx. apply (art_page_allowedb_incl A A' _ INC). exact (L3 x Hx).
  - intros x Hx. apply (art_page_allowedb_incl A A' _ INC). exact (L4 x Hx).
Qed.
End Lazy.

Section Eager.
Variable FSG : Type.
#[using="Type"] Lemma art_wmlx_eager : forall rn (G' : art_gs FSG) LB A lazy A' lazy' msz r u n,
  art_eager_ok LB A lazy -> A_wf A' -> art_lazy_ok FSG rn G' A' lazy' ->
  (forall x : word, page_in_ranges (page_base x) lazy' = true -> page_in_ranges (page_base x) lazy = true) ->
  (r + msz <= 0x7fff7000 \/ 0x10007fff8000 <= r) -> apart r msz (rn_blk rn) (2 ^ 23) -> apart r msz (rn_kbase rn) 0x2000011000 -> apart r msz (rn_parr rn) (2 ^ 23) ->
  r <= u -> u + n <= r + msz ->
  art_eager_ok ((u, n) :: LB) A' lazy'.
Proof.
  intros rn G' LB A lazy A' lazy' msz r u n (AW & EG) AW' (L1 & _) B5 Hh Ab Ak Ap Hu1 Hu2. split; [exact AW'|].
  intros b x [<-|Hb] Hx; cbn [fst snd] in Hx; destruct (page_in_ranges (page_base x) lazy') eqn:E; try reflexivity; exfalso.
  - unfold apart in *. destruct (L1 x E) as [Z|[Z|[[Z|Z] _]]]; lia.
  - pose proof (B5 x E) as E0. rewrite (EG b x Hb Hx) in E0. discriminate E0.
Qed.
End Eager.

