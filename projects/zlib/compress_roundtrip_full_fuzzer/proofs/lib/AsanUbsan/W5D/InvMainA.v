(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.InvMainA — A5 (      ,           ;           s1): the CORE of INV at main.  NEW.
    asan_nr (              , ZL2.RtMSpecANRw) needs [INV A mo WHOLEB] at the model main runs in (the top's mtop,
    clear_mat of the config's model).  [inv_main_core] proves it with A := [], from facts about main's model that
    STARTM / ASTA (the start-up layout lay Σ, ARTM_A, artm_sys) and        's entry counts give:
    - the address space: model_ivs_wf, the maps pairwise apart, the start-up grants PRB (2^37 + 68 KiB, holding R) and
      PAB (8 MiB) among the maps, R's base between PRB and PRB + 2^16, every reservation below both;
    - nothing materialized (clear_mat);
    - the counts: eager <= ENTRY_EAGER, the summed sizes <= ENTRY_TOTSZ + RESX_BYTES, at most 24 entries
      (= n_res + RESX_N + ENTRY_MAPS:          G18, the lps 7706 launch's extra reserved entries);
    - the limit: 2^39 (lim_target) <= vm_limit.
             (G18, N-11-25, lps 7706): every reservation ends at or below RTOP (the image's entries) OR is apart
    from both grants ([rsv_apart]: the launch's vDSO pair, which sits high, near the top of the mmap area); i_rsvR /
    i_rsvP read either case.
    INV field 10 (i_top) is a1spec-r10d's form, R and PAB end at or below alloc_top (      ,                  ; the
    r10c constant-ceiling form was false at higher sps); [i_top_r10d_ok] below derives it from the layout facts.
    The glue from STARTM / ASTA to these premises lives with the W5A texts (c13); this file needs only the model. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct Asan.AS.AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.BackingAlgebra Asan.AS.AsanCeil.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.RtMSpecA
  AsanUbsan.ZL2.RtMSpecANRa.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2.RtMSpecASpendH.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Small facts *)

(** the maps pairwise apart, in artm_sys's form (RT_rep's iv_apart, unfolded) *)
Definition fop_apart (l : list (word * word)) : Prop :=
  ForallOrdPairs (fun p q => bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q)
                             \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p)) l.

Lemma disj_of_fop : forall l, fop_apart l -> disj l.
Proof.
  intros l H. induction H as [|a l HF _ IH]; cbn [disj]; [exact I|]. split; [|exact IH].
  intros e' Hin. exact (proj1 (Forall_forall _ _) HF e' Hin).
Qed.

(**          (G18): the entry [e] lies wholly below [b] or wholly at or above [b + n] *)
Definition rsv_apart (e : word * word) (b n : Z) : Prop :=
  bv_unsigned (fst e) + bv_unsigned (snd e) <= b \/ b + n <= bv_unsigned (fst e).

(** a range at or above every entry's end is free of the list *)
Lemma region_free_below : forall (l : list (word * word)) (lo n : word),
  (forall e, In e l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned lo) -> region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n H; cbn [region_free]; [reflexivity|].
  rewrite IH by (intros e He; apply H; right; exact He).
  pose proof (H (a, sz) (or_introl eq_refl)) as Ha. cbn [fst snd] in Ha.
  unfold iv_overlap. rewrite (proj2 (Z.ltb_ge (bv_unsigned lo) (bv_unsigned a + bv_unsigned sz)) ltac:(lia)).
  reflexivity.
Qed.

Lemma wholeb_val : RtMSpecASpendH.WHOLEB = 113279774832.
Proof. vm_compute. reflexivity. Qed.

Lemma minv_nil_clear : forall m, m_vm_materialized m = [] -> eager_used m <= vm_limit (m_vmmaps m) -> MInv [] m.
Proof.
  intros m Hm Hb. constructor.
  - rewrite Hm. constructor.
  - intros p Hp. rewrite Hm in Hp. destruct Hp.
  - intros p Hp. rewrite Hm in Hp. destruct Hp.
  - intros p Hp. rewrite Hm in Hp. destruct Hp.
  - cbn [A_bytes]. lia.
Qed.

(** ** 2. The core *)

Section Core.
Context {AR__ : AsanRes}.

Lemma RES_le : forall m, RES m <= A_RSZ + A_PABSZ.
Proof.
  intros m. unfold RES.
  pose proof (BackingAlgebra.zcount_le_len (cov m) a_rb nR) as H1.
  pose proof (BackingAlgebra.zcount_le_len (cov m) a_pab nP) as H2.
  rewrite nR_val in H1. rewrite nP_val in H2. lia.
Qed.

Theorem inv_main_core : forall (m : Model) (PRB RTOP : Z),
  BackingAlgebra.model_ivs_wf m ->
  m_vm_materialized m = [] ->
  fop_apart (vm_maps (m_vmmaps m)) ->
  In (Z_to_bv 64 PRB, Z_to_bv 64 0x2000011000) (vm_maps (m_vmmaps m)) ->
  In (Z_to_bv 64 a_pab, Z_to_bv 64 0x800000) (vm_maps (m_vmmaps m)) ->
  0 < PRB -> PRB + 0x2000011000 <= 2 ^ 47 ->
  PRB <= a_rb <= PRB + 2 ^ 16 ->
  PRB + 0x2000011000 <= a_pab \/ a_pab + 0x800000 <= PRB ->
  (forall e, In e (vm_reserved (m_vmmaps m)) -> bv_unsigned (fst e) + bv_unsigned (snd e) <= RTOP
                                                \/ (rsv_apart e PRB 0x2000011000 /\ rsv_apart e a_pab 0x800000)) ->
  RTOP <= PRB -> RTOP <= a_pab ->
  (a_rb + A_RSZ <= alloc_top (m_vmmaps m) /\ a_pab + A_PABSZ <= alloc_top (m_vmmaps m)) ->
  eager_used m <= 16519168 ->
  gw_sizes (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) <= 17729664598016 + 81920 ->
  (length (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) <= 24)%nat ->
  2 ^ 39 <= vm_limit (m_vmmaps m) ->
  INV [] m RtMSpecASpendH.WHOLEB.
Proof.
  intros m PRB RTOP Hwf Hmat Hap HinR HinP HP0 HP1 HSB HRP Hrsv HT1 HT2 H10 He Ht Hl Hlim.
  pose proof a_rb_rng as Ra. pose proof a_pab_rng as Rp.
  pose proof (RES_le m) as HRES. pose proof wholeb_val as HW.
  pose proof (proj1 (Nat2Z.inj_le _ _) Hl) as Hl'. cbn [Z.of_nat Pos.of_succ_nat] in Hl'.
  unfold A_RSZ, A_PABSZ in *.
  constructor; try unfold A_RSZ, A_PABSZ.
  - exact Hwf.
  - apply (minv_nil_clear m Hmat). lia.
  - unfold A_wf. constructor.
  - exact (disj_of_fop _ Hap).
  - exists (Z_to_bv 64 PRB, Z_to_bv 64 0x2000011000). split; [exact HinR|].
    unfold BackingAlgebra.B, BackingAlgebra.S. cbn [fst snd]. rewrite !u64l by lia. lia.
  - exists (Z_to_bv 64 a_pab, Z_to_bv 64 0x800000). split; [exact HinP|].
    unfold BackingAlgebra.B, BackingAlgebra.S. cbn [fst snd]. rewrite !u64l by lia. lia.
  - (*          (G18): each entry is below RTOP, or apart from the R grant, which holds R *)
    unfold rsv_of. apply region_free_intro. intros a sz Hin.
    pose proof (Hrsv (a, sz) Hin) as Hr. unfold rsv_apart in Hr. cbn [fst snd] in Hr.
    unfold iv_overlap. rewrite !u64l by lia. apply Bool.andb_false_iff.
    destruct (Z.le_gt_cases (bv_unsigned a + bv_unsigned sz) a_rb) as [Hc|Hc];
      [left; apply Z.ltb_ge; lia | right; apply Z.ltb_ge; lia].
  - (*          (G18): each entry is below RTOP, or apart from the PAB grant *)
    unfold rsv_of. apply region_free_intro. intros a sz Hin.
    pose proof (Hrsv (a, sz) Hin) as Hr. unfold rsv_apart in Hr. cbn [fst snd] in Hr.
    unfold iv_overlap. rewrite !u64l by lia. apply Bool.andb_false_iff.
    destruct (Z.le_gt_cases (bv_unsigned a + bv_unsigned sz) a_pab) as [Hc|Hc];
      [left; apply Z.ltb_ge; lia | right; apply Z.ltb_ge; lia].
  - lia.
  - exact H10.
  - cbn [A_bytes]. rewrite HW. lia.
  - rewrite HW. lia.
  - (*         (    b2): i_pl's witness form, from the same totals (RtMSpecANRa.i_pl_of_totals) *)
    pose proof Hwf as (_ & _ & _ & Wsp).
    apply i_pl_of_totals;
      [lia
      | unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base, AsanCeil.bottomup_floor; lia
      | exact (AsanCeil.alloc_ceiling_le_alloc_top _ Wsp)
      |].
    unfold PLs, PLn, rsv_of, maps_of. rewrite HW. unfold AsanCeil.alloc_ceiling, AsanCeil.bottomup_floor. lia.
Qed.

(** r10d's field 10 (R and PAB end at or below alloc_top,                after        's        finding), from the
    same layout facts: both grants end at or below l_ACEIL = l_sp0 - STACK_WIN, and artm_sys puts l_sp0 at
    vm_init_sp, so l_ACEIL = alloc_top *)
Lemma i_top_r10d_ok : forall (m : Model) (PRB : Z),
  PRB <= a_rb <= PRB + 2 ^ 16 ->
  PRB + 0x2000011000 <= alloc_top (m_vmmaps m) -> a_pab + 0x800000 <= alloc_top (m_vmmaps m) ->
  a_rb + A_RSZ <= alloc_top (m_vmmaps m) /\ a_pab + A_PABSZ <= alloc_top (m_vmmaps m).
Proof. intros m PRB HSB H1 H2. unfold A_RSZ, A_PABSZ. lia. Qed.

End Core.

(** ** 3. The AsanRes instance at main, from the start-up layout's numbers (lay Σ's l_SB, l_PAB) *)
Section Inst.
Variables (SB PAB : Z).
Hypothesis SB_al : SB mod 2 ^ 16 = 0.
Hypothesis SB_rng : 0 < SB /\ SB + 2 ^ 37 <= 2 ^ 47.
Hypothesis PAB_al : PAB mod 4096 = 0.
Hypothesis PAB_rng : 0 < PAB /\ PAB + 0x800000 <= 2 ^ 47.

Lemma sb_al4096 : SB mod 4096 = 0.
Proof.
  pose proof (Z.div_mod SB (2 ^ 16) ltac:(lia)) as D. rewrite SB_al in D.
  rewrite D. replace (2 ^ 16 * (SB / 2 ^ 16) + 0) with ((16 * (SB / 2 ^ 16)) * 4096) by lia.
  apply Z_mod_mult.
Qed.

Definition ar_main : AsanRes :=
  mkAsanRes SB PAB sb_al4096 ltac:(unfold A_RSZ; lia) PAB_al ltac:(unfold A_PABSZ; lia).

Lemma ar_main_rb : @a_rb ar_main = SB. Proof. reflexivity. Qed.
Lemma ar_main_pab : @a_pab ar_main = PAB. Proof. reflexivity. Qed.
End Inst.

(** ** 4. Main's facts as one record, the invariant from them, and asan_nr at main *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  AsanUbsan.ZL2.RtMSpecAPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2.RtMSpecANRw.

Section Main.
Context {CE__ : Ceiling} {AR__ : AsanRes}.

Record MainFacts (m : Model) (PRB RTOP : Z) : Prop := mkMainFacts {
  mf_wf : BackingAlgebra.model_ivs_wf m;
  mf_mat : m_vm_materialized m = [];
  mf_apart : fop_apart (vm_maps (m_vmmaps m));
  mf_prb_in : In (Z_to_bv 64 PRB, Z_to_bv 64 0x2000011000) (vm_maps (m_vmmaps m));
  mf_pab_in : In (Z_to_bv 64 a_pab, Z_to_bv 64 0x800000) (vm_maps (m_vmmaps m));
  mf_prb_pos : 0 < PRB;
  mf_prb_end : PRB + 0x2000011000 <= 2 ^ 47;
  mf_sb : PRB <= a_rb <= PRB + 2 ^ 16;
  mf_prb_pab : PRB + 0x2000011000 <= a_pab \/ a_pab + 0x800000 <= PRB;
  (*          (G18): an entry ends at or below RTOP (the image's) or is apart from both grants (the launch's vDSO
     pair) *)
  mf_rsv : forall e, In e (vm_reserved (m_vmmaps m)) -> bv_unsigned (fst e) + bv_unsigned (snd e) <= RTOP
                                                    \/ (rsv_apart e PRB 0x2000011000 /\ rsv_apart e a_pab 0x800000);
  mf_rtop_prb : RTOP <= PRB;
  mf_rtop_pab : RTOP <= a_pab;
  mf_top : a_rb + A_RSZ <= alloc_top (m_vmmaps m) /\ a_pab + A_PABSZ <= alloc_top (m_vmmaps m);
  mf_eager : eager_used m <= 16519168;
  mf_totsz : gw_sizes (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) <= 17729664598016 + 81920;
  mf_len : (length (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) <= 24)%nat;
  mf_lim : 2 ^ 39 <= vm_limit (m_vmmaps m)
}.

(** r10d: field 10 is [mf_top] (<= alloc_top); r10c's extra premise R10C is gone *)
Theorem inv_main : forall m PRB RTOP, MainFacts m PRB RTOP -> INV [] m RtMSpecASpendH.WHOLEB.
Proof. intros m PRB RTOP []. apply (inv_main_core m PRB RTOP); assumption. Qed.

Corollary nr_main : forall m PRB RTOP, MainFacts m PRB RTOP ->
  forall cu u2win stage fuel argv (s : Prog.PState) tr,
    ~ tstuck nstep_ok (rt_whole_g alA cu u2win stage fuel argv s) m tr.
Proof.
  intros m PRB RTOP HF cu u2win stage fuel argv s tr.
  exact (RtMSpecANRw.asan_nr [] cu u2win stage fuel argv s m (inv_main m PRB RTOP HF) tr).
Qed.
End Main.
