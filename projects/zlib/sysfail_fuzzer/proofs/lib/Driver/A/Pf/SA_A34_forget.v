(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag ASegKitA AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

Definition forget34_start := (addr! (AddrAS.f_dsl_step + 0x3a84)).
Definition forget34_head := (addr! (AddrAS.f_dsl_step + 0x3a90)).
Definition forget34_next := (addr! (AddrAS.f_dsl_step + 0x3ad0)).
Definition forget34_hit := (addr! (AddrAS.f_dsl_step + 0x3d18)).
Definition forget34_exit := (addr! (AddrAS.f_dsl_step + 0x3d38)).

Definition forget34_prior (v : vmc) (p i : Z) :=
  forall j n, 0 <= j < i -> nth_error (mv_h v) (Z.to_nat j) <> Some (6,p,n).

Lemma forget34_shadow_len : forall V, V mod 8 = 0 -> nshz V VSIZE = 81%nat.
Proof.
  intros V AL. unfold nshz, VSIZE. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

Lemma forget34_shadow_at : forall V i k, V mod 8 = 0 -> 0 <= V -> 0 <= i -> 0 <= k ->
  Z.shiftr (V + 24*i + 8*k) 3 + SHB = shadow_of V + (k + 3*i).
Proof.
  intros. unfold shadow_of. replace (V + 24*i + 8*k) with (V + 8*(k + 3*i)) by ring.
  rewrite ShadowA.shr3_add by lia. ring.
Qed.

Section Scan.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (V pv : Z) (v : vmc).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s5 s7 s8 s9 s10 t3 t4 t5 t6 : word).
  Let at34 pc a0 a1 a2 a3 a4 a5 a6 a7 :=
    evtF psegsAS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 (wz V) s5 (wz pv) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
                  FR (wz pc) fc None m (seg_rom psegsAS)).

  Lemma sa34_forget_setup : forall a0 a1 a2 a3 a4 a5 a6 a7,
    at34 forget34_head a0 a1 (wz 0) a3 (wz 6) (wz 384) a6 a7 ->
    at34 forget34_start a0 a1 a2 a3 a4 a5 a6 a7.
  Proof. intros until a7; intros K. unfold at34, forget34_start in *. do 3 zstep. exact K. Qed.

  Lemma sa34_forget_iter : forall i k p n a0 a1 a3 a6 a7,
    0 <= i < 16 -> 0 <= V -> V + 648 <= 2^47 -> V mod 8 = 0 ->
    0 <= k < 2^31 -> 0 <= p < 2^64 -> 0 <= pv < 2^64 ->
    rw_cells psegsAS m (V + 24*i + 192) (hcell (k,p,n)) ->
    shz0 psegsAS m V VSIZE -> rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    (k = 6 -> p = pv ->
      at34 forget34_hit (wz (V+24*i+192)) (wz (V+24*i+200)) (wz (24*i)) (wz (V+24*i))
          (wz 6) (wz 384) (wz (shadow_of V + (24+3*i))) (wz p)) ->
    ((k <> 6 \/ p <> pv) -> forall b0 b1 b3 b6 b7,
      at34 forget34_next b0 b1 (wz (24*i)) b3 (wz 6) (wz 384) b6 b7) ->
    at34 forget34_head a0 a1 (wz (24*i)) a3 (wz 6) (wz 384) a6 a7.
  Proof.
    intros i k p n a0 a1 a3 a6 a7 IR VL VU AL KR PR PVR VE SZ FV FS HIT MISS.
    unfold at34, forget34_head in *. unfold shz0 in SZ.
    rewrite (forget34_shadow_len V AL) in SZ, FS. unfold VSIZE in FV.
    assert (ESK : Z.shiftr (V + 24*i + 192) 3 + SHB = shadow_of V + (24+3*i))
      by exact (forget34_shadow_at V i 24 AL VL ltac:(lia) ltac:(lia)).
    assert (ESP : Z.shiftr (V + 24*i + 200) 3 + SHB = shadow_of V + (25+3*i))
      by exact (forget34_shadow_at V i 25 AL VL ltac:(lia) ltac:(lia)).
    assert (SR : 0 <= shadow_of V /\ shadow_of V + 81 <= 2^64)
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    change (Z.of_nat 81) with 81 in FS. unfold hcell in VE.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsAS m (V + 24*i + 192)
       [C4 (wz k); C4 (wz 0)] [C8 (wz p); C8 (wz n)]) VE) as [_ PE].
    cbn [cells_size csize Nat.add] in PE.
    replace (V + 24*i + 192 + Z.of_nat 8) with (V + 24*i + 200) in PE by lia.
    do 4 zstep. rewrite ESK. shz_rd SZ (24+3*i). zstep. zstep. if_false.
    zstep. rewrite (sx32_small k) by lia. zstep.
    destruct (Z.eq_dec k 6) as [EK|NK].
    - brF_f G. clear G. do 3 zstep. rewrite ESP. shz_rd SZ (25+3*i).
      zstep. zstep. if_true. zstep. zstep.
      destruct (Z.eq_dec p pv) as [EP|NP].
      + brF_t G. apply HIT; assumption.
      + brF_f G. apply MISS. right; exact NP.
    - brF_t G. apply MISS. left; exact NK.
  Qed.

  Lemma sa34_forget_backedge : forall i b0 b1 b3 b6 b7,
    0 <= i < 16 ->
    (i = 15 -> at34 forget34_exit b0 b1 (wz (24*(i+1))) b3 (wz 6) (wz 384) b6 b7) ->
    (i < 15 -> at34 forget34_head b0 b1 (wz (24*(i+1))) b3 (wz 6) (wz 384) b6 b7) ->
    at34 forget34_next b0 b1 (wz (24*i)) b3 (wz 6) (wz 384) b6 b7.
  Proof.
    intros i b0 b1 b3 b6 b7 IR END MORE. unfold at34, forget34_next in *. zstep.
    replace (24*i + 24) with (24*(i+1)) by ring. zstep.
    destruct (Z.eq_dec i 15) as [Y|N].
    - brF_f G. zstep. apply END; exact Y.
    - brF_t G. apply MORE; lia.
  Qed.

  Lemma sa34_forget_scan : forall (fuel : nat) i a0 a1 a3 a6 a7,
    VAT psegsAS m V v -> vmc_wf v -> amem_rng V VSIZE -> V mod 8 = 0 -> 0 <= pv < 2^64 ->
    shz0 psegsAS m V VSIZE -> rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    0 <= i -> i + Z.of_nat fuel = 16 -> (0 < fuel)%nat -> forget34_prior v pv i ->
    (forget34_prior v pv 16 -> forall b0 b1 b3 b6 b7,
      at34 forget34_exit b0 b1 (wz 384) b3 (wz 6) (wz 384) b6 b7) ->
    (forall j n, 0 <= j < 16 -> forget34_prior v pv j -> nth_error (mv_h v) (Z.to_nat j) = Some (6,pv,n) ->
      at34 forget34_hit (wz (V+24*j+192)) (wz (V+24*j+200)) (wz (24*j)) (wz (V+24*j))
            (wz 6) (wz 384) (wz (shadow_of V + (24+3*j))) (wz pv)) ->
    at34 forget34_head a0 a1 (wz (24*i)) a3 (wz 6) (wz 384) a6 a7.
  Proof.
    induction fuel as [|fuel IH]; intros i a0 a1 a3 a6 a7 VT WF VR AL PR SZ FV FS I0 IC NF PRE END HIT; [lia|].
    assert (IR : 0 <= i < 16) by lia.
    pose proof (wf_h_len v WF) as HL.
    destruct (nth_error (mv_h v) (Z.to_nat i)) as [[[k p] n]|] eqn:NTH;
      [|apply nth_error_None in NTH; unfold NHANDLES in HL; lia].
    pose proof (proj1 (Forall_forall _ _) (wf_h v WF) _ (nth_error_In _ _ NTH)) as HR.
    cbn in HR. unfold zi31, zu64 in HR. destruct HR as (KR & PTR & NR).
    destruct (proj1 (VAT_hsplit psegsAS m V v HL) VT) as (_ & HH & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & SPL & LEN). rewrite SPL in HH.
    destruct (proj1 (hcells_split3 psegsAS m (V + 192) pre (k,p,n) post) HH) as (_ & VE & _).
    rewrite LEN, Z2Nat.id in VE by lia. replace (V+192+24*i) with (V+24*i+192) in VE by ring.
    eapply (sa34_forget_iter i k p n); try eassumption.
    1-2: unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia.
    - intros -> ->. eapply HIT; eassumption.
    - intros MISS b0 b1 b3 b6 b7.
      assert (PRE' : forget34_prior v pv (i+1)).
      { intros j n' J. destruct (Z.eq_dec j i) as [->|NE]; [|apply PRE; lia].
        rewrite NTH. intros E. injection E as K P N. destruct MISS; congruence. }
      eapply sa34_forget_backedge; [exact IR| |].
      + intros ->. apply END. exact PRE'.
      + intros LT. eapply (IH (i+1)); try eassumption; lia.
  Qed.

  Lemma sa34_forget_walk : forall a0 a1 a2 a3 a4 a5 a6 a7,
    VAT psegsAS m V v -> vmc_wf v -> amem_rng V VSIZE -> V mod 8 = 0 -> 0 <= pv < 2^64 ->
    shz0 psegsAS m V VSIZE -> rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    (forget34_prior v pv 16 -> forall b0 b1 b3 b6 b7,
      at34 forget34_exit b0 b1 (wz 384) b3 (wz 6) (wz 384) b6 b7) ->
    (forall j n, 0 <= j < 16 -> forget34_prior v pv j -> nth_error (mv_h v) (Z.to_nat j) = Some (6,pv,n) ->
      at34 forget34_hit (wz (V+24*j+192)) (wz (V+24*j+200)) (wz (24*j)) (wz (V+24*j))
            (wz 6) (wz 384) (wz (shadow_of V + (24+3*j))) (wz pv)) ->
    at34 forget34_start a0 a1 a2 a3 a4 a5 a6 a7.
  Proof.
    intros until a7. intros VT WF VR AL PR SZ FV FS END HIT.
    apply sa34_forget_setup. eapply (sa34_forget_scan 16%nat 0); try eassumption; try lia.
    intros j n J. lia.
  Qed.
End Scan.
