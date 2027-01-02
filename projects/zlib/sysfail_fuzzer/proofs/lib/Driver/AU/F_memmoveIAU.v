(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTier0U.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Lemma imm_skipn_cons : forall {X} (l : list X) (i : nat) (x : X),
  nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
Proof.
  intros X l. induction l as [|y l IH]; intros [|i] x H; cbn in H |- *; try discriminate.
  - inversion H; subst; reflexivity.
  - apply IH; exact H.
Qed.

Lemma imm_firstn_snoc : forall {X} (l : list X) (i : nat) (x : X),
  nth_error l i = Some x -> firstn (S i) l = firstn i l ++ [x].
Proof.
  intros X l. induction l as [|y l IH]; intros [|i] x H; cbn in H |- *; try discriminate.
  - inversion H; subst; reflexivity.
  - f_equal. apply IH; exact H.
Qed.

Lemma imm_bytes_at_det : forall segs m a (l1 l2 : list byte),
  bytes_at segs m a l1 -> bytes_at segs m a l2 -> length l1 = length l2 -> l1 = l2.
Proof.
  intros segs m a l1 l2 (_ & _ & H1) (_ & _ & H2) HL.
  apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i (length l1)) as [Hi | Hi].
  - rewrite <- (H1 i Hi), <- (H2 i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None l1 i)) by lia. rewrite (proj2 (nth_error_None l2 i)) by lia. reflexivity.
Qed.

Local Ltac weq := first [ reflexivity
                        | (f_equal; lia)
                        | (rewrite ?unsigned_lit by lia; f_equal; lia)
                        | (apply Z_to_bv_bv_unsigned)
                        | (symmetry; apply Z_to_bv_bv_unsigned)
                        | (rewrite Z.add_0_r; symmetry; apply Z_to_bv_bv_unsigned)
                        | (rewrite Z.add_0_r; apply Z_to_bv_bv_unsigned) ].

Section CANSEC1. Context {rc : runConstT}.

Definition imemmove_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a7 t3 t4 t5 t6 : word) (D : Z) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 a5 a6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(D, D + Z.of_nat (length src))]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' D [CB (length src) src].

Section Memmove.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (SA : Z) (src junk : list byte).
  #[local] Abbreviation D := (bv_unsigned a0).
  #[local] Abbreviation n := (Z.of_nat (length src)).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis SRC : bytes_at asegs m SA src.
  Hypothesis DST : rw_cells asegs m D [CB (length src) junk].
  Hypothesis A1 : a1 = Z_to_bv 64 SA.
  Hypothesis A2 : a2 = Z_to_bv 64 n.
  Hypothesis SAW : (SA < 2^64)%Z.
  Hypothesis DSMALL : (0 < n -> D + n < 2^63)%Z.
  Hypothesis SSMALL : (0 < n -> SA + n < 2^63)%Z.
  Hypothesis RS : rng RNG SA n.
  Hypothesis RD : rng RNG D n.
  #[local] Abbreviation POST := (imemmove_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a0 a7 t3 t4 t5 t6 D src m).

   
  Lemma imm_fwd : forall (k : nat) (i : Z) (mc : word -> option byte) (bs : list byte) (w1 w2 w3 x14 x15 x16 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> (D < SA)%Z ->
    w1 = Z_to_bv 64 (SA + i) -> w2 = Z_to_bv 64 (D + n) -> w3 = Z_to_bv 64 (D + i) ->
    bytes_at asegs mc (SA + i)%Z (skipn (Z.to_nat i) src) ->
    u8arr asegs mc D bs -> length bs = length src ->
    (forall j, (j < Z.to_nat i)%nat -> nth_error bs j = nth_error src j) ->
    munch [(D, D + n)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 w1 w2 w3 x14 x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f___sanitizer_internal_memmove + 0x10)) fc None mc (seg_rom asegs)).
  Proof.
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
    induction k as [|k IH]; intros i mc bs w1 w2 w3 x14 x15 x16 Hk Hi DS E1 E2 E3 SRCi ARR LBS DONE MU WM MI1;
      [exfalso; lia|].
    pose proof (DSMALL ltac:(lia)) as DSM. pose proof (SSMALL ltac:(lia)) as SSM.
    subst w1 w2 w3.
    destruct (nth_error src (Z.to_nat i)) as [b|] eqn:NB. 2:{ exfalso. apply nth_error_None in NB. lia. }
    rewrite (imm_skipn_cons src (Z.to_nat i) b NB) in SRCi.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app asegs mc (SA + i)%Z [b]
                       (skipn (S (Z.to_nat i)) src)) SRCi) as [SRCb SRCt].
    cbn [length] in SRCt. replace (SA + i + Z.of_nat 1)%Z with (SA + i + 1)%Z in SRCt by lia.
    pose proof (u8ro_read asegs mc (SA + i)%Z [b] 0%Z b (wa (SA + i)%Z) SRCb eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RDb.
    clear SRCi SRCb.
    zstep. cbv beta.
    pose proof (u8arr_store_ok asegs mc D bs i (wa (D + i)%Z) ARR ltac:(rewrite LBS; lia) eq_refl) as SOK.
    zstep.
    pose proof (u8arr_write asegs mc D bs i b ARR ltac:(rewrite LBS; lia)) as ARR'.
    clear ARR.
    change (le1 (Z_to_bv 64 (bv_unsigned b))) with (le1 (zxb b)). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1_zxb.
    store_done.
    zstep. zstep. zstep. if_cases K; zify_cond K.
    - eapply (IH (i + 1)%Z); [lia | lia | exact DS | weq | weq | weq | | exact ARR' | rewrite Arr.upd_length; exact LBS | |
                               assumption | assumption | assumption].
      + replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. replace (SA + (i + 1))%Z with (SA + i + 1)%Z by lia.
        exact SRCt.
      + intros j Hj. destruct (Nat.eq_dec j (Z.to_nat i)).
        * subst j. rewrite Arr.nth_error_upd_same by (rewrite LBS; lia). symmetry; exact NB.
        * rewrite Arr.nth_error_upd_other by lia. apply DONE. lia.
    - zstep. zstep.
      assert (E : upd bs (Z.to_nat i) b = src).
      { apply nth_error_ext. intros j. destruct (Nat.eq_dec j (Z.to_nat i)).
        * subst j. rewrite Arr.nth_error_upd_same by (rewrite LBS; lia). symmetry; exact NB.
        * rewrite Arr.nth_error_upd_other by lia. destruct (Nat.lt_ge_cases j (Z.to_nat i)); [apply DONE; lia|].
          rewrite (proj2 (nth_error_None _ _)) by (rewrite LBS; lia). rewrite (proj2 (nth_error_None _ _)) by lia.
          reflexivity. }
      rewrite E in ARR'. apply rw_cells_of_u8arr in ARR'. finish2.
  Qed.

  

  Lemma imm_bwd : forall (K : nat) (k : Z) (mc : word -> option byte) (bs : list byte) (w1 w2 w3 x14 x15 x16 : word),
    Z.to_nat (k + 1) = K -> (0 <= k < n)%Z -> (SA < D)%Z ->
    w1 = Z_to_bv 64 SA -> w2 = Z_to_bv 64 1 -> w3 = Z_to_bv 64 k ->
    bytes_at asegs mc SA (firstn (Z.to_nat (k + 1)) src) ->
    u8arr asegs mc D bs -> length bs = length src ->
    (forall j, (Z.to_nat k < j)%nat -> nth_error bs j = nth_error src j) ->
    munch [(D, D + n)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 w1 w2 w3 x14 x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f___sanitizer_internal_memmove + 0x38)) fc None mc (seg_rom asegs)).
  Proof.
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
    induction K as [|K IH]; intros k mc bs w1 w2 w3 x14 x15 x16 HK Hk DS E1 E2 E3 SRCp ARR LBS DONE MU WM MI1;
      [exfalso; lia|].
    pose proof (DSMALL ltac:(lia)) as DSM. pose proof (SSMALL ltac:(lia)) as SSM.
    subst w1 w2 w3.
    destruct (nth_error src (Z.to_nat k)) as [b|] eqn:NB. 2:{ exfalso. apply nth_error_None in NB. lia. }
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) in SRCp by lia.
    rewrite (imm_firstn_snoc src (Z.to_nat k) b NB) in SRCp.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app asegs mc SA (firstn (Z.to_nat k) src) [b])
                SRCp) as [SRCq SRCb].
    rewrite firstn_length_le in SRCb by lia. rewrite Z2Nat.id in SRCb by lia.
    pose proof (u8ro_read asegs mc (SA + k)%Z [b] 0%Z b (wa (SA + k)%Z) SRCb eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RDb.
    assert (LQ : Z.of_nat (length (firstn (Z.to_nat k) src)) = k) by (rewrite firstn_length_le by lia; lia).
    clear SRCp SRCb.
    zstep. zstep. cbv beta.
    zstep. zstep. zstep.
    pose proof (u8arr_store_ok asegs mc D bs k (wa (D + k)%Z) ARR ltac:(rewrite LBS; lia) eq_refl) as SOK.
    zstep.
    pose proof (u8arr_write asegs mc D bs k b ARR ltac:(rewrite LBS; lia)) as ARR'.
    clear ARR.
    change (le1 (Z_to_bv 64 (bv_unsigned b))) with (le1 (zxb b)). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1_zxb.
    store_done.
    zstep. if_cases KC; zify_cond KC.
    - eapply (IH (k - 1)%Z); [lia | lia | exact DS | weq | weq | weq | | exact ARR' | rewrite Arr.upd_length; exact LBS | |
                               assumption | assumption | assumption].
      + replace (Z.to_nat (k - 1 + 1)) with (Z.to_nat k) by lia. exact SRCq.
      + intros j Hj. destruct (Nat.eq_dec j (Z.to_nat k)).
        * subst j. rewrite Arr.nth_error_upd_same by (rewrite LBS; lia). symmetry; exact NB.
        * rewrite Arr.nth_error_upd_other by lia. apply DONE. lia.
    - zstep.
      assert (E : upd bs (Z.to_nat k) b = src).
      { apply nth_error_ext. intros j. destruct (Nat.eq_dec j (Z.to_nat k)).
        * subst j. rewrite Arr.nth_error_upd_same by (rewrite LBS; lia). symmetry; exact NB.
        * rewrite Arr.nth_error_upd_other by lia. apply DONE. lia. }
      rewrite E in ARR'. apply rw_cells_of_u8arr in ARR'. finish2.
  Qed.

   
  Lemma imm_body : (0 <= n)%Z ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 AddrAUS.f___sanitizer_internal_memmove) fc None m (seg_rom asegs)).
  Proof.
    intros N0. pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
    assert (NB63 : (n < 2^63)%Z).
    { destruct (Z.eq_dec n 0) as [E0 | E0]; [lia|]. pose proof (DSMALL ltac:(lia)) as DS'. lia. }
    pose proof (munch_refl [(D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (u8arr_of_rw_cells asegs m D (length src) junk DST) as ARR.
    assert (LJ : length junk = length src) by (pose proof DST as [[WF _] _]; cbn in WF; destruct WF as [WF _]; lia).
    subst a1 a2.
    zstep. if_cases K; zify_cond K; try rewrite ?unsigned_lit in K by lia.
    - zstep. if_cases K2; zify_cond K2; try rewrite ?unsigned_lit in K2 by lia.
      + zstep.
        assert (EJ : junk = src).
        { destruct ARR as [AB _]. eapply imm_bytes_at_det; [exact AB | | exact LJ].
          replace D with SA by lia. exact SRC. }
        pose proof DST as DST'. rewrite EJ in DST'. finish2.
      + zstep. if_cases K3; zify_cond K3.
        * zstep.
          assert (L0 : length src = 0%nat) by lia.
          assert (EJ : junk = src).
          { rewrite (proj1 (length_zero_iff_nil src) L0), (proj1 (length_zero_iff_nil junk) ltac:(lia)). reflexivity. }
          pose proof DST as DST'. rewrite EJ in DST'. finish2.
        * zstep. zstep.
          eapply (imm_bwd (Z.to_nat (n - 1 + 1)) (n - 1)%Z m junk);
            [reflexivity | lia | lia | weq | weq | weq | | exact ARR | exact LJ | | exact MU | exact WM | exact MI].
          -- replace (Z.to_nat (n - 1 + 1)) with (length src) by lia. rewrite firstn_all. exact SRC.
          -- intros j Hj. rewrite (proj2 (nth_error_None junk j)) by lia. rewrite (proj2 (nth_error_None src j)) by lia.
             reflexivity.
    - zstep. if_cases K3; zify_cond K3.
      + zstep.
        assert (L0 : length src = 0%nat) by lia.
        assert (EJ : junk = src).
        { rewrite (proj1 (length_zero_iff_nil src) L0), (proj1 (length_zero_iff_nil junk) ltac:(lia)). reflexivity. }
        pose proof DST as DST'. rewrite EJ in DST'. finish2.
      + zstep. zstep.
        eapply (imm_fwd (Z.to_nat (n - 0)) 0%Z m junk);
          [reflexivity | lia | lia | weq | weq | weq | | exact ARR | exact LJ | | exact MU | exact WM | exact MI].
        * replace (SA + 0)%Z with SA by lia. exact SRC.
        * intros j Hj. cbn in Hj. lia.
  Qed.
End Memmove.



Definition imemmove_postW (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src].

Lemma imemmove_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at asegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (0 < bv_unsigned a2 -> bv_unsigned a0 + bv_unsigned a2 < 2^63 /\ bv_unsigned a1 + bv_unsigned a2 < 2^63)%Z ->
  mem_inv asegs m ->
  rng RNG (bv_unsigned a1) (bv_unsigned a2) ->
  rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  evtF asegs RNG (imemmove_postW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAUS.f___sanitizer_internal_memmove) fc None m (seg_rom asegs)).
Proof.
  intros until junk. intros SRC LEN DST SM MI RS RD.
  pose proof (bv_unsigned_in_range 64 a2) as R2. unfold bv_modulus in R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R2.
  pose proof (bv_unsigned_in_range 64 a1) as R1. unfold bv_modulus in R1. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1.
  assert (NL : Z.of_nat (length src) = bv_unsigned a2) by (rewrite LEN; apply Z2Nat.id; lia).
  rewrite <- LEN in DST.
  eapply evtF_mono.
  { eapply (imm_body RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
              (bv_unsigned a1) src junk);
      first [ eassumption
            | (symmetry; apply Z_to_bv_bv_unsigned)
            | (rewrite NL; symmetry; apply Z_to_bv_bv_unsigned)
            | (rewrite NL; eassumption)
            | (rewrite NL; intros HP; destruct (SM HP); lia)
            | lia ]. }
  intros ms' P. unfold imemmove_post in P.
  destruct P as (x1 & x2 & x3 & x4 & x5 & x6 & m' & E & MU & WM & MI' & RW).
  exists t0, t1, t2, x1, x2, x3, x4, x5, x6, a7, t3, t4, t5, t6, m'.
  rewrite NL in MU. rewrite LEN in RW. exact (conj E (conj MU (conj WM (conj MI' RW)))).
Qed.
End CANSEC1.
