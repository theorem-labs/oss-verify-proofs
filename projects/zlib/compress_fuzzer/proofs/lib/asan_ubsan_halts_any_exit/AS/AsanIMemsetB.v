(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanIMemsetB.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import SumsLib Sums_codeB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanIMemsetB () := "K47Corelib4Init5Logic3and01I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit5WorldHTgt_compress_fuzzer_both1M?loaded_segmentsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS5Hoare3at_C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS<AsanIMemsetBBasan_imemset_entryK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_649f8I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_649fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a04C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a08C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a0cC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a10C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a14C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a18C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a1cC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a20C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a24C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a28C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a2cC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a30C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a34C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a38C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a3cC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a40C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a44C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a48C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a4cC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a50C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:Sums_codeB7W_64a54I47Corelib4Init5Logic4True00C35stdpp9decidableEbool_decide_eq_true_1C35stdpp4base:decide_relC35stdpp6option=option_eq_decC45stdpp9bitvector;definitions9bv_eq_decK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C35stdpp9decidable;bool_decideK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SumsLib7code_atK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS<AsanIMemsetB=imemset_words".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition imemset_words : list (bv 32) :=
  [W_649f8; W_649fc; W_64a00; W_64a04; W_64a08; W_64a0c; W_64a10; W_64a14;
   W_64a18; W_64a1c; W_64a20; W_64a24; W_64a28; W_64a2c; W_64a30; W_64a34;
   W_64a38; W_64a3c; W_64a40; W_64a44; W_64a48; W_64a4c; W_64a50; W_64a54].

Definition imemset_clob : list reg := [11; 12; 13].

Definition align15 (n : Z) (s : word) : Z := Z.land (Z.lor n (bv_unsigned s)) 15.

Lemma land15_range : forall x, (0 <= x)%Z -> (0 <= Z.land x 15 < 16)%Z.
Proof.
  intros x Hx. change 15%Z with (Z.ones 4). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma align15_range : forall n s, (0 <= n)%Z -> (0 <= align15 n s < 16)%Z.
Proof.
  intros n s Hn. unfold align15. apply land15_range. apply Z.lor_nonneg. pose proof (u64_range s). lia.
Qed.

Lemma u_align15 : forall n (s : word), (0 <= n < 2 ^ 64)%Z ->
  bv_unsigned (v_andi (v_or (Z_to_bv 64 n) s) 15) = align15 n s.
Proof.
  intros n s Hn. pose proof (u64_range s) as Hs.
  pose proof (Z_lor_range n (bv_unsigned s) Hn Hs) as Hl.
  unfold v_andi, v_or, align15. rewrite (u_Z2bv n) by lia.
  rewrite (u_Z2bv (Z.lor n (bv_unsigned s))) by lia.
  change (bv_wrap 64 15) with 15%Z.
  pose proof (land15_range (Z.lor n (bv_unsigned s)) ltac:(lia)).
  apply u_Z2bv; lia.
Qed.

Lemma align15_n16 : forall n s, (0 <= n)%Z -> align15 n s = 0%Z -> (n mod 16 = 0)%Z.
Proof.
  intros n s Hn H. unfold align15 in H. pose proof (u64_range s).
  rewrite Z.land_lor_distr_l in H. apply Z.lor_eq_0_iff in H as [H _].
  change 15%Z with (Z.ones 4) in H. rewrite Z.land_ones in H by lia. exact H.
Qed.

Definition cbyte_ (c : word) : byte := Z_to_bv 8 (bv_unsigned c).
Definition cpat_ (c : word) : word := Z_to_bv 64 (bv_unsigned c * M8).

Lemma cpat_bytes : forall c : word, (bv_unsigned c < 256)%Z ->
  word_to_le_bytes 8 (cpat_ c) = repeat (cbyte_ c) 8.
Proof. intros c Hc. pose proof (u64_range c). apply rep8_bytes. lia. Qed.

Section IMEMSET.
  Variable segs : list Segment.
  Variable base : word.
  Variable mem0 : word -> option byte.
  Variables s c : word.
  Variable n : Z.
  Variable rom : word -> option byte.
  Hypothesis HCODE : code_at segs base 0 imemset_words.
  Hypothesis Hn : (0 <= n)%Z.
  Hypothesis Hnw : (bv_unsigned s + n < 2 ^ 64)%Z.
  Hypothesis Hok : store_ok segs mem0 s (Z.to_nat n) = true.

  Hypothesis HC256 : align15 n s = 0%Z -> n <> 0%Z -> (bv_unsigned c < 256)%Z.

  #[local] Abbreviation cbyte := (cbyte_ c).
  #[local] Abbreviation cpat := (cpat_ c).
  #[local] Abbreviation MS := (msetk mem0 s (cbyte_ c)).
  #[local] Abbreviation CL := (fun r => In r imemset_clob).

  Ltac get_code :=
    let HC := fresh "HC" in
    pose proof HCODE as HC; cbn [code_at imemset_words Z.add Pos.add Pos.succ] in HC;
    destruct HC as (C0 & C4 & C8 & C12 & C16 & C20 & C24 & C28 & C32 & C36 & C40 & C44 & C48 & C52 & C56 & C60 & C64 & C68 & C72 & C76 & C80 & C84 & C88 & C92 & _).

  Ltac msb F D kk :=
    chain_step; [reflexivity
      | eapply MmapSim.step_sb_at with (a := at_ s kk) (v := c) (b := cbyte);
        [exact F | reflexivity | exact D
        | gres; rwH; imm_norm; rewrite ?at_addi; first [reflexivity | f_equal; lia]
        | gres; rwH; reflexivity | reflexivity
        | apply (wr_s segs mem0 s n cbyte Hn Hnw Hok); cbn; lia ]
      | step_simpl];
    rewrite (msetk_extend1 mem0 s cbyte kk) by lia; vn.

  Ltac msd F D kk :=
    chain_step; [reflexivity
      | eapply step_sd_at with (a := at_ s kk) (v := cpat);
        [exact F | reflexivity | exact D
        | gres; rwH; imm_norm; rewrite ?at_addi; first [reflexivity | f_equal; lia]
        | gres; rwH; reflexivity
        | apply (wr_s segs mem0 s n cbyte Hn Hnw Hok); cbn; lia ]
      | step_simpl];
    rewrite (cpat_bytes c) by lia;
    rewrite (msetk_extend mem0 s cbyte kk 8) by lia; change (Z.of_nat 8) with 8%Z; zlit_at; vn.

  Lemma bl_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = c -> getr regs 13 = at_ s k -> getr regs 12 = at_ s n ->
    (0 <= k < n)%Z -> Z.of_nat i = (n - 1 - k)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 24) (MS k) rom) (mkst regs' ret (MS n) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    get_code. pose proof (u64_range s) as Hs.
    induction i as [|i IH]; intros regs ret k Hret H1 H11 H13 H12 Hk Hi.
    - eexists. split.
      + msb C24 D_64a10 k.
        an C28 D_64a14.
        ab_ft C32 D_64a18 ltac:(condz).
        an C36 D_64a1c.
        aret C92 D_64a54 ret.
        replace (k + 1)%Z with n by lia. apply mst_refl.
      + unfold imemset_clob. solve_regs_agree.
    - eapply (runs_trans segs _ (fun r => mkst r (at_ base 24) (MS (k + 1)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = c /\ getr r 13 = at_ s (k + 1)
                         /\ getr r 12 = at_ s n /\ regs_agree CL regs r)).
      + eexists. split.
        * msb C24 D_64a10 k.
          an C28 D_64a14.
          ab_tk C32 D_64a18 ltac:(condz).
          apply mst_refl.
        * post. unfold imemset_clob. solve_regs_agree.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & AG).
        destruct (IH r1 ret (k + 1)%Z Hret R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & AG2).
        exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
  Qed.

  Lemma al_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = cpat -> getr regs 13 = at_ s k -> getr regs 12 = at_ s n ->
    (0 <= k)%Z -> (k + 16 <= n)%Z -> (Z.of_nat i * 16 = n - k - 16)%Z ->
    (bv_unsigned c < 256)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 76) (MS k) rom) (mkst regs' ret (MS n) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    get_code. pose proof (u64_range s) as Hs. pose proof (u64_range c) as Hc.
    induction i as [|i IH]; intros regs ret k Hret H1 H11 H13 H12 Hk Hk16 Hi Hc256.
    - eexists. split.
      + msd C76 D_64a44 k.
        msd C80 D_64a48 (k + 8)%Z.
        an C84 D_64a4c.
        ab_ft C88 D_64a50 ltac:(condz).
        aret C92 D_64a54 ret.
        replace (k + 8 + 8)%Z with n by lia. apply mst_refl.
      + unfold imemset_clob. solve_regs_agree.
    - eapply (runs_trans segs _ (fun r => mkst r (at_ base 76) (MS (k + 16)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = cpat /\ getr r 13 = at_ s (k + 16)
                         /\ getr r 12 = at_ s n /\ regs_agree CL regs r)).
      + eexists. split.
        * msd C76 D_64a44 k.
          msd C80 D_64a48 (k + 8)%Z.
          an C84 D_64a4c.
          ab_tk C88 D_64a50 ltac:(condz).
          replace (k + 8 + 8)%Z with (k + 16)%Z by lia. apply mst_refl.
        * post. unfold imemset_clob. solve_regs_agree.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & AG).
        destruct (IH r1 ret (k + 16)%Z Hret R1 R11 R13 R12 ltac:(lia) ltac:(lia) ltac:(lia) Hc256) as (r2 & RUN & AG2).
        exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
  Qed.

  Theorem imemset_run : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = s -> getr regs 11 = c -> getr regs 12 = Z_to_bv 64 n ->
    exists regs',
      msteps segs (mkst regs (at_ base 0) mem0 rom)
                  (mkst regs' ret (wbytes mem0 s (repeat (cbyte_ c) (Z.to_nat n))) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    get_code. intros regs ret Hret H1 H10 H11 H12.
    pose proof (u64_range s) as Hs. pose proof (u64_range c) as Hc.
    pose proof (align15_range n s Hn) as HA.
    change (wbytes mem0 s (repeat (cbyte_ c) (Z.to_nat n))) with (MS n). change mem0 with (MS 0).

    eapply (runs_trans segs _ (fun r => mkst r (at_ base 8) (MS 0) rom)
             (fun r => getr r 1 = ret /\ getr r 10 = s /\ getr r 11 = c /\ getr r 12 = Z_to_bv 64 n
                       /\ getr r 13 = Z_to_bv 64 (align15 n s) /\ regs_agree CL regs r)).
    { eexists. split.
      - an C0 D_649f8.
        av C4 D_649fc (Z_to_bv 64 (align15 n s))
           ltac:(rewrite <- (u_align15 n s) by lia; symmetry; apply Z_to_bv_bv_unsigned).
        apply mst_refl.
      - post. unfold imemset_clob. solve_regs_agree. }
    cbv beta. intros r0 (R1 & R10 & R11 & R12 & R13 & AG0).
    destruct (Z.eq_dec (align15 n s) 0) as [HA0|HA0].
    -
      destruct (Z.eq_dec n 0) as [Hz|Hnz].
      + eexists. split.
        * ab_tk C8 D_64a00 ltac:(condz).
          ab_tk C40 D_64a20 ltac:(condz).
          aret C92 D_64a54 ret.
          rewrite Hz. apply mst_refl.
        * exact AG0.
      + pose proof (HC256 HA0 Hnz) as Hc256.
        pose proof (align15_n16 n s Hn HA0) as Hn16.
        eapply (runs_trans segs _ (fun r => mkst r (at_ base 76) (MS 0) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = cpat /\ getr r 13 = at_ s 0
                           /\ getr r 12 = at_ s n /\ regs_agree CL regs r)).
        * eexists. split.
          -- ab_tk C8 D_64a00 ltac:(condz).
             ab_ft C40 D_64a20 ltac:(condz).
             av C44 D_64a24 (at_ s n) ltac:(apply v_add_at; lia).
             av C48 D_64a28 (Z_to_bv 64 (bv_unsigned c * 2 ^ 8)) ltac:(apply v_slli_mul; lia).
             av_or C52 D_64a2c (Z_to_bv 64 (bv_unsigned c * 257))
               ltac:(rewrite v_or_shl by (unorm; lia); f_equal; lia).
             av C56 D_64a30 (Z_to_bv 64 (bv_unsigned c * 257 * 2 ^ 16))
               ltac:(rewrite v_slli_mul by lia; unorm; reflexivity).
             av_or C60 D_64a34 (Z_to_bv 64 (bv_unsigned c * 16843009))
               ltac:(rewrite v_or_shl by (unorm; lia); unorm; f_equal; lia).
             av C64 D_64a38 (Z_to_bv 64 (bv_unsigned c * 16843009 * 2 ^ 32))
               ltac:(rewrite v_slli_mul by lia; unorm; reflexivity).
             av_or C68 D_64a3c (cpat_ c)
               ltac:(rewrite v_or_shl by (unorm; lia); unfold cpat_, M8; unorm; f_equal; lia).
             an C72 D_64a40.
             apply mst_refl.
          -- post; rewrite ?at_0; try reflexivity. unfold imemset_clob. ra_chain.
        * cbv beta. intros r1 (S1 & S11 & S13 & S12 & AG1).
          assert (Hdiv : (n = 16 * (n / 16))%Z) by (pose proof (Z.div_mod n 16 ltac:(lia)); lia).
          assert (Hi : exists i : nat, (Z.of_nat i * 16 = n - 0 - 16)%Z) by (exists (Z.to_nat (n / 16 - 1)); lia).
          destruct Hi as (i & Hi).
          destruct (al_loop i r1 ret 0 Hret S1 S11 S13 S12 ltac:(lia) ltac:(lia) Hi Hc256) as (r2 & RUN & AG2).
          exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
    -
      destruct (Z.eq_dec n 0) as [Hz|Hnz].
      + eexists. split.
        * ab_ft C8 D_64a00 ltac:(condz).
          ab_tk C12 D_64a04 ltac:(condz).
          aret C92 D_64a54 ret.
          rewrite Hz. apply mst_refl.
        * exact AG0.
      + eapply (runs_trans segs _ (fun r => mkst r (at_ base 24) (MS 0) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = c /\ getr r 13 = at_ s 0
                           /\ getr r 12 = at_ s n /\ regs_agree CL regs r)).
        * eexists. split.
          -- ab_ft C8 D_64a00 ltac:(condz).
             ab_ft C12 D_64a04 ltac:(condz).
             av C16 D_64a08 (at_ s n) ltac:(apply v_add_at; lia).
             an C20 D_64a0c.
             apply mst_refl.
          -- post; rewrite ?at_0; try reflexivity. unfold imemset_clob. ra_chain.
        * cbv beta. intros r1 (S1 & S11 & S13 & S12 & AG1).
          destruct (bl_loop (Z.to_nat (n - 1)) r1 ret 0 Hret S1 S11 S13 S12 ltac:(lia) ltac:(lia)) as (r2 & RUN & AG2).
          exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
  Qed.
End IMEMSET.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.

Definition asan_imemset_entry : word := 0x682e4.

Lemma asan_imemset_code :
  code_at Tgt_compress_fuzzer_both.M.loaded_segments asan_imemset_entry 0 imemset_words.
Proof. ltac2:(KReplay.run1 (kr_t_AsanIMemsetB ()) [] "p%1p%2p%3g0000S10g000KS11g000eg001Gg001jg002HS12Q12Q12Q12Q12g002mO1O1S13O1O1O1O1S14O1S15O1S16g003RS17g004TS18g006KS19g007^S1:g009GS1;O2O2S1<g009eS1=Q15g00:GS1>O2S1?O3S1@g00;cS1AQ11Q16Q17Q18Q19Q1:g00<>S1BQ1;g00<[Q13O1S1CO2S1DO2O2S1EQ1=Q15g00=9S1FO2S1GO3S1HQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1DQ1CO2S1IO2O2S1JQ1=Q15g00>US1KO2S1LO3S1MQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1IQ1CO2S1NO2O2S1OQ1=Q15g00@1S1PO2S1QO3S1RQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1NQ1CO2S1SO2O2S1TQ1=Q15g00AMS1UO2S1VO3S1WQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1SQ1CO2S1XO2O2S1YQ1=Q15g00BiS1ZO2S1[O3S1\Q1AQ11Q16Q17Q18Q19Q1:Q1BQ1XQ1CO2S1]O2O2S1^Q1=Q15g00DES1_O2S1`O3S1aQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1]Q1CO2S1bO2O2S1cQ1=Q15g00EaS1dO2S1eO3S1fQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1bQ1CO2S1gO2O2S1hQ1=Q15g00G=S1iO2S1jO3S1kQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1gQ1CO2S1lO2O2S1mQ1=Q15g00HYS1nO2S1oO3S1pQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1lQ1CO2S1qO2O2S1rQ1=Q15g00J5S1sO2S1tO3S1uQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1qQ1CO2S1vO2O2S1wQ1=Q15g00KQS1xO2S1yO3S1zQ1AQ11Q16Q17Q18Q19Q1:Q1BQ1vQ1CO2S1{O2O2S1|Q1=Q15g00LmS1}O2S1~O3S20Q1AQ11Q16Q17Q18Q19Q1:Q1BQ1{Q1CO2S21O2O2S22Q1=Q15g00NIS23O2S24O3S25Q1AQ11Q16Q17Q18Q19Q1:Q1BQ21Q1CO2S26O2O2S27Q1=Q15g00OeS28O2S29O3S2:Q1AQ11Q16Q17Q18Q19Q1:Q1BQ26Q1CO2S2;O2O2S2<Q1=Q15g00QAS2=O2S2>O3S2?Q1AQ11Q16Q17Q18Q19Q1:Q1BQ2;Q1CO2S2@O2O2S2AQ1=Q15g00R]S2BO2S2CO3S2DQ1AQ11Q16Q17Q18Q19Q1:Q1BQ2@Q1CO2S2EO2O2S2FQ1=Q15g00T9S2GO2S2HO3S2IQ1AQ11Q16Q17Q18Q19Q1:Q1BQ2EQ1CO2S2JO2O2S2KQ1=Q15g00UUS2LO2S2MO3S2NQ1AQ11Q16Q17Q18Q19Q1:Q1BQ2JQ1CO2S2OO2O2S2PQ1=Q15g00W1S2QO2S2RO3S2SQ1AQ11Q16Q17Q18Q19Q1:Q1BQ2OQ1CO2S2TO2O2S2UQ1=Q15g00XMS2VO2S2WO3S2XQ1AQ11Q16Q17Q18Q19Q1:Q1BQ2TQ1CO2S2YO2O2S2ZQ1=Q15g00YiS2[O2S2\O3S2]Q1AQ11Q16Q17Q18Q19Q1:Q1BQ2YQ1CO2S2^O2O2S2_Q1=Q15g00[ES2`O2S2aO3S2bQ1AQ11Q16Q17Q18Q19Q1:Q1BQ2^Q1CO2O2O2S2cQ1=Q15g00\aS2dO2S2eO3S2fg00^=S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2g00^YS2~Q1@g00_AS30Q16Q16Q11Q16O1S31g00_YQ15g00`6Q14O1O2S32Q1<Q1?O6S33g00`^g00a8S34g00aXS35O2S36Q11Q34g00b8S37Q1@Q33O2Q35O3dO3Q10Q1HQ2}Q2~Q1HQ30Q16Q16Q31Q32Q1EQ1GO6S38Q36Q11Q34Q37Q1HQ38O2Q35O3dO3Q10Q1MQ2|Q2~Q1MQ30Q16Q16Q31Q32Q1JQ1LO6S39Q36Q11Q34Q37Q1MQ39O2Q35O3dO3Q10Q1RQ2{Q2~Q1RQ30Q16Q16Q31Q32Q1OQ1QO6S3:Q36Q11Q34Q37Q1RQ3:O2Q35O3dO3Q10Q1WQ2zQ2~Q1WQ30Q16Q16Q31Q32Q1TQ1VO6S3;Q36Q11Q34Q37Q1WQ3;O2Q35O3dO3Q10Q1\Q2yQ2~Q1\Q30Q16Q16Q31Q32Q1YQ1[O6S3<Q36Q11Q34Q37Q1\Q3<O2Q35O3dO3Q10Q1aQ2xQ2~Q1aQ30Q16Q16Q31Q32Q1^Q1`O6S3=Q36Q11Q34Q37Q1aQ3=O2Q35O3dO3Q10Q1fQ2wQ2~Q1fQ30Q16Q16Q31Q32Q1cQ1eO6S3>Q36Q11Q34Q37Q1fQ3>O2Q35O3dO3Q10Q1kQ2vQ2~Q1kQ30Q16Q16Q31Q32Q1hQ1jO6S3?Q36Q11Q34Q37Q1kQ3?O2Q35O3dO3Q10Q1pQ2uQ2~Q1pQ30Q16Q16Q31Q32Q1mQ1oO6S3@Q36Q11Q34Q37Q1pQ3@O2Q35O3dO3Q10Q1uQ2tQ2~Q1uQ30Q16Q16Q31Q32Q1rQ1tO6S3AQ36Q11Q34Q37Q1uQ3AO2Q35O3dO3Q10Q1zQ2sQ2~Q1zQ30Q16Q16Q31Q32Q1wQ1yO6S3BQ36Q11Q34Q37Q1zQ3BO2Q35O3dO3Q10Q20Q2rQ2~Q20Q30Q16Q16Q31Q32Q1|Q1~O6S3CQ36Q11Q34Q37Q20Q3CO2Q35O3dO3Q10Q25Q2qQ2~Q25Q30Q16Q16Q31Q32Q22Q24O6S3DQ36Q11Q34Q37Q25Q3DO2Q35O3dO3Q10Q2:Q2pQ2~Q2:Q30Q16Q16Q31Q32Q27Q29O6S3EQ36Q11Q34Q37Q2:Q3EO2Q35O3dO3Q10Q2?Q2oQ2~Q2?Q30Q16Q16Q31Q32Q2<Q2>O6S3FQ36Q11Q34Q37Q2?Q3FO2Q35O3dO3Q10Q2DQ2nQ2~Q2DQ30Q16Q16Q31Q32Q2AQ2CO6S3GQ36Q11Q34Q37Q2DQ3GO2Q35O3dO3Q10Q2IQ2mQ2~Q2IQ30Q16Q16Q31Q32Q2FQ2HO6S3HQ36Q11Q34Q37Q2IQ3HO2Q35O3dO3Q10Q2NQ2lQ2~Q2NQ30Q16Q16Q31Q32Q2KQ2MO6S3IQ36Q11Q34Q37Q2NQ3IO2Q35O3dO3Q10Q2SQ2kQ2~Q2SQ30Q16Q16Q31Q32Q2PQ2RO6S3JQ36Q11Q34Q37Q2SQ3JO2Q35O3dO3Q10Q2XQ2jQ2~Q2XQ30Q16Q16Q31Q32Q2UQ2WO6S3KQ36Q11Q34Q37Q2XQ3KO2Q35O3dO3Q10Q2]Q2iQ2~Q2]Q30Q16Q16Q31Q32Q2ZQ2\O6S3LQ36Q11Q34Q37Q2]Q3LO2Q35O3dO3Q10Q2bQ2hQ2~Q2bQ30Q16Q16Q31Q32Q2_Q2aO6S3MQ36Q11Q34Q37Q2bQ3MO2Q35O3dO3Q10Q2fQ2gQ2~Q2fQ30Q16Q16Q31Q32Q2cQ2eO6S3NQ36Q11Q34Q37Q2fQ3NO2Q35O3dO3g00bVO4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4g00c2S3OQ18Q1:Q1;g00dKS3PQ15Q1>Q3PQ15Q1FQ3PQ15Q1KQ3PQ15Q1PQ3PQ15Q1UQ3PQ15Q1ZQ3PQ15Q1_Q3PQ15Q1dQ3PQ15Q1iQ3PQ15Q1nQ3PQ15Q1sQ3PQ15Q1xQ3PQ15Q1}Q3PQ15Q23Q3PQ15Q28Q3PQ15Q2=Q3PQ15Q2BQ3PQ15Q2GQ3PQ15Q2LQ3PQ15Q2QQ3PQ15Q2VQ3PQ15Q2[Q3PQ15Q2`Q3PQ15Q2dg00dkQ15O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O4eQ3OQ18Q1:Q1;g00eKO4eo").
Qed.

Theorem asan_imemset : forall mem0 (s c : word) n rom regs (ret : word),
  (0 <= n)%Z -> (bv_unsigned s + n < 2 ^ 64)%Z ->
  store_ok Tgt_compress_fuzzer_both.M.loaded_segments mem0 s (Z.to_nat n) = true ->
  (align15 n s = 0%Z -> n <> 0%Z -> (bv_unsigned c < 256)%Z) ->
  ret_ok ret -> getr regs 1 = ret ->
  getr regs 10 = s -> getr regs 11 = c -> getr regs 12 = Z_to_bv 64 n ->
  exists regs',
    msteps Tgt_compress_fuzzer_both.M.loaded_segments
           (mkst regs asan_imemset_entry mem0 rom)
           (mkst regs' ret (wbytes mem0 s (repeat (Z_to_bv 8 (bv_unsigned c)) (Z.to_nat n))) rom)
    /\ regs_agree (fun r => In r imemset_clob) regs regs'.
Proof.
  intros mem0 s c n rom regs ret Hn Hnw Hok HC256.
  rewrite <- (at_0 asan_imemset_entry).
  apply (imemset_run _ _ mem0 s c n rom asan_imemset_code Hn Hnw Hok HC256).
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
