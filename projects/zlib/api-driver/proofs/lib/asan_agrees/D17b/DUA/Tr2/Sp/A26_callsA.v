(*                      (          , row A_A26; api r2         , ASan pin         , lps         ): the r2 TWIN of the 11-15
   ASan text D17b/DUA/Sp/A26_callsA.v (       ; relabel e5, replay count 0), same names: arm 26's twenty checksum calls,
   from adler32(0, NULL, 0)'s entry (a26A_s2b's end, ra target_run+0x27fc) to the first note's entry (ra target_run+0x29b0).
   r2 vs 11-15: the calls are the site record sites/asan/CkCallA_r2.ck_callA_r2 (one Section hypothesis CKA; the 11-15
   text called the AU21e CkA library, FREE in             ); the results go to the frame words 176, 168, 160, 152, 248,
   144, 128, 136, 112, 120 (11-15: 240, 224, 160 .. 112); sc_in is read through s2 = [S1 + 488] (+ 4); the staged
   bytes are a list byte (CkCallA_r2's form; the models over their bv_unsigned values, as the plain twin).
   The code (          asan/dis/target_run.dis):
     +0x27fc ld s2,488(s1) ; ld a1,4(s2) ; sext.w s4,s5 ; mv a2,s4 ; jal adler32       (2: adler32(1, sc_in, n))
     +0x2810 sd a0,176(s1) ; li a0..a2,0 ; jal adler32_z                                (3: NULL)
     +0x2824 ld a1,4(s2) ; mv a2,s5 ; jal adler32_z                                     (4: adler32_z(1, sc_in, n))
     +0x2830 sd a0,168(s1) ; li .. ; jal crc32 ; +0x2844 ld ; mv a2,s4 ; jal crc32         (5, 6)
     +0x2850 sd a0,160(s1) ; li .. ; jal crc32_z ; +0x2864 ld ; mv a2,s5 ; jal crc32_z     (7, 8)
     +0x2870 sd a0,152(s1) ; li .. ; jal adler32 ; +0x2884 ld ; mv a2,s3 ; jal adler32     (9, 10: (sc_in, cut))
     +0x2890 sd a0,248(s1) ; li .. ; jal adler32                                         (11)
     +0x28a4 ld a1 ; mv a2,s5 ; sd s5,144(s1) ; sub s5,s5,s3 ; add a1,a1,s3 ; subw s8,a2,s3 ; sd s3,128(s1) ;
             mv a2,s8 ; jal adler32                                                     (12: (sc_in + cut, n - cut))
     +0x28c8 mv s6,a0 ; sd a0,136(s1) ; li .. ; jal crc32 ; +0x28e0 ld ; mv a2,s3 ; jal crc32  (13, 14)
     +0x28ec mv s4,a0 ; li .. ; jal crc32 ; +0x2900 ld ; add a1,a1,s3 ; mv a2,s8 ; jal crc32  (15, 16)
     +0x2910 mv s8,a0 ; ld a0,248(s1) ; mv a1,s6 ; mv a2,s5 ; jal adler32_combine         (17)
     +0x2924 mv s6,a0 ; sd s4,112(s1) ; mv a0,s4 ; mv a1,s8 ; mv a2,s5 ; jal crc32_combine  (18)
     +0x293c mv s3,a0 ; mv a0,s5 ; jal crc32_combine_gen                                (19)
     +0x2948 mv a2,a0 ; sd a0,120(s1) ; mv a0,s4 ; mv a1,s8 ; jal crc32_combine_op       (20)
     +0x295c mv s5,a0 ; the agree word (ld 176, 168, 152, 160 ; xor / or ; seqz a6) ; a1 = .str.73 ; a0 = V ;
             a2 = [S1 + 144] ; a3 = [S1 + 128] ; jal dsl_note                            (ra +0x29b0)
   Symbol plus offset only.
   EDITION 2 (         ,                  ; ed. 1         ): the Section hypothesis RFR is `rng RNG S1 672` (ed. 1: 704,
   which the contract's footprint does not give: fpA's stack clause ends at al_top >= ac_sp F - 32). Proofs unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require Import CkCallA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A26_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: StepF's footprint zstep / call *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.

Lemma swrap32_idC : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof. exact a26_swrap32_id. Qed.

(** bytes lists of [bv_unsigned] are [bytes] (the plain twin's PA_a26 lemma, same name;    ) *)
Lemma bytes_map_unsigned : forall (l : list byte), bytes (map bv_unsigned l).
Proof. intros l. unfold bytes. apply Forall_map. apply Forall_forall. intros b _. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. Qed.

(** the agree word as the stepper renders it (the 11-15 text's two lemmas, same names) *)
Lemma agree_wordA : forall a c ac cc cg : Z,
  0 <= a < 2^64 -> 0 <= c < 2^64 -> 0 <= ac < 2^64 -> 0 <= cc < 2^64 -> 0 <= cg < 2^64 ->
  Z.b2z (Z.lor (Z.lor (Z.lor (Z.lxor a a) (Z.lxor c c)) (Z.lxor a (Z.land ac 18446744073709551615)))
               (Z.lor (Z.lxor c (Z.land cc 18446744073709551615)) (Z.lxor c (Z.land cg 18446744073709551615))) <? 1)
  = if (a =? ac) && (c =? cc) && (c =? cg) then 1 else 0.
Proof.
  intros a c ac cc cg Ha Hc Hac Hcc Hcg.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite !(Z.mod_small _ (2^64)) by lia.
  rewrite !Z.lxor_nilpotent, !Z.lor_0_l.
  set (x := Z.lor (Z.lxor a ac) (Z.lor (Z.lxor c cc) (Z.lxor c cg))).
  assert (NN : 0 <= x) by (subst x; repeat (apply Z.lor_nonneg; split); apply Z.lxor_nonneg; lia).
  assert (IFF : x = 0 <-> (a = ac /\ c = cc /\ c = cg))
    by (subst x; rewrite !Z.lor_eq_0_iff, !Z.lxor_eq_0_iff; tauto).
  destruct (Z.eqb_spec a ac) as [E1|N1]; destruct (Z.eqb_spec c cc) as [E2|N2];
    destruct (Z.eqb_spec c cg) as [E3|N3]; cbn [andb].
  1: { assert (x = 0) by (apply IFF; tauto). rewrite (proj2 (Z.ltb_lt x 1)) by lia. reflexivity. }
  all: rewrite (proj2 (Z.ltb_ge x 1)); [reflexivity|]; enough (x <> 0) by lia; intros E; apply IFF in E; tauto.
Qed.
Lemma agree_wordN : forall a c ac cc cg : Z,
  0 <= a < 2^64 -> 0 <= c < 2^64 -> 0 <= ac < 2^64 -> 0 <= cc < 2^64 -> 0 <= cg < 2^64 ->
  Z.b2z (Z.lor (Z.lor (Z.lor (Z.lxor a a) (Z.lxor c c)) (Z.lxor a (ac mod 18446744073709551616)))
               (Z.lor (Z.lxor c (cc mod 18446744073709551616)) (Z.lxor c (cg mod 18446744073709551616))) <? 1)
  = if (a =? ac) && (c =? cc) && (c =? cg) then 1 else 0.
Proof.
  intros a c ac cc cg Ha Hc Hac Hcc Hcg.
  rewrite !(Z.mod_small _ 18446744073709551616) by lia.
  rewrite <- (agree_wordA a c ac cc cg Ha Hc Hac Hcc Hcg).
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite !(Z.mod_small _ (2^64)) by lia. reflexivity.
Qed.

(** the crc combines answer a 32-bit value (the agree word's bounds) *)
Lemma crc32_combine_op_range26 : forall a b op, 0 <= crc32_combine_op a b op < 2 ^ 32.
Proof.
  intros a b op. unfold crc32_combine_op. destruct (op =? 0); [lia|].
  assert (LM : forall x, 0 <= Z.land x M32 < 2 ^ 32).
  { intros x. replace M32 with (Z.ones 32) by reflexivity. rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  apply lxor_bound32; [apply multmodp_range; apply LM| apply LM].
Qed.
Lemma crc32_combine_range26 : forall a b len2, 0 <= crc32_combine a b len2 < 2 ^ 32.
Proof. intros. unfold crc32_combine, crc32_combine64. apply crc32_combine_op_range26. Qed.

Section Calls26N.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Hypothesis CKA : ck_callA_r2.

  (** the leaves with the RESULT as a variable (the plain twin's evtRP wrappers): a combine model must never stand
      unfolded next to the machine state *)
  Lemma crc32_combine_evtAR : forall (RNG : footprint) (res : Z) (ra : word) (usp crc1 crc2 len2 lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine crc1 crc2 len2 ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> HIGHMEM_LO <= lo ->
    lo + 16 <= usp -> shbase_ok psegs m -> ck_tabsA m -> ck_rngA RNG lo usp ->
    evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 16 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_CRC32_COMBINE) fc None m (seg_rom psegs)).
  Proof. intros until t6. intros ->. apply (cka_crc32_combine CKA). Qed.

  Lemma crc32_combine_gen_evtAR : forall (RNG : footprint) (res : Z) (ra : word) (usp len2 lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine_gen len2 ->
    0 <= len2 < 2 ^ 63 ->
    mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> HIGHMEM_LO <= lo ->
    lo + 16 <= usp -> shbase_ok psegs m -> ck_tabsA m -> ck_rngA RNG lo usp ->
    evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 16 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_CRC32_COMBINE_GEN) fc None m (seg_rom psegs)).
  Proof. intros until t6. intros ->. apply (cka_crc32_combine_gen CKA). Qed.

  Lemma crc32_combine_op_evtAR : forall (RNG : footprint) (res : Z) (ra : word) (usp crc1 crc2 op lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    res = crc32_combine_op crc1 crc2 op ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrA.img_hi <= lo -> lo <= usp ->
    evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
        (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_CRC32_COMBINE_OP) fc None m (seg_rom psegs)).
  Proof. intros until t6. intros ->. apply (cka_crc32_combine_op CKA). Qed.

  Variables (RNG : footprint) (lo S1 DI vA n cut : Z) (staged : list byte).
  Hypothesis LEN : Z.of_nat (length staged) = n.
  Hypothesis LO : AddrA.img_hi <= lo.
  Hypothesis LOH : HIGHMEM_LO <= lo.         (** CkCallA_r2 rev 3 (   ): the callees' frames lie above the shadow *)
  Hypothesis LOSP : lo + 160 <= S1.
  Hypothesis SPHI : S1 + 704 <= 2^47.
  Hypothesis DI1 : 1 <= DI.
  Hypothesis DIL : DI + 8192 <= lo.         (** the sc_in block is a heap block below the stack (11-15's DIL) *)
  Hypothesis NB : n <= 8192.
  Hypothesis CUT : 0 <= cut <= n.
  Hypothesis CR : ck_rngA RNG lo S1.
  (* ed. 2 (      ): the frame's footprint below its last 32 bytes, as the contract gives it (fpA's stack clause ends
     at al_top >= ac_sp F - 32; arm_endRA's `rng RNG' (ac_s1 F) (A_TRF_SIZE - 32)`); ed. 1 asked 704 *)
  Hypothesis RFR : rng RNG S1 672.
  Hypothesis RSC : rng RNG AddrA.d_sc_in 8.
  Hypothesis RBUF : rng RNG DI 8192.
  Hypothesis RBSH : rng RNG (shadow_of DI) (Z.of_nat (nshz DI 8192)).
  Hypothesis AST : amem_rng lo (S1 + 704 - lo).   (** the stack from the floor through the frame: client memory *)
  Hypothesis ADI : amem_rng DI 8192.

  Local Notation W26 := [(lo, S1); (S1 + 112, S1 + 184); (S1 + 248, S1 + 256)].
  #[local] Notation inb := (map bv_unsigned staged).

  (** the values the calls compute (cks models over the staged bytes; the 11-15 names) *)
  Definition vA26_a  : Z := adler32_z_model 1 inb.
  Definition vA26_c  : Z := crc32_z_model DI 0 inb.
  Definition vA26_a1 : Z := adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged)).
  Definition vA26_a2 : Z := adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged)).
  Definition vA26_c1 : Z := crc32_z_model DI 0 (map bv_unsigned (firstn (Z.to_nat cut) staged)).
  Definition vA26_c2 : Z := crc32_z_model (DI + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) staged)).
  Definition vA26_ac : Z := adler32_combine_model vA26_a1 vA26_a2 (n - cut).

  Lemma vA26_ranges : 0 <= vA26_a < 2^32 /\ 0 <= vA26_c < 2^32 /\ 0 <= vA26_a1 < 2^32 /\ 0 <= vA26_a2 < 2^32
    /\ 0 <= vA26_c1 < 2^32 /\ 0 <= vA26_c2 < 2^32 /\ 0 <= crc32_combine_gen (n - cut) < 2^32
    /\ crc32_combine_gen (n - cut) mod 2^32 <> 0.
  Proof.
    unfold vA26_a, vA26_c, vA26_a1, vA26_a2, vA26_c1, vA26_c2, crc32_combine_gen, crc32_combine_gen64.
    try replace (n - cut <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    pose proof (bytes_map_unsigned staged) as B.
    pose proof (bytes_map_unsigned (firstn (Z.to_nat cut) staged)) as B1. pose proof (bytes_map_unsigned (skipn (Z.to_nat cut) staged)) as B2.
    repeat split; try (apply adler32_z_model_range; assumption); try (apply crc32_z_model_range; assumption); try apply x2nmodp_range_any.
    apply x2nmodp_nz_mod; [lia|]. change (2 ^ (32 - 3)) with 536870912. lia.
  Qed.

  (** the stack and the frame words are client memory: a shadow byte is never in W26 *)
  Lemma shadow_out_W26 : forall x, (0 <= x < SHB \/ HIGHMEM_LO <= x < 2^47) -> outside W26 (shadow_of x).
  Proof.
    intros x Hx. unfold shadow_of, amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    cbn [outside]. Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** the call premises that read the memory, at a later memory from the ones at [m0] *)
  Lemma ck_mem_at : forall (m0 m : mem), munch W26 m0 m ->
    shbase_ok psegs m0 -> ck_tabsA m0 -> shz0 psegs m0 DI 8192 -> bytes_at psegs m0 DI staged ->
    shbase_ok psegs m /\ ck_tabsA m /\ shz0 psegs m DI 8192 /\ bytes_at psegs m DI staged.
  Proof.
    intros m0 m MU (G1 & G2) (T1 & T2 & T3) S0 B0.
    unfold A_SHGOT, A_SHVAR in *.
    (* seven goals: the two shadow-base cells, the three tables' shadow, the block's shadow, the staged bytes *)
    split; [split| split; [split; [| split]| split]].
    - eapply rw_cells_munch; [exact G1| exact MU|]. intros x Hx. cbn in Hx. unfold A_SHGOT, A_SHVAR in Hx.
      cbn [outside]. repeat split; try exact I; lia.
    - eapply rw_cells_munch; [exact G2| exact MU|]. intros x Hx. cbn in Hx. unfold A_SHGOT, A_SHVAR in Hx.
      cbn [outside]. repeat split; try exact I; lia.
    - unfold shz0, u8ro in *. eapply bytes_at_munch; [exact T1| exact MU|]. intros i Hi. rewrite repeat_length in Hi.
      unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      cbn [outside]. Z.div_mod_to_equations. repeat split; try exact I; lia.
    - unfold shz0, u8ro in *. eapply bytes_at_munch; [exact T2| exact MU|]. intros i Hi. rewrite repeat_length in Hi.
      unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      cbn [outside]. Z.div_mod_to_equations. repeat split; try exact I; lia.
    - unfold shz0, u8ro in *. eapply bytes_at_munch; [exact T3| exact MU|]. intros i Hi. rewrite repeat_length in Hi.
      unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      cbn [outside]. Z.div_mod_to_equations. repeat split; try exact I; lia.
    - unfold shz0, u8ro in *. eapply bytes_at_munch; [exact S0| exact MU|]. intros i Hi. rewrite repeat_length in Hi.
      (* every shadow address of a client range lies below HIGHMEM_LO <= lo (LOH) *)
      clear AST. unfold shadow_of, nshz, SHB, HIGHMEM_LO, amem_rng in *. rewrite !Z.shiftr_div_pow2 in * by lia.
      change (2 ^ 3) with 8 in *. cbn [outside]. Z.div_mod_to_equations. repeat split; try exact I; lia.
    - eapply bytes_at_munch; [exact B0| exact MU|]. intros i Hi. cbn [outside]. repeat split; try exact I; lia.
  Qed.

  (** a sub-buffer's shadow and footprint, from the whole 8192-byte block's zero shadow *)
  Lemma ck_sh_sub : forall (m : mem) a len, DI <= a -> 0 <= len -> a + len <= DI + 8192 ->
    shz0 psegs m DI 8192 -> ck_shA RNG m a len.
  Proof.
    intros m a len Ha Hl0 Hl S0. split; [eapply rng_sub; [exact RBUF| lia| lia]|]. intros L1. split.
    - apply shz0_shz; [lia| lia|].
      apply (shz0_sub psegs m DI 8192 a len); [lia| lia| lia| lia| unfold amem_rng, SHB in ADI; lia| exact S0].
    - eapply rng_sub; [exact RBSH| |].
      + unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
      + unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (D1 : DI / 8 <= a / 8) by (apply Z.div_le_mono; lia).
        assert (D2 : (a + len - 1) / 8 <= (DI + 8192 - 1) / 8) by (apply Z.div_le_mono; lia).
        assert (D3 : a / 8 <= (a + len - 1) / 8) by (apply Z.div_le_mono; lia).
        rewrite !Z2Nat.id by lia. lia.
  Qed.

  (* the premises of a checksum call: facts of the context, bounds, the return word, the footprint *)
  (* by the goal's shape: never on a machine goal (vm_compute there evaluates the image: a25 ran 28 min), vm_compute
     only on the return word *)
  Local Ltac ckpA :=
    lazymatch goal with
    | |- evtF _ _ _ _ => fail "ckpA: a machine goal"
    | |- Z_to_bv 64 (jalr_tgtZ _ 0) = _ => vm_compute; reflexivity
    | |- _ => first [ assumption
                    | exact CR
                    | exact (proj1 CR)
                    | lia
                    | (intros; lia)
                    | (apply Z.mod_small; lia) ]
    end.

  (** the twenty calls: from adler32(0, NULL, 0)'s entry (a26A_s2b's end) to the first note's entry *)
  Lemma calls26A : forall (Q : machine_state -> Prop) (m : mem)
      (w112 w120 w128 w136 w144 w152 w160 w168 w176 w248 : word)
      (x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo S1 ->
    shbase_ok psegs m -> ck_tabsA m -> shz0 psegs m DI 8192 -> bytes_at psegs m DI staged ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] ->
    rw_cells psegs m (S1 + 488) [C8 (wz A26_P514)] ->
    rw_cells psegs m (S1 + 112) [C8 w112; C8 w120; C8 w128; C8 w136; C8 w144; C8 w152; C8 w160; C8 w168; C8 w176] ->
    rw_cells psegs m (S1 + 248) [C8 w248] ->
    (forall (m' : mem) (y5 y6 y7 y17 y28 y29 y30 y31 : word) (vcc vgen vcg : Z),
       vcc = crc32_combine vA26_c1 vA26_c2 (n - cut) -> vgen = crc32_combine_gen (n - cut) ->
       vcg = crc32_combine_op vA26_c1 vA26_c2 vgen ->
       mem_inv psegs m' -> stk psegs m' lo S1 -> munch W26 m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S1 + 112)
         [C8 (wz vA26_c1); C8 (wz vgen); C8 (wz cut); C8 (wz vA26_a2); C8 (wz n); C8 (wz vA26_c); C8 (wz vA26_c);
          C8 (wz vA26_a); C8 (wz vA26_a)] ->
       rw_cells psegs m' (S1 + 248) [C8 (wz vA26_a1)] ->
       evtF psegs RNG Q
         (MS (mkR (wz A26_RET_N1) (wz S1) x3 x4 y5 y6 y7 x8 (wz S1) (wz vA) (wz A_FMT73) (wz n) (wz cut)
                  (wz vA26_a) (wz vA26_c) (wz (if (vA26_a =? vA26_ac) && (vA26_c =? vcc) && (vA26_c =? vcg) then 1 else 0))
                  y17 (wz vA26_a) (wz vcc) (wz vA26_c) (wz vcg) (wz vA26_ac) x23 (wz vA26_c2) x25 (wz vA) x27
                  y28 y29 y30 y31)
             F (wz AddrA.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (wz A26_RET_C1) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18
               (wz cut) x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          F (wz AddrA.f_adler32) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST SB0 TB0 SH00 BY0 SC C488 FR112 FR248 K.
    unfold A26_RET_C1, A26_RET_N1, A26_P514, A_FMT73 in *.
    pose proof vA26_ranges as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rg & Gnz).
    assert (L1 : Z.of_nat (length (firstn (Z.to_nat cut) staged)) = cut) by (rewrite length_firstn; lia).
    assert (L2 : Z.of_nat (length (skipn (Z.to_nat cut) staged)) = n - cut) by (rewrite length_skipn; lia).
    assert (BYS : forall mx, bytes_at psegs mx DI staged ->
              bytes_at psegs mx DI (firstn (Z.to_nat cut) staged) /\ bytes_at psegs mx (DI + cut) (skipn (Z.to_nat cut) staged)).
    { intros mx B. rewrite <- (firstn_skipn (Z.to_nat cut) staged) in B. apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B1 B2].
      rewrite length_firstn in B2. replace (Z.of_nat (Nat.min (Z.to_nat cut) (length staged))) with cut in B2 by lia.
      split; [exact B1| exact B2]. }
    (* the entry memory's facts, under a unit binder so that no transport touches them (ck_mem_at carries them) *)
    assert (M0 : forall _ : unit, shbase_ok psegs m /\ ck_tabsA m /\ shz0 psegs m DI 8192 /\ bytes_at psegs m DI staged)
      by (intros _; split; [exact SB0| split; [exact TB0| split; [exact SH00| exact BY0]]]).
    clear SB0 TB0 SH00 BY0.
    pose proof (munch_refl W26 m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* 1: adler32(0, NULL, 0) *)
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0).
    destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    call (cka_adler32_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x27fc))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY.
    (* ld s2,488(s1) ; ld a1,4(s2) ; sext.w s4,s5 ; mv a2,s4 ; jal adler32 *)
    zstep. zstep. zstep. rewrite ?Z.add_0_r, ?(swrap32_idC n) by lia. zstep. zstep.
    (* 2: adler32(1, sc_in, n) *)
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    pose proof (ck_sh_sub _ DI n ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_adler32 CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2810))) S1 1 DI n n lo staged); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY CS. fold vA26_a.
    (* sd a0,176(s1) ; li a0,0 ; li a1,0 ; li a2,0 ; jal adler32_z ; 3: NULL *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    call (cka_adler32_z_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2824))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY.
    (* ld a1,4(s2) ; mv a2,s5 ; jal adler32_z ; 4: adler32_z(1, sc_in, n) *)
    zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    pose proof (ck_sh_sub _ DI n ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_adler32_z CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2830))) S1 1 DI n lo staged); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY CS. fold vA26_a.
    (* sd a0,168(s1) ; li .. ; jal crc32 ; 5: NULL *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    call (cka_crc32_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2844))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY.
    (* ld a1,4(s2) ; mv a2,s4 ; jal crc32 ; 6: crc32(0, sc_in, n) *)
    zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    pose proof (ck_sh_sub _ DI n ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_crc32 CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2850))) S1 0 DI n n lo staged); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY CS. fold vA26_c.
    (* sd a0,160(s1) ; li .. ; jal crc32_z ; 7: NULL *)
    zstep. zstep. zstep. zstep. zstep.
    call (cka_crc32_z_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2864))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI.
    (* ld a1,4(s2) ; mv a2,s5 ; jal crc32_z ; 8: crc32_z(0, sc_in, n) *)
    zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    pose proof (ck_sh_sub _ DI n ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_crc32_z CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2870))) S1 0 DI n lo staged); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY CS. fold vA26_c.
    (* sd a0,152(s1) ; li .. ; jal adler32 ; 9: NULL *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    call (cka_adler32_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2884))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY.
    (* ld a1,4(s2) ; mv a2,s3 ; jal adler32 ; 10: adler32(1, sc_in, cut) *)
    zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0. destruct (BYS _ BY) as (BYa & BYb).
    pose proof (ck_sh_sub _ DI cut ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_adler32 CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2890))) S1 1 DI cut cut lo (firstn (Z.to_nat cut) staged)); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY BYa BYb CS. fold vA26_a1.
    (* sd a0,248(s1) ; li .. ; jal adler32 ; 11: NULL *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    call (cka_adler32_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x28a4))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY.
    (* ld a1,4(s2) ; mv a2,s5 ; sd s5,144(s1) ; sub s5,s5,s3 ; add a1,a1,s3 ; subw s8,a2,s3 ; sd s3,128(s1) ; mv a2,s8 ;
       jal adler32 ; 12: adler32(1, sc_in + cut, n - cut) *)
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite ?(swrap32_idC (n - cut)) by lia. zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0. destruct (BYS _ BY) as (BYa & BYb).
    pose proof (ck_sh_sub _ (DI + cut) (n - cut) ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_adler32 CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x28c8))) S1 1 (DI + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged)); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY BYa BYb CS. fold vA26_a2.
    (* mv s6,a0 ; sd a0,136(s1) ; li .. ; jal crc32 ; 13: NULL *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    call (cka_crc32_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x28e0))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI.
    (* ld a1,4(s2) ; mv a2,s3 ; jal crc32 ; 14: crc32(0, sc_in, cut) *)
    zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0. destruct (BYS _ BY) as (BYa & BYb).
    pose proof (ck_sh_sub _ DI cut ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_crc32 CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x28ec))) S1 0 DI cut cut lo (firstn (Z.to_nat cut) staged)); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY BYa BYb CS. fold vA26_c1.
    (* mv s4,a0 ; li .. ; jal crc32 ; 15: NULL *)
    zstep. zstep. zstep. zstep. zstep.
    call (cka_crc32_null CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2900))) S1 lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI.
    (* ld a1,4(s2) ; add a1,a1,s3 ; mv a2,s8 ; jal crc32 ; 16: crc32(0, sc_in + cut, n - cut) *)
    zstep. zstep. zstep. zstep.
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0. destruct (BYS _ BY) as (BYa & BYb).
    pose proof (ck_sh_sub _ (DI + cut) (n - cut) ltac:(lia) ltac:(lia) ltac:(lia) SH0) as CS.
    call (cka_crc32 CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2910))) S1 0 (DI + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged)); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY BYa BYb CS. fold vA26_c2.
    (* mv s8,a0 ; ld a0,248(s1) ; mv a1,s6 ; mv a2,s5 ; jal adler32_combine ; 17 *)
    zstep. zstep. zstep. zstep. zstep.
    call (cka_adler32_combine CKA RNG F fc (wz (addr! (AddrA.f_target_run + 0x2924))) S1 vA26_a1 vA26_a2 (n - cut) lo); [ckpA .. |].
    clear POST. rename MI0 into MI. fold vA26_ac.
    (* mv s6,a0 ; sd s4,112(s1) ; mv a0,s4 ; mv a1,s8 ; mv a2,s5 ; jal crc32_combine ; 18: the model stays FOLDED *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine vA26_c1 vA26_c2 (n - cut)) as [vcc Ecc] by (eexists; reflexivity).
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    call (crc32_combine_evtAR RNG vcc (wz (addr! (AddrA.f_target_run + 0x293c))) S1 vA26_c1 vA26_c2 (n - cut) lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY.   (* a 16-byte frame on ASan: the stack fact is the post's *)
    (* mv s3,a0 ; mv a0,s5 ; jal crc32_combine_gen ; 19 *)
    zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_gen (n - cut)) as [vgen Egen] by (eexists; reflexivity).
    assert (RG : 0 <= vgen < 2^32 /\ vgen mod 2^32 <> 0) by (rewrite Egen; split; [exact Rg| exact Gnz]).
    destruct (M0 tt) as (SB0 & TB0 & SH00 & BY0). destruct (ck_mem_at _ _ MU SB0 TB0 SH00 BY0) as (SB & TB & SH0 & BY). clear SB0 TB0 SH00 BY0.
    call (crc32_combine_gen_evtAR RNG vgen (wz (addr! (AddrA.f_target_run + 0x2948))) S1 (n - cut) lo); [ckpA .. |].
    rename POST into ST. rename MI0 into MI. clear SB TB SH0 BY.   (* a 16-byte frame on ASan *)
    (* mv a2,a0 ; sd a0,120(s1) ; mv a0,s4 ; mv a1,s8 ; jal crc32_combine_op ; 20 *)
    zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_op vA26_c1 vA26_c2 vgen) as [vcg Ecg] by (eexists; reflexivity).
    call (crc32_combine_op_evtAR RNG vcg (wz (addr! (AddrA.f_target_run + 0x295c))) S1 vA26_c1 vA26_c2 vgen lo);
      [first [exact Ecg| exact (proj2 RG)| ckpA] .. |].
    clear POST. rename MI0 into MI.
    (* mv s5,a0 ; the agree word ; auipc ; add a1 .str.73 ; mv a0,s10 ; ld a2,144(s1) ; ld a3,128(s1) ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    assert (Rcc : 0 <= vcc < 2^32) by (rewrite Ecc; apply crc32_combine_range26).
    assert (Rcg : 0 <= vcg < 2^32) by (rewrite Ecg; apply crc32_combine_op_range26).
    assert (Rac : 0 <= vA26_ac < 2^32).
    { unfold vA26_ac, vA26_a1, vA26_a2. apply adler32_combine_model_range;
        (apply adler32_z_model_ok; [exact adler_ok_1| apply bytes_map_unsigned]). }
    first [ rewrite (agree_wordA vA26_a vA26_c vA26_ac vcc vcg) by lia
          | rewrite (agree_wordN vA26_a vA26_c vA26_ac vcc vcg) by lia
          | idtac ].
    eapply K; [exact Ecc| exact Egen| exact Ecg| exact MI| exact ST| exact MU| exact WM| eassumption| eassumption].
  Qed.
End Calls26N.
