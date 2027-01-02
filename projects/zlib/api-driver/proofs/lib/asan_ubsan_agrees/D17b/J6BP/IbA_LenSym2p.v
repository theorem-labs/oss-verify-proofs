(*         (ZIB_P,           ): the P twin of           's                 on the plain dsl build: LEN's slow symbol
   after the first level's here (ls_B, +0x9f4: a2 = the entry's address, s8 = here.bits). P reads the entry's fields
   one at a time (op lbu 0, bits lbu 1, val lhu 2), so the walks need no whole-code arithmetic:
   - not a link (op = 0 or op >= 16, the test (op - 1) > 14 unsigned): drop here.bits, length := here.val, to the
     symbol's end ls_E (+0xad8: a1 = op, s0 = val, s8 = here.bits) [ls_term];
   - a link: strm spilled to FR + 0, s9 := the mask of last.bits + last.op, a3 := the second-level entry, a2 := its
     bits; a hit goes to ls_C2 (+0xab0), a miss to the second level's have test ls_H2 (+0xa98) with s1 = bits
     [ls_link_hit / ls_link_miss];
   - from ls_H2: one byte (+0xa50) and the test again [ls_pull2_hit / ls_pull2_miss], or in() (a0 from FR + 120,
     ra = ls_R2 +0xaa8) [ls_call2]; in() answering 0 goes to in_fail_s1 (+0xf98) [ls_ret2_fail];
   - from ls_C2: drop last.bits and here.bits, s8 := here.bits, strm and in()'s descriptor reloaded, length :=
     here.val, to ls_E [ls_end2]. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side_step :=
  first [ match goal with |- context [szwrap 32 ?x] => rewrite (szwrap32_small x) by lia end
        | match goal with |- context [szwrap 64 ?x] => rewrite (szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in symex_reg HR r as Q; rewrite Q; f_equal; repeat side_step; lia.

(* the second level's index: last.val + (BITS(last.bits + last.op) >> last.bits) *)
Definition ls_idx2 (c hold : Z) : Z := code_val c + Z.shiftr (BITSv hold (code_bits c + code_op c)) (code_bits c).

Lemma ls_idx2_nonneg : forall c hold, 0 <= ls_idx2 c hold.
Proof.
  intros c hold. unfold ls_idx2. pose proof (code_val_range c).
  pose proof (code_bits_range c). pose proof (code_op_range c).
  pose proof (BITSv_bound hold (code_bits c + code_op c) ltac:(lia)).
  assert (0 <= Z.shiftr (BITSv hold (code_bits c + code_op c)) (code_bits c)) by (apply Z.shiftr_nonneg; lia). lia.
Qed.

(* the C's link test (op - 1) <= 14, unsigned *)
Lemma ls_opm1_term : forall op, 0 <= op < 256 -> (op = 0 \/ 16 <= op) -> 14 < (op + -1) mod 2 ^ 64.
Proof.
  intros op Hop [E|GE]; [rewrite E; change ((0 + -1) mod 2 ^ 64) with 18446744073709551615; lia|].
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma ls_ones_range15 : forall n, 1 <= n <= 15 -> 0 <= Z.ones n < 2 ^ 15.
Proof.
  intros n Hn. unfold Z.ones. rewrite Z.shiftl_1_l.
  pose proof (Z.pow_le_mono_r 2 n 15 ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)).
  cbn; lia.
Qed.

(* small sums inside the index: no wrap *)
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.

(* the second-level reads: the entry at the second-level index, or a first-level entry's fields *)
Local Ltac ls2_side TAB :=
  sums_small; rewrite ?ls_idx2_probe by lia;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits DPImg.psegs _ _ _ _ _ _ TAB); unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op DPImg.psegs _ _ _ _ _ _ TAB); unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val DPImg.psegs _ _ _ _ _ _ TAB); unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  | |- _ => unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  end.

(* the code points: the second level's have test, its hit, the symbol's end, in()'s return *)
Definition ls_H2 : Z := (addr! (AddrP.f_inflateBack + 0xa40)).
Definition ls_C2 : Z := (addr! (AddrP.f_inflateBack + 0xa58)).
Definition ls_E : Z := (addr! (AddrP.f_inflateBack + 0xa80)).
Definition ls_R2 : Z := (addr! (AddrP.f_inflateBack + 0xa50)).
Definition lsH2_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xa40))] [].
Definition lsC2_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xa58))] [].
Definition lsE_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xa80))] [].
Definition lsI2_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition lsF2_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xf20))] [].

(** here is not a link (op = 0 or 16 <= op): drop here.bits, length := here.val; a1 = op, s0 = val *)
Lemma ls_term : forall (M : word -> option byte) (R : bvmap 5 word) (S A n i hold bits : Z) (tab : Z -> Z),
  getr R 12 = zw (A + 4 * i) -> getr R 25 = zw (code_bits (tab i)) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 19 = zw S ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 -> 0 <= i < n ->
  cells DPImg.psegs M A 4 4 n tab -> (code_op (tab i) = 0 \/ 16 <= code_op (tab i)) ->
  0 <= hold < 2 ^ 64 -> code_bits (tab i) <= bits < 64 ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_B) M s6p_rom)
                (mkst R' (zw ls_E) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (code_val (tab i)))) s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ code_bits (tab i)) /\ getr R' 22 = zw (bits - code_bits (tab i))
    /\ getr R' 8 = zw (code_val (tab i)) /\ getr R' 11 = zw (code_op (tab i))
    /\ (forall q, reg_in q [8; 11; 12; 13; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n i hold bits tab H12 H24 H18 H21 H26 HS HS2 HSa HA HAn Hi TAB Hop Hh Hb WS.
  unfold ls_B, ls_E. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  symex DPImg.psegs lsE_C 20%nat [true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(12, EVar 32%nat); (25, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (19, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63); (37%nat, 256); (38%nat, 65536)]
    NoRegions [A + 4 * i; code_bits (tab i); hold; bits; S; code_op (tab i); code_val (tab i)] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x998))) M s6p_rom) R' HR Hfr Hms.
  all: try (apply ls_opm1_term; lia).
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TERM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (8%bv : reg)|]. split; [regv HR (11%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** here is a link, and the second level's entry needs no byte: to ls_C2 (a3 = the entry, a2 = its bits,
    s11 = the mask, s0 = last.val; out spilled to FR + 16, strm to FR + 8) *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x998 .. + 0x9ec): the link path stores s1
   (out) at 16(sp) and s11 (strm) at 8(sp) (1.3.1: strm alone, at 0(sp)), keeps the mask in s11 (1.3.1: s9) and
   counts the bits in s1; last.bits stays in s9 (1.3.1: s8). *)
Lemma ls_link_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP OUT A n i hold bits : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 27 = zw ZP -> getr R 9 = zw OUT -> getr R 10 = zw A -> getr R 12 = zw (A + 4 * i) ->
  getr R 25 = zw (code_bits (tab i)) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= ZP < 2 ^ 64 -> 0 <= OUT < 2 ^ 64 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= i < n -> (A + 4 * n <= FR + 8 \/ FR + 24 <= A) ->
  cells DPImg.psegs M A 4 4 n tab -> 1 <= code_op (tab i) <= 15 -> code_bits (tab i) + code_op (tab i) <= 15 ->
  0 <= hold < 2 ^ 64 -> code_bits (tab i) <= bits < 64 -> ls_idx2 (tab i) hold < n ->
  (forall x : word, FR + 8 <= bv_unsigned x < FR + 24 -> M x <> None) ->
  code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) <= bits ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_B) M s6p_rom)
                (mkst R' (zw ls_C2)
                      (wbytes (wbytes M (zw (FR + 16)) (Z_to_le_bytes 8 OUT)) (zw (FR + 8)) (Z_to_le_bytes 8 ZP)) s6p_rom)
    /\ getr R' 13 = zw (A + 4 * ls_idx2 (tab i) hold) /\ getr R' 12 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
    /\ getr R' 27 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 8 = zw (code_val (tab i))
    /\ (forall q, reg_in q [8; 11; 12; 13; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP OUT A n i hold bits tab H2 H27 H9 H10 H12 H24 H18 H21 HFR HFRa HZP HOUT HA HAn Hi DtF TAB Hop Hbo Hh Hb
    Hix WF Hcb.
  unfold ls_B, ls_C2. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  pose proof (ls_idx2_nonneg (tab i) hold) as I0.
  pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
  symex DPImg.psegs lsC2_C 40%nat [false; true] [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (9, EVar 33%nat); (10, EVar 34%nat); (12, EVar 35%nat); (25, EVar 36%nat); (18, EVar 37%nat);
     (22, EVar 38%nat); (27, EVar 42%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 64);
     (39%nat, 16); (40%nat, 65536); (41%nat, 256); (42%nat, 2^64)]
    NoRegions [FR; OUT; A; A + 4 * i; code_bits (tab i); hold; bits; code_op (tab i); code_val (tab i);
               code_bits (tab (ls_idx2 (tab i) hold)); ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x998))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LKH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; sums_small; rewrite ls_idx2_probe by lia; f_equal;
          unfold ls_idx2; rewrite ?Z.mod_small by (unfold ls_idx2 in *; lia); lia|].
  split; [regv HR (12%bv : reg)|].
  split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; sums_small; apply ls_mask_reg; lia|].
  split; [regv HR (8%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** here is a link, and the second level's entry needs more bits: to ls_H2 with s1 = bits *)
(* zlib 1.4 (                 , STATEMENT EDIT): as ls_link_hit above *)
Lemma ls_link_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP OUT A n i hold bits : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 27 = zw ZP -> getr R 9 = zw OUT -> getr R 10 = zw A -> getr R 12 = zw (A + 4 * i) ->
  getr R 25 = zw (code_bits (tab i)) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= ZP < 2 ^ 64 -> 0 <= OUT < 2 ^ 64 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= i < n -> (A + 4 * n <= FR + 8 \/ FR + 24 <= A) ->
  cells DPImg.psegs M A 4 4 n tab -> 1 <= code_op (tab i) <= 15 -> code_bits (tab i) + code_op (tab i) <= 15 ->
  0 <= hold < 2 ^ 64 -> code_bits (tab i) <= bits < 64 -> ls_idx2 (tab i) hold < n ->
  (forall x : word, FR + 8 <= bv_unsigned x < FR + 24 -> M x <> None) ->
  bits < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_B) M s6p_rom)
                (mkst R' (zw ls_H2)
                      (wbytes (wbytes M (zw (FR + 16)) (Z_to_le_bytes 8 OUT)) (zw (FR + 8)) (Z_to_le_bytes 8 ZP)) s6p_rom)
    /\ getr R' 13 = zw (A + 4 * ls_idx2 (tab i) hold) /\ getr R' 12 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
    /\ getr R' 27 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 8 = zw (code_val (tab i))
    /\ getr R' 9 = zw bits
    /\ (forall q, reg_in q [8; 9; 11; 12; 13; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP OUT A n i hold bits tab H2 H27 H9 H10 H12 H24 H18 H21 HFR HFRa HZP HOUT HA HAn Hi DtF TAB Hop Hbo Hh Hb
    Hix WF Hcb.
  unfold ls_B, ls_H2. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  pose proof (ls_idx2_nonneg (tab i) hold) as I0.
  pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
  symex DPImg.psegs lsH2_C 40%nat [false; false] [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (9, EVar 33%nat); (10, EVar 34%nat); (12, EVar 35%nat); (25, EVar 36%nat); (18, EVar 37%nat);
     (22, EVar 38%nat); (27, EVar 42%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 64);
     (39%nat, 16); (40%nat, 65536); (41%nat, 256); (42%nat, 2^64)]
    NoRegions [FR; OUT; A; A + 4 * i; code_bits (tab i); hold; bits; code_op (tab i); code_val (tab i);
               code_bits (tab (ls_idx2 (tab i) hold)); ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x998))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LKM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; sums_small; rewrite ls_idx2_probe by lia; f_equal;
          unfold ls_idx2; rewrite ?Z.mod_small by (unfold ls_idx2 in *; lia); lia|].
  split; [regv HR (12%bv : reg)|].
  split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; sums_small; apply ls_mask_reg; lia|].
  split; [regv HR (8%bv : reg)|]. split; [regv HR (9%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the second level's have test with have != 0: one byte, the entry again; a hit: to ls_C2 *)
Lemma ls_pull2_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n c hold bits have nx byte : Z)
                            (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 25 = zw (code_bits c) -> getr R 8 = zw (code_val c) ->
  getr R 27 = zw (Z.ones (code_bits c + code_op c)) -> getr R 18 = zw hold -> getr R 9 = zw bits ->
  getr R 22 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  1 <= code_op c -> code_bits c + code_op c <= 15 ->
  0 <= hold < 2 ^ bits -> code_bits c <= bits <= 40 -> ls_idx2 c (hold + byte * 2 ^ bits) < n ->
  0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPImg.psegs M A 4 4 n tab -> cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  code_bits c + code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))) <= bits + 8 ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_H2) M s6p_rom)
                (mkst R' (zw ls_C2) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 9 = zw (bits + 8) /\ getr R' 22 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 13 = zw (A + 4 * ls_idx2 c (hold + byte * 2 ^ bits))
    /\ getr R' 12 = zw (code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))))
    /\ (forall q, reg_in q [9; 11; 12; 13; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n c hold bits have nx byte tab H2 H10 H24 H8 H25 H18 H9 H21 H20 HFR HFRa HA HAn Hop Hbo Hh Hb Hix
    Hhv Hnx Hby DnF DtF TAB Cnx Cby WN Hcb.
  unfold ls_H2, ls_C2. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  pose proof (ls_ones_range15 (code_bits c + code_op c) ltac:(lia)) as O15.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (ls_idx2_nonneg c (hold + byte * 2 ^ bits)) as I1.
  set (h' := hold + byte * 2 ^ bits) in *.
  pose proof (code_bits_range (tab (ls_idx2 c h'))) as Rb2.
  assert (Eix : ((zaluw ALU_SRL (Z.land h' (Z.ones (code_bits c + code_op c))) (code_bits c) + code_val c) * 2 ^ 32)
                  mod 2 ^ 64 / 2 ^ 30 = 4 * ls_idx2 c h') by (unfold ls_idx2; apply ls_idx2_core; lia).
  symex DPImg.psegs lsC2_C 40%nat [true; true] [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (25, EVar 34%nat); (8, EVar 35%nat); (27, EVar 36%nat); (18, EVar 37%nat);
     (9, EVar 38%nat); (22, EVar 38%nat); (21, EVar 39%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 65536); (36%nat, 2^15); (37%nat, 2^40); (38%nat, 41);
     (39%nat, 2^31); (41%nat, 2^63); (42%nat, 256); (43%nat, 256)]
    NoRegions [FR; A; code_bits c; code_val c; Z.ones (code_bits c + code_op c); hold; bits; have; 0; nx; byte;
               code_bits (tab (ls_idx2 c h'))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa40))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?Sll, ?Eh in *.
  all: rewrite ?Eix in *.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LP2H" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (9%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?Eix; f_equal; repeat side_step;
          unfold ls_idx2 in *; lia|].
  split; [regv HR (12%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the same, and still a miss: the have test again *)
Lemma ls_pull2_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n c hold bits have nx byte : Z)
                             (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 25 = zw (code_bits c) -> getr R 8 = zw (code_val c) ->
  getr R 27 = zw (Z.ones (code_bits c + code_op c)) -> getr R 18 = zw hold -> getr R 9 = zw bits ->
  getr R 22 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  1 <= code_op c -> code_bits c + code_op c <= 15 ->
  0 <= hold < 2 ^ bits -> code_bits c <= bits <= 40 -> ls_idx2 c (hold + byte * 2 ^ bits) < n ->
  0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPImg.psegs M A 4 4 n tab -> cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  bits + 8 < code_bits c + code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_H2) M s6p_rom)
                (mkst R' (zw ls_H2) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 9 = zw (bits + 8) /\ getr R' 22 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 13 = zw (A + 4 * ls_idx2 c (hold + byte * 2 ^ bits))
    /\ getr R' 12 = zw (code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))))
    /\ (forall q, reg_in q [9; 11; 12; 13; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n c hold bits have nx byte tab H2 H10 H24 H8 H25 H18 H9 H21 H20 HFR HFRa HA HAn Hop Hbo Hh Hb Hix
    Hhv Hnx Hby DnF DtF TAB Cnx Cby WN Hcb.
  unfold ls_H2. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  pose proof (ls_ones_range15 (code_bits c + code_op c) ltac:(lia)) as O15.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (ls_idx2_nonneg c (hold + byte * 2 ^ bits)) as I1.
  set (h' := hold + byte * 2 ^ bits) in *.
  pose proof (code_bits_range (tab (ls_idx2 c h'))) as Rb2.
  assert (Eix : ((zaluw ALU_SRL (Z.land h' (Z.ones (code_bits c + code_op c))) (code_bits c) + code_val c) * 2 ^ 32)
                  mod 2 ^ 64 / 2 ^ 30 = 4 * ls_idx2 c h') by (unfold ls_idx2; apply ls_idx2_core; lia).
  symex DPImg.psegs lsH2_C 40%nat [true; false] [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (25, EVar 34%nat); (8, EVar 35%nat); (27, EVar 36%nat); (18, EVar 37%nat);
     (9, EVar 38%nat); (22, EVar 38%nat); (21, EVar 39%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 65536); (36%nat, 2^15); (37%nat, 2^40); (38%nat, 41);
     (39%nat, 2^31); (41%nat, 2^63); (42%nat, 256); (43%nat, 256)]
    NoRegions [FR; A; code_bits c; code_val c; Z.ones (code_bits c + code_op c); hold; bits; have; 0; nx; byte;
               code_bits (tab (ls_idx2 c h'))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa40))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?Sll, ?Eh in *.
  all: rewrite ?Eix in *.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LP2M" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (9%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?Eix; f_equal; repeat side_step;
          unfold ls_idx2 in *; lia|].
  split; [regv HR (12%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the second level's have test with have = 0: up to in()'s entry (a0 = in()'s descriptor off FR + 120) *)
Lemma ls_call2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_H2) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw ls_R2
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold ls_H2, ls_R2. symex_pc_lit.
  symex DPImg.psegs lsI2_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa40))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LC2" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0 at the second level: to in_fail_s1 (+0xf98), no register written *)
Lemma ls_ret2_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_R2) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xf20))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold ls_R2. symex_pc_lit.
  symex DPImg.psegs lsF2_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa50))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma ls_R2_ret : ret_ok (zw ls_R2).
Proof. unfold ls_R2, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.

(** the second level's hit to the symbol's end: drop last.bits and here.bits, s9 := here.bits, strm (FR + 8) and
    out (FR + 16) reloaded, length := here.val *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0xa58 .. + 0xa7c: `lbu a1,0(a3); lhu s0,2(a3);
   srl s2,s2,s9; subw s6,s6,s9; mv s9,a2; ld s11,8(sp); ld s1,16(sp); srl s2,s2,s9; subw s6,s6,s9; sw s0,108(s3)`):
   the reloads are strm into s11 and out into s1 (1.3.1: strm into s1, in()'s descriptor into s9); here.bits ends
   in s9 (1.3.1: s8). The fourth Z argument is the spilled out pointer (1.3.1: in()'s descriptor). *)
Lemma ls_end2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP OUT A n i cb hold bits : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw (A + 4 * i) -> getr R 12 = zw (code_bits (tab i)) ->
  getr R 25 = zw cb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= ZP < 2 ^ 64 -> 0 < OUT < 2 ^ 63 -> 0 < A -> A + 4 * n < 2 ^ 63 -> 0 <= i < n ->
  cells DPImg.psegs M A 4 4 n tab -> 0 <= cb <= 15 -> 0 <= hold < 2 ^ 64 -> cb + code_bits (tab i) <= bits < 64 ->
  cell DPImg.psegs M (FR + 8) 8 ZP -> cell DPImg.psegs M (FR + 16) 8 OUT ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_C2) M s6p_rom)
                (mkst R' (zw ls_E) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (code_val (tab i)))) s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ cb / 2 ^ code_bits (tab i)) /\ getr R' 22 = zw (bits - cb - code_bits (tab i))
    /\ getr R' 25 = zw (code_bits (tab i)) /\ getr R' 8 = zw (code_val (tab i)) /\ getr R' 11 = zw (code_op (tab i))
    /\ getr R' 27 = zw ZP /\ getr R' 9 = zw OUT
    /\ (forall q, reg_in q [8; 9; 11; 18; 22; 25; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP OUT A n i cb hold bits tab H2 H26 H13 H12 H24 H18 H21 HFR HFRa HS HS2 HSa HZP HCP HA HAn Hi TAB Hcb
    Hh Hb CZ CC WS.
  unfold ls_C2, ls_E. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  assert (P0 : 0 < 2 ^ cb) by (apply Z.pow_pos_nonneg; lia).
  assert (D : 0 <= hold / 2 ^ cb <= hold) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia]).
  symex DPImg.psegs lsE_C 20%nat (@nil bool)
    [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (13, EVar 34%nat); (12, EVar 35%nat); (25, EVar 36%nat); (18, EVar 37%nat);
     (22, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 256); (36%nat, 16); (37%nat, 2^64); (38%nat, 64);
     (39%nat, 256); (40%nat, 65536); (41%nat, 2^64); (42%nat, 2^63)]
    NoRegions [FR; S; A + 4 * i; code_bits (tab i); cb; hold; bits; code_op (tab i); code_val (tab i); ZP; OUT]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa58))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-END2" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite (zalu_srl_small hold cb) by lia;
          apply zalu_srl_small; lia|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (25%bv : reg)|]. split; [regv HR (8%bv : reg)|].
  split; [regv HR (11%bv : reg)|]. split; [regv HR (27%bv : reg)|]. split; [regv HR (9%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
