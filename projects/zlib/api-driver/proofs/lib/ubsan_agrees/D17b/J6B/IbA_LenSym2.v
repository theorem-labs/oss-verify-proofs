(* E24b, IbA_LenSym2 (          ): LEN's slow path, the length code's second level and the symbol's end (infback.c
   [:486-494];          0xb54 here, 0xbc8 the second level's head, 0xca4 after state->length = here.val). A link
   (1 <= op <= 15) indexes the table at last.val + (BITS(last.bits + last.op) >> last.bits); the C drops last.bits
   from bits (s8) before the loop and from hold after it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (G06):         's step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac pr H := let T := type of H in idtac "REG" T.

(* the second level's index *)
Definition ls_idx2 (c hold : Z) : Z := code_val c + Z.shiftr (BITSv hold (code_bits c + code_op c)) (code_bits c).

Lemma ls_idx2_nonneg : forall c hold, 0 <= ls_idx2 c hold.
Proof.
  intros c hold. unfold ls_idx2. pose proof (code_val_range c).
  pose proof (code_bits_range c). pose proof (code_op_range c).
  pose proof (BITSv_bound hold (code_bits c + code_op c) ltac:(lia)).
  assert (0 <= Z.shiftr (BITSv hold (code_bits c + code_op c)) (code_bits c)) by (apply Z.shiftr_nonneg; lia). lia.
Qed.

(* a code's fields, for a code below 2^32 *)
Lemma code_fields : forall c, 0 <= c < 2 ^ 32 ->
  c mod 2 ^ 8 = code_op c /\ c / 2 ^ 16 = code_val c /\ (c / 2 ^ 8) mod 2 ^ 8 = code_bits c /\ cent c = c.
Proof.
  intros c Hc. assert (Ec : cent c = c) by (unfold cent; apply Z.mod_small; lia).
  pose proof (cent_op c) as A1. pose proof (cent_val c) as A2. pose proof (cent_bits c) as A3. rewrite Ec in A1, A2, A3.
  repeat split; assumption.
Qed.

Lemma code_bits56 : forall c, 0 <= c < 2 ^ 32 -> code_bits c < 32 ->
  (c / 2 ^ 8) mod 2 ^ 5 = code_bits c /\ (c / 2 ^ 8) mod 2 ^ 6 = code_bits c.
Proof.
  intros c Hc Hb. assert (Ec : cent c = c) by (unfold cent; apply Z.mod_small; lia).
  pose proof (cent_bits5 c Hb) as A1. pose proof (cent_bits6 c ltac:(lia)) as A2. rewrite Ec in A1, A2.
  split; assumption.
Qed.

Lemma mod16_div8 : forall c, 0 <= c -> c mod 2 ^ 16 / 2 ^ 8 = (c / 2 ^ 8) mod 2 ^ 8.
Proof.
  intros c Hc. apply Z.bits_inj'. intros n Hn. rewrite Z.div_pow2_bits by lia.
  destruct (Z_lt_le_dec n 8) as [L|G].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia.
    reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(* the C's link test (op - 1) <= 14, unsigned (as J6U/InflA_Len5.opm1_term) *)
Lemma ls_opm1_term : forall op, 0 <= op < 256 -> (op = 0 \/ 16 <= op) -> 14 < (op + -1) mod 2 ^ 64.
Proof.
  intros op Hop [E|GE]; [rewrite E; change ((0 + -1) mod 2 ^ 64) with 18446744073709551615; lia|].
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma shl32_shr32 : forall x, (x * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = x mod 2 ^ 32.
Proof.
  intros x. change (2 ^ 64) with (2 ^ 32 * 2 ^ 32). rewrite Z.mul_mod_distr_r by lia. rewrite Z.div_mul by lia.
  reflexivity.
Qed.

(* the code points *)
Definition ls_B : Z := (addr! (AddrU.f_inflateBack + 0xb1c)).
Definition ls_H2 : Z := (addr! (AddrU.f_inflateBack + 0xb90)).
Definition ls_E : Z := (addr! (AddrU.f_inflateBack + 0xc6c)).
Definition ls_R2 : Z := (addr! (AddrU.f_inflateBack + 0xbc8)).
Definition lsH2_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xb90))] [].
Definition lsE_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xc6c))] [].
Definition lsI2_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition lsF2_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

(** here is a link: to the second level's head (a3 = the index, s4 = the mask, s6 = last.val, s8 = bits - last.bits) *)
Lemma ls_link : forall (M : word -> option byte) (R : bvmap 5 word) (A n hold bits c : Z),
  getr R 12 = zw c -> getr R 27 = zw (code_bits c) -> getr R 11 = zw A -> getr R 14 = zw 1 -> getr R 8 = zw hold ->
  getr R 25 = zw bits ->
  0 < A -> A + 4 * n < 2 ^ 63 -> 0 <= c < 2 ^ 32 -> 1 <= code_op c -> code_bits c + code_op c <= 15 ->
  0 <= hold < 2 ^ 64 -> code_bits c <= bits < 64 -> ls_idx2 c hold < n ->
  exists R', msteps s6u_segs (mkst R (zw ls_B) M s6u_rom) (mkst R' (zw ls_H2) M s6u_rom)
    /\ getr R' 13 = zw (ls_idx2 c hold) /\ getr R' 21 = zw (Z.ones (code_bits c + code_op c))
    /\ getr R' 23 = zw (code_val c) /\ getr R' 25 = zw (bits - code_bits c) /\ getr R' 14 = zw 1
    /\ (forall q, reg_in q [12; 13; 14; 15; 16; 21; 23; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R A n hold bits c H12 H25 H11 H14 H8 H24 HA HAn Hc Hop Hbo Hh Hb Hix.
  unfold ls_B, ls_H2. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  destruct (code_fields c Hc) as (Eop & Eval & Ebits & Ec).
  assert (E57 : Z.land c 57344 = 0) by (rewrite <- Ec at 1; apply land57344_cent; lia).
  pose proof (ls_idx2_nonneg c hold) as I0.
  assert (Eix : ((zaluw ALU_SRL (Z.land hold (Z.lxor (zaluw ALU_SLL (-1) (code_bits c + code_op c)) (-1)))
                   (code_bits c) + code_val c) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30 = 4 * ls_idx2 c hold)
    by (unfold ls_idx2; apply idx2_probe; lia).
  symex s6u_segs lsH2_C 40%nat [false; false; false; false; false] (@nil (option expr))
    [(12, EVar 32%nat); (27, EVar 33%nat); (11, EVar 34%nat); (14, ELit 1); (8, EVar 35%nat); (25, EVar 36%nat)]
    [(32%nat, 2^32); (33%nat, 16); (34%nat, 2^63); (35%nat, 2^64); (36%nat, 64)]
    NoRegions [c; code_bits c; A; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xb1c))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?Eop, ?Eval in *.
  all: rewrite ?Eix.
  all: try exact E57.
  all: try side.
  all: try (match goal with |- Z.lxor 1 (if ?a <? ?b then 1 else 0) <> 0 =>
              destruct (Z.ltb_spec a b); [lia | vm_compute; lia] end).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LINK" G end.
  symex_reg HR (13%bv : reg) as Q13. symex_reg HR (21%bv : reg) as Q20.
  symex_reg HR (23%bv : reg) as Q22. symex_reg HR (25%bv : reg) as Q24.
  symex_reg HR (14%bv : reg) as Q14.
  exists R'. split; [exact Hms|].
  split; [rewrite Q13; f_equal; rewrite ?Eop, ?Eval; rewrite idx2_probe_w by lia; reflexivity|].
  split; [rewrite Q20; rewrite ?Eop; apply mask_reg; lia|].
  split; [rewrite Q22; rewrite ?Eval; reflexivity|].
  split; [rewrite Q24; f_equal; rewrite mod16_div8, Ebits by lia; rewrite szwrap32_small by lia; reflexivity|].
  split; [rewrite Q14; rewrite ?Eop, ?Eval, ?Eix;
          match goal with |- zw (Z.lxor 1 (if ?a <? ?b then 1 else 0)) = _ =>
            destruct (Z.ltb_spec a b); [lia | reflexivity] end|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** here is not a link (op = 0 or 16 <= op): drop here.bits, length = here.val; a3 = op, a2 = val *)
Lemma ls_term : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits c : Z),
  getr R 12 = zw c -> getr R 26 = zw (c / 2 ^ 8) -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 19 = zw S ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= c < 2 ^ 32 -> (code_op c = 0 \/ 16 <= code_op c) ->
  code_bits c <= 15 -> 0 <= hold < 2 ^ 64 -> code_bits c <= bits < 64 ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_B) M s6u_rom)
                (mkst R' (zw ls_E) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (code_val c))) s6u_rom)
    /\ getr R' 8 = zw (hold / 2 ^ code_bits c) /\ getr R' 25 = zw (bits - code_bits c)
    /\ getr R' 12 = zw (code_val c) /\ getr R' 13 = zw (code_op c)
    /\ (forall q, reg_in q [8; 11; 12; 13; 14; 15; 16; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits c H12 H23 H8 H24 H26 HS HS2 HSa Hc Hop Hb15 Hh Hb WS.
  unfold ls_B, ls_E. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  destruct (code_fields c Hc) as (Eop & Eval & Ebits & Ec).
  assert (E192 : Z.land (c / 2 ^ 8) 192 = 0) by (rewrite <- Ec at 1; apply land192_cent; lia).
  symex s6u_segs lsE_C 30%nat [true; true] (@nil (option expr))
    [(12, EVar 32%nat); (26, EShr (EVar 32%nat) 8); (8, EVar 33%nat); (25, EVar 34%nat); (19, EVar 35%nat)]
    [(32%nat, 2^32); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63)]
    NoRegions [c; hold; bits; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xb1c))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?Eop, ?Eval in *.
  all: try (apply ls_opm1_term; lia).
  all: try exact E192.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TERM" G end.
  symex_reg HR (8%bv : reg) as Q8. symex_reg HR (25%bv : reg) as Q24.
  symex_reg HR (12%bv : reg) as Q12. symex_reg HR (13%bv : reg) as Q13.
  exists R'. split; [exact Hms|].
  split; [rewrite Q8; f_equal; pose proof (srl_cent hold c ltac:(lia) ltac:(lia)) as X; rewrite Ec in X; exact X|].
  split; [rewrite Q24; f_equal; destruct (code_bits56 c Hc ltac:(lia)) as (E5 & E6); rewrite ?E6;
          rewrite ?szwrap32_small by lia; first [lia | idtac]|].
  split; [rewrite Q12; rewrite ?Eval; reflexivity|].
  split; [rewrite Q13; rewrite ?Eop; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the second level's head to the symbol's end, no byte needed: drop last.bits and here.bits, length = here.val *)
Lemma ls_hit2 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n hold bits c : Z) (tab : Z -> Z),
  getr R 13 = zw (ls_idx2 c hold) -> getr R 11 = zw A -> getr R 27 = zw (code_bits c) -> getr R 26 = zw (c / 2 ^ 8) ->
  getr R 18 = zw bits -> getr R 25 = zw (bits - code_bits c) -> getr R 8 = zw hold -> getr R 19 = zw S ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= c < 2 ^ 32 -> code_bits c <= 15 -> 0 <= hold < 2 ^ 64 -> code_bits c <= bits < 64 -> ls_idx2 c hold < n ->
  cells s6u_segs M A 4 4 n tab -> (forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32) ->
  code_bits (tab (ls_idx2 c hold)) <= 15 -> code_bits c + code_bits (tab (ls_idx2 c hold)) <= bits ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_H2) M s6u_rom)
                (mkst R' (zw ls_E) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (code_val (tab (ls_idx2 c hold))))) s6u_rom)
    /\ getr R' 8 = zw (hold / 2 ^ code_bits c / 2 ^ code_bits (tab (ls_idx2 c hold)))
    /\ getr R' 25 = zw (bits - code_bits c - code_bits (tab (ls_idx2 c hold)))
    /\ getr R' 12 = zw (code_val (tab (ls_idx2 c hold))) /\ getr R' 13 = zw (code_op (tab (ls_idx2 c hold)))
    /\ (forall q, reg_in q [8; 11; 12; 13; 14; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n hold bits c tab H13 H11 H25 H23 H18 H24 H8 H26 HS HS2 HSa HA HAn Hc Hb15 Hh Hb Hix TAB TABr Hb2
    Hcb WS.
  unfold ls_H2, ls_E. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  destruct (code_fields c Hc) as (Eop & Eval & Ebits & Ec). destruct (code_bits56 c Hc ltac:(lia)) as (E5 & E6).
  pose proof (ls_idx2_nonneg c hold) as I0.
  set (i2 := ls_idx2 c hold) in *.
  pose proof (TABr i2 ltac:(lia)) as Ce.
  destruct (code_fields (tab i2) Ce) as (Eop2 & Eval2 & Ebits2 & Ec2).
  pose proof (code_val_range (tab i2)) as Rv. pose proof (clo_range (tab i2)) as Rl.
  pose proof (code_bits_range (tab i2)).
  assert (E192 : Z.land (tab i2 / 2 ^ 8) 192 = 0) by (rewrite <- Ec2 at 1; apply land192_cent; lia).
  symex s6u_segs lsE_C 30%nat [true; false] [RVal (EVar 41%nat); RVal (EVar 42%nat)]
    [(13, EVar 32%nat); (11, EVar 33%nat); (27, EVar 34%nat); (26, EShr (EVar 35%nat) 8); (18, EVar 36%nat);
     (25, EVar 37%nat); (8, EVar 38%nat); (19, EVar 39%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^32); (36%nat, 64); (37%nat, 64); (38%nat, 2^64);
     (39%nat, 2^63); (41%nat, 65536); (42%nat, 65536)]
    NoRegions [i2; A; code_bits c; c; bits; bits - code_bits c; hold; S; 0; code_val (tab i2); clo (tab i2)]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xb90))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?cent_reasm, ?Ec2 in *.
  all: rewrite ?Eop2, ?Eval2, ?E5, ?E6 in *.
  all: try exact E192.
  all: try side.
  all: try (apply (ctab_read_val s6u_segs _ _ _ _ _ _ TAB); lia).
  all: try (apply (ctab_read_lo16 s6u_segs _ _ _ _ _ _ TAB); lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HIT2" G end.
  symex_reg HR (8%bv : reg) as Q8. symex_reg HR (25%bv : reg) as Q24.
  symex_reg HR (12%bv : reg) as Q12. symex_reg HR (13%bv : reg) as Q13.
  destruct (code_bits56 (tab i2) Ce ltac:(lia)) as (E5b & E6b).
  assert (P0 : 0 < 2 ^ code_bits c) by (apply Z.pow_pos_nonneg; lia).
  assert (D : 0 <= hold / 2 ^ code_bits c <= hold) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia]).
  exists R'. split; [exact Hms|].
  split; [rewrite Q8; f_equal; rewrite E5, (zalu_srl_small hold (code_bits c)) by lia; rewrite cent_reasm, Ec2;
          pose proof (srl_cent (hold / 2 ^ code_bits c) (tab i2) ltac:(lia) ltac:(lia)) as X; rewrite Ec2 in X;
          exact X|].
  split; [rewrite Q24; f_equal; rewrite cent_reasm, Ec2, E6b; rewrite szwrap32_small by lia; reflexivity|].
  split; [rewrite Q12; rewrite cent_reasm, Ec2, Eval2; reflexivity|].
  split; [rewrite Q13; rewrite cent_reasm, Ec2, Eop2; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the second level's head back to itself with one byte from next (bits < last.bits + here.bits) *)
Lemma ls_pull2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S A n hold bits c have nx byte : Z)
                        (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw (ls_idx2 c hold) -> getr R 11 = zw A ->
  getr R 27 = zw (code_bits c) -> getr R 18 = zw bits -> getr R 25 = zw (bits - code_bits c) -> getr R 8 = zw hold ->
  getr R 10 = zw have -> getr R 9 = zw 2 -> getr R 21 = zw (Z.ones (code_bits c + code_op c)) ->
  getr R 23 = zw (code_val c) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= c < 2 ^ 32 -> 1 <= code_op c -> code_bits c + code_op c <= 15 ->
  0 <= hold < 2 ^ bits -> code_bits c <= bits <= 40 ->
  ls_idx2 c hold < n -> ls_idx2 c (hold + byte * 2 ^ bits) < n ->
  0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (S + 120) 8 A -> cells s6u_segs M A 4 4 n tab -> (forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  bits < code_bits c + code_bits (tab (ls_idx2 c hold)) ->
  exists R', msteps s6u_segs (mkst R (zw ls_H2) M s6u_rom)
                (mkst R' (zw ls_H2) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8)
    /\ getr R' 25 = zw (bits + 8 - code_bits c) /\ getr R' 10 = zw (have - 1)
    /\ getr R' 13 = zw (ls_idx2 c (hold + byte * 2 ^ bits)) /\ getr R' 11 = zw A
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 14; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S A n hold bits c have nx byte tab H2 H26 H13 H11 H25 H18 H24 H8 H10 H9 H20 H22 HFR HFRa HS HS2 HSa HA
    HAn Hc Hop Hbo Hh Hb Hix Hix' Hhv Hnx Hby DfS DnF C104 TAB TABr Cnx Cby WN Hcb.
  unfold ls_H2. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  pose proof (ls_idx2_nonneg c hold) as I0. pose proof (ls_idx2_nonneg c (hold + byte * 2 ^ bits)) as I1.
  set (i2 := ls_idx2 c hold) in *.
  pose proof (TABr i2 ltac:(lia)) as Ce.
  destruct (code_fields (tab i2) Ce) as (Eop2 & Eval2 & Ebits2 & Ec2).
  pose proof (code_val_range (tab i2)) as Rv. pose proof (clo_range (tab i2)) as Rl.
  assert (Eix : ((zaluw ALU_SRL (Z.land (hold + byte * 2 ^ bits) (Z.ones (code_bits c + code_op c))) (code_bits c)
                  + code_val c) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30 = 4 * ls_idx2 c (hold + byte * 2 ^ bits))
    by (unfold ls_idx2; apply idx2_core; lia).
  pose proof (ones_range15 (code_bits c + code_op c) ltac:(lia)) as O15.
  symex s6u_segs lsH2_C 40%nat [false; true; false; false; false; true]
    [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 33%nat)]
    [(13, EVar 32%nat); (11, EVar 33%nat); (27, EVar 34%nat); (18, EVar 36%nat); (25, EVar 37%nat); (8, EVar 38%nat);
     (19, EVar 39%nat); (2, EVar 43%nat); (10, EVar 46%nat); (9, ELit 2); (21, EVar 47%nat); (23, EVar 48%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (36%nat, 41); (37%nat, 41); (38%nat, 2^40);
     (39%nat, 2^63); (41%nat, 65536); (42%nat, 65536); (43%nat, 2^63); (44%nat, 2^63); (45%nat, 256); (46%nat, 2^31);
     (47%nat, 2^15); (48%nat, 65536)]
    NoRegions [i2; A; code_bits c; 0; bits; bits - code_bits c; hold; S; 0; code_val (tab i2); clo (tab i2); FR; nx;
               byte; have; Z.ones (code_bits c + code_op c); code_val c]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xb90))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?cent_reasm, ?Ec2 in *.
  all: rewrite ?Eop2, ?Eval2 in *.
  all: rewrite ?Sll, ?Eh in *.
  all: rewrite ?Eix in *.
  all: try side.
  all: try (apply (ctab_read_val s6u_segs _ _ _ _ _ _ TAB); lia).
  all: try (apply (ctab_read_lo16 s6u_segs _ _ _ _ _ _ TAB); lia).
  all: try (match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
              destruct (Z.ltb_spec a b), (Z.ltb_spec c d); vm_compute; lia end).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PULL2" G end.
  symex_reg HR (8%bv : reg) as Q8. symex_reg HR (18%bv : reg) as Q18.
  symex_reg HR (25%bv : reg) as Q24. symex_reg HR (10%bv : reg) as Q10.
  symex_reg HR (13%bv : reg) as Q13. symex_reg HR (11%bv : reg) as Q11.
  exists R'. split; [exact Hms|].
  split; [rewrite Q8, Sll, Eh; reflexivity|].
  split; [rewrite Q18; reflexivity|].
  split; [rewrite Q24; f_equal; lia|].
  split; [rewrite Q10; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [rewrite Q13, Sll, Eh; f_equal; rewrite idx2_core_w by lia; reflexivity|].
  split; [exact Q11|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the second level needs a byte and have = 0: up to in()'s entry (ra = 0xc00) *)
Lemma ls_call2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP A n hold bits c : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 13 = zw (ls_idx2 c hold) -> getr R 11 = zw A -> getr R 27 = zw (code_bits c) ->
  getr R 18 = zw bits -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= c < 2 ^ 32 -> code_bits c <= 15 -> 0 <= bits < 64 -> ls_idx2 c hold < n ->
  cells s6u_segs M A 4 4 n tab -> (forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32) ->
  cell s6u_segs M (FR + 136) 8 CP ->
  bits < code_bits c + code_bits (tab (ls_idx2 c hold)) ->
  exists R', msteps s6u_segs (mkst R (zw ls_H2) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw ls_R2
    /\ (forall q, reg_in q [1; 10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP A n hold bits c tab H2 H13 H11 H25 H18 H10 H21 HFR HFRa HCP HA HAn Hc Hb15 Hb Hix TAB TABr C136
    Hcb.
  unfold ls_H2, ls_R2. symex_pc_lit.
  pose proof (code_bits_range c).
  pose proof (ls_idx2_nonneg c hold) as I0.
  set (i2 := ls_idx2 c hold) in *.
  pose proof (TABr i2 ltac:(lia)) as Ce.
  destruct (code_fields (tab i2) Ce) as (Eop2 & Eval2 & Ebits2 & Ec2).
  pose proof (code_val_range (tab i2)) as Rv. pose proof (clo_range (tab i2)) as Rl.
  symex s6u_segs lsI2_C 30%nat [false; false]
    [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 40%nat)]
    [(13, EVar 32%nat); (11, EVar 33%nat); (27, EVar 34%nat); (18, EVar 36%nat); (2, EVar 39%nat); (10, ELit 0);
     (22, ELit AddrU.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (36%nat, 64); (37%nat, 65536); (38%nat, 65536);
     (39%nat, 2^63); (40%nat, 2^63)]
    NoRegions [i2; A; code_bits c; 0; bits; code_val (tab i2); clo (tab i2); FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xb90))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?cent_reasm, ?Ec2 in *.
  all: rewrite ?Eop2, ?Eval2 in *.
  all: try side.
  all: try (apply (ctab_read_val s6u_segs _ _ _ _ _ _ TAB); lia).
  all: try (apply (ctab_read_lo16 s6u_segs _ _ _ _ _ _ TAB); lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CALL2" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0 at the second level: to in_fail *)
Lemma ls_ret2_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw ls_R2) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold ls_R2. symex_pc_lit.
  symex s6u_segs lsF2_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xbc8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma ls_R2_ret : ret_ok (zw ls_R2).
Proof. unfold ls_R2, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
