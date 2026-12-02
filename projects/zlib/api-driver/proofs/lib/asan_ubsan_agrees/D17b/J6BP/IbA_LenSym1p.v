(*         (ZIB_P,           ): the P twin of           's                 on the plain dsl build: LEN's slow path,
   the length code's first level (infback.c [:478-485]; P offsets from f_inflateBack,                           ).
   P keeps here.bits in s8 and the entry's address in a2 between trips, so its loop is cut differently from U's:
   - the entry (+0x8ec, have < 6 or left < 258) reads lenbits (a1), lencode (a0), the entry and in()'s descriptor (s9,
     from FR + 120), and tests bits >= here.bits (+0x980): a hit goes to here (ls_B, +0x9f4), a miss to the have test
     (ls_H, +0x9dc) with s0 = bits;
   - from ls_H with have != 0: one byte off next (+0x998), the entry again, the test (+0x9d8): ls_B or ls_H;
   - from ls_H with have = 0: in() (a0 = s9, a1 = &next, ra = ls_R +0x9ec); in() answering 0 goes to in_fail (+0xf08).
   NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp.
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
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; f_equal; repeat side_step; lia.

(* the decode's side goals: the index is BITS(lenbits); here.bits / here.op / here.val off the entry *)
Local Ltac ls_side TAB :=
  rewrite ?ls_idx0_probe, ?ls_idx0_probe' by (first [lia | nia]);
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- _ => rewrite ?Z.mod_small by lia; lia
  end.

(* the code points: the arm's entry, the have test, here, in()'s return *)
Definition ls_A : Z := (addr! (AddrP.f_inflateBack + 0x8a4)).
Definition ls_H : Z := (addr! (AddrP.f_inflateBack + 0x974)).
Definition ls_B : Z := (addr! (AddrP.f_inflateBack + 0x998)).
Definition ls_R : Z := (addr! (AddrP.f_inflateBack + 0x984)).
Definition lsH_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x974))] [].
Definition lsB_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x998))] [].
Definition lsI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition lsF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

Lemma ls_A_eq : ls_A = pcb_arm LEN.
Proof. unfold ls_A, pcb_arm. vm_compute. reflexivity. Qed.

(** LEN's entry (have < 6 or left < 258), here.bits <= bits: to here *)
Lemma ls_entry_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP A n have left bits hold lb : Z)
                            (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 21 = zw have -> getr R 20 = zw left -> getr R 22 = zw bits ->
  getr R 18 = zw hold ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= have < 2 ^ 31 -> 0 <= left < 2 ^ 31 -> 0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= lb <= 15 ->
  BITSv hold lb < n -> (have < 6 \/ left < 258) ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 A -> cells DPImg.psegs M A 4 4 n tab ->
  cell DPImg.psegs M (FR + 120) 8 CP ->
  code_bits (tab (BITSv hold lb)) <= bits ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_A) M s6p_rom) (mkst R' (zw ls_B) M s6p_rom)
    /\ getr R' 10 = zw A /\ getr R' 11 = zw lb /\ getr R' 12 = zw (A + 4 * BITSv hold lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold lb)))
    /\ (forall q, reg_in q [10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP A n have left bits hold lb tab H2 H26 H20 H19 H21 H18 HFR HFRa HS HS2 HSa HCP HA HAn Hhv Hlf Hb
    Hh Hlb Hix Hsl C120 C104 TAB C120f Hcb.
  unfold ls_A, ls_B. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold lb))) as Rb.
  destruct (Z_lt_le_dec have 6) as [L6|G6].
  - symex DPImg.psegs lsB_C 30%nat [true; true]
      [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (22, EVar 36%nat);
       (18, EVar 37%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 6); (35%nat, 2^31); (36%nat, 64); (37%nat, 2^64); (38%nat, 16);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 2^63)]
      NoRegions [FR; S; have; left; bits; hold; lb; A; code_bits (tab (BITSv hold lb)); CP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x8a4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try (ls_side TAB).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LEH1" G end.
    exists R'. split; [exact Hms|].
    split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (25%bv : reg)|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - assert (L : left < 258) by lia.
    symex DPImg.psegs lsB_C 30%nat [false; true; true]
      [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (22, EVar 36%nat);
       (18, EVar 37%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 258); (36%nat, 64); (37%nat, 2^64); (38%nat, 16);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 2^63)]
      NoRegions [FR; S; have; left; bits; hold; lb; A; code_bits (tab (BITSv hold lb)); CP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x8a4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try (ls_side TAB).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LEH2" G end.
    exists R'. split; [exact Hms|].
    split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (25%bv : reg)|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** LEN's entry, bits < here.bits: to the have test with s0 = bits *)
Lemma ls_entry_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP A n have left bits hold lb : Z)
                             (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 21 = zw have -> getr R 20 = zw left -> getr R 22 = zw bits ->
  getr R 18 = zw hold ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= have < 2 ^ 31 -> 0 <= left < 2 ^ 31 -> 0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= lb <= 15 ->
  BITSv hold lb < n -> (have < 6 \/ left < 258) ->
  cell DPImg.psegs M (S + 136) 4 lb -> cell DPImg.psegs M (S + 120) 8 A -> cells DPImg.psegs M A 4 4 n tab ->
  cell DPImg.psegs M (FR + 120) 8 CP ->
  bits < code_bits (tab (BITSv hold lb)) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_A) M s6p_rom) (mkst R' (zw ls_H) M s6p_rom)
    /\ getr R' 8 = zw bits /\ getr R' 10 = zw A /\ getr R' 11 = zw lb /\ getr R' 12 = zw (A + 4 * BITSv hold lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold lb)))
    /\ (forall q, reg_in q [8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP A n have left bits hold lb tab H2 H26 H20 H19 H21 H18 HFR HFRa HS HS2 HSa HCP HA HAn Hhv Hlf Hb
    Hh Hlb Hix Hsl C120 C104 TAB C120f Hcb.
  unfold ls_A, ls_H. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold lb))) as Rb.
  destruct (Z_lt_le_dec have 6) as [L6|G6].
  - symex DPImg.psegs lsH_C 30%nat [true; false]
      [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (22, EVar 36%nat);
       (18, EVar 37%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 6); (35%nat, 2^31); (36%nat, 64); (37%nat, 2^64); (38%nat, 16);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 2^63)]
      NoRegions [FR; S; have; left; bits; hold; lb; A; code_bits (tab (BITSv hold lb)); CP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x8a4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try (ls_side TAB).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LEM1" G end.
    exists R'. split; [exact Hms|].
    split; [regv HR (8%bv : reg)|].
    split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (25%bv : reg)|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - assert (L : left < 258) by lia.
    symex DPImg.psegs lsH_C 30%nat [false; true; false]
      [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (21, EVar 34%nat); (20, EVar 35%nat); (22, EVar 36%nat);
       (18, EVar 37%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 258); (36%nat, 64); (37%nat, 2^64); (38%nat, 16);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 2^63)]
      NoRegions [FR; S; have; left; bits; hold; lb; A; code_bits (tab (BITSv hold lb)); CP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x8a4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try (ls_side TAB).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LEM2" G end.
    exists R'. split; [exact Hms|].
    split; [regv HR (8%bv : reg)|].
    split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (25%bv : reg)|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have != 0: one byte off next, the entry again; here.bits <= bits + 8: to here *)
Lemma ls_pull_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
                           (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 11 = zw lb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 8 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 1 <= lb <= 15 -> 0 < have < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  BITSv (hold + byte * 2 ^ bits) lb < n -> (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPImg.psegs M A 4 4 n tab ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_H) M s6p_rom)
                (mkst R' (zw ls_B) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 8 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ (forall q, reg_in q [8; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n hold bits lb have nx byte tab H2 H10 H11 H18 H21 H8 H20 HFR HFRa HA HAn Hh Hb Hlb Hhv Hnx Hby DnF
    Hix DtF TAB Cnx Cby WN Hcb.
  unfold ls_H, ls_B. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs lsB_C 40%nat [true; true]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (18, EVar 35%nat); (22, EVar 36%nat);
     (8, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
     (38%nat, 2^63); (39%nat, 256); (40%nat, 256)]
    NoRegions [FR; A; lb; hold; bits; have; nx; byte; code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x974))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LPH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (8%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?ls_idx0_probe by lia; f_equal;
          repeat side_step; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have != 0: one byte, the entry again; bits + 8 < here.bits: the have test again *)
Lemma ls_pull_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
                            (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 11 = zw lb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 8 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 1 <= lb <= 15 -> 0 < have < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  BITSv (hold + byte * 2 ^ bits) lb < n -> (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPImg.psegs M A 4 4 n tab ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  bits + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_H) M s6p_rom)
                (mkst R' (zw ls_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 8 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ (forall q, reg_in q [8; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n hold bits lb have nx byte tab H2 H10 H11 H18 H21 H8 H20 HFR HFRa HA HAn Hh Hb Hlb Hhv Hnx Hby DnF
    Hix DtF TAB Cnx Cby WN Hcb.
  unfold ls_H. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs lsH_C 40%nat [true; false]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (18, EVar 35%nat); (22, EVar 36%nat);
     (8, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
     (38%nat, 2^63); (39%nat, 256); (40%nat, 256)]
    NoRegions [FR; A; lb; hold; bits; have; nx; byte; code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x974))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LPM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (8%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?ls_idx0_probe by lia; f_equal;
          repeat side_step; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have = 0: up to in()'s entry (a0 = in()'s descriptor off FR + 120, a1 = &next, ra = ls_R) *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x974 .. + 0x980: `bnez s5; add a1,sp,128;
   ld a0,120(sp); jalr s7`): in()'s descriptor is loaded from the frame at the call (1.3.1 kept it in s9); s9 holds
   here.bits at 1.4. The shape is IbA_LenSym2p.ls_call2's. *)
Lemma ls_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw ls_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold ls_H, ls_R. symex_pc_lit.
  symex DPImg.psegs lsI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x974))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LCL" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: to in_fail (+0xf08), no register written *)
Lemma ls_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold ls_R. symex_pc_lit.
  (* zlib 1.4: + 0x984 is `beqz a0, + 0xe94`, taken *)
  symex DPImg.psegs lsF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x984))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma ls_R_ret : ret_ok (zw ls_R).
Proof. unfold ls_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
