(* unit-d (ZIB_P DIST,           ): the P twin of           's               on the plain dsl build: the distance
   code's first level (infback.c [:520-526]). P's code +0xbe0 .. +0xc74 is LEN's first level (       's IbA_LenSym1p)
   with distcode / distbits (state + 112 / 124), shifted by 0x280 from the pull on:
   - the setup (dd_S, +0xbe0, a2 = -1 from IbA_Dist1p) reads distbits (a1), distcode (a0) and the entry, and tests
     bits >= here.bits (+0xc00): a hit goes to here (dd_B, +0xc74), a miss to the have test (dd_H, +0xc5c), s0 = bits;
   - from dd_H with have != 0: one byte off next (+0xc18), the entry again, the test (+0xc58): dd_B or dd_H;
   - from dd_H with have = 0: in() (a0 = s9, a1 = &next, ra = dd_R +0xc6c); in() answering 0 goes to in_fail (+0xf08).
   The pull / call / return lemmas are generated from IbA_LenSym1p (                  ). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_Dist1p.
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

(* the code points: the setup, the have test, here, in()'s return *)
Definition dd_H : Z := (addr! (AddrP.f_inflateBack + 0xbf8)).
Definition dd_B : Z := (addr! (AddrP.f_inflateBack + 0xc10)).
Definition dd_R : Z := (addr! (AddrP.f_inflateBack + 0xc08)).
Definition ddH_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xbf8))] [].
Definition ddB_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xc10))] [].
Definition ddI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition ddF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** the setup, here.bits <= bits: to here *)
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0xb78 .. + 0xc0c): the setup
   sets its own a2 = -1 (+ 0xb80), so dd_hit1 / dd_miss1 take no `a2 = -1` premise; here.bits is in s9 (x25);
   dd_call1 loads in()'s descriptor from the frame cell FR + 120 (+ 0xc00) *)
Lemma dd_hit1 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n bits hold db : Z) (tab : Z -> Z),
  getr R 19 = zw S -> getr R 22 = zw bits -> getr R 18 = zw hold ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell DPImg.psegs M (S + 140) 4 db -> cell DPImg.psegs M (S + 128) 8 A -> cells DPImg.psegs M A 4 4 n tab ->
  code_bits (tab (BITSv hold db)) <= bits ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R' (zw dd_B) M s6p_rom)
    /\ getr R' 10 = zw A /\ getr R' 11 = zw db /\ getr R' 12 = zw (A + 4 * BITSv hold db)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold db)))
    /\ (forall q, reg_in q [10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n bits hold db tab H26 H21 H18 HS HS2 HSa HA HAn Hb Hh Hdb Hix C124 C112 TAB Hcb.
  unfold dd_S, dd_B. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold db))) as Rb.
  symex DPImg.psegs ddB_C 30%nat [true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (22, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 16); (36%nat, 2^63); (37%nat, 256)]
    NoRegions [S; bits; hold; db; A; code_bits (tab (BITSv hold db))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb78))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDH1" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (25%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the setup, bits < here.bits: to the have test with s0 = bits *)
Lemma dd_miss1 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n bits hold db : Z) (tab : Z -> Z),
  getr R 19 = zw S -> getr R 22 = zw bits -> getr R 18 = zw hold ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell DPImg.psegs M (S + 140) 4 db -> cell DPImg.psegs M (S + 128) 8 A -> cells DPImg.psegs M A 4 4 n tab ->
  bits < code_bits (tab (BITSv hold db)) ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R' (zw dd_H) M s6p_rom)
    /\ getr R' 8 = zw bits /\ getr R' 10 = zw A /\ getr R' 11 = zw db /\ getr R' 12 = zw (A + 4 * BITSv hold db)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold db)))
    /\ (forall q, reg_in q [8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n bits hold db tab H26 H21 H18 HS HS2 HSa HA HAn Hb Hh Hdb Hix C124 C112 TAB Hcb.
  unfold dd_S, dd_H. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold db))) as Rb.
  symex DPImg.psegs ddH_C 30%nat [false]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (22, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 16); (36%nat, 2^63); (37%nat, 256)]
    NoRegions [S; bits; hold; db; A; code_bits (tab (BITSv hold db))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb78))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDM1" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (8%bv : reg)|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (25%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have != 0: one byte off next, the entry again; here.bits <= bits + 8: to here *)
Lemma dd_pull1_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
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
  exists R', msteps DPImg.psegs (mkst R (zw dd_H) M s6p_rom)
                (mkst R' (zw dd_B) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 8 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ (forall q, reg_in q [8; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n hold bits lb have nx byte tab H2 H10 H11 H18 H21 H8 H20 HFR HFRa HA HAn Hh Hb Hlb Hhv Hnx Hby DnF
    Hix DtF TAB Cnx Cby WN Hcb.
  unfold dd_H, dd_B. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs ddB_C 40%nat [true; true]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (18, EVar 35%nat); (22, EVar 36%nat);
     (8, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
     (38%nat, 2^63); (39%nat, 256); (40%nat, 256)]
    NoRegions [FR; A; lb; hold; bits; have; nx; byte; code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DPH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (8%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?ls_idx0_probe by lia; f_equal;
          repeat side_step; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have != 0: one byte, the entry again; bits + 8 < here.bits: the have test again *)
Lemma dd_pull1_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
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
  exists R', msteps DPImg.psegs (mkst R (zw dd_H) M s6p_rom)
                (mkst R' (zw dd_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 8 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ (forall q, reg_in q [8; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n hold bits lb have nx byte tab H2 H10 H11 H18 H21 H8 H20 HFR HFRa HA HAn Hh Hb Hlb Hhv Hnx Hby DnF
    Hix DtF TAB Cnx Cby WN Hcb.
  unfold dd_H. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs ddH_C 40%nat [true; false]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (18, EVar 35%nat); (22, EVar 36%nat);
     (8, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
     (38%nat, 2^63); (39%nat, 256); (40%nat, 256)]
    NoRegions [FR; A; lb; hold; bits; have; nx; byte; code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DPM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (8%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?ls_idx0_probe by lia; f_equal;
          repeat side_step; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have = 0: up to in()'s entry (a0 = s9, a1 = &next, ra = dd_R) *)
Lemma dd_call1 : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw dd_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold dd_H, dd_R. symex_pc_lit.
  symex DPImg.psegs ddI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCL" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: to in_fail (+0xf08), no register written *)
Lemma dd_ret1_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dd_R. symex_pc_lit.
  symex DPImg.psegs ddF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xc08))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dd_R_ret : ret_ok (zw dd_R).
Proof. unfold dd_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
