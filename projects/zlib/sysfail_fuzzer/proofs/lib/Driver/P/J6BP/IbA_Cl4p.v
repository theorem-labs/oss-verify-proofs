(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate IbA_Cl4p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InflA_Cl1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_Cl0p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_Cl1p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_Cl2p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_Cl3p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac val_read CA :=
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (code_read_val DPSImg.psegsS _ _ _ CA)
  end.

 
Definition cl_E16 : Z := (addr! (AddrPS.f_inflateBack + 0x758)).
Definition cl_R16 : Z := (addr! (AddrPS.f_inflateBack + 0x6d8)).
Definition clE16_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0x758))] [].
Definition clI16_C : cfg := CFG [] [] [ELit AddrPS.f_ib_in] [AddrPS.f_ib_in] [].


Definition clF16_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xf54))] [].

 
Lemma cl16_go : forall (M : word -> option byte) (R : bvmap 5 word) (A bits here : Z),
  getr R 12 = zw A -> getr R 22 = zw bits -> getr R 25 = zw (code_bits here) ->
  0 < A -> A + 4 < 2 ^ 63 -> code_val here = 16 -> code_bits here + 2 <= bits < 64 ->
  cell DPSImg.psegsS M A 4 here ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_C) M s6p_rom) (mkst R' (zw cl_E16) M s6p_rom)
    /\ getr R' 8 = zw (code_bits here + 2)
    /\ (forall q, reg_in q [8; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R A bits here H12 H21 H24 HA HA2 Hv Hn CA.
  unfold cl_C, cl_E16. symex_pc_lit.
  pose proof (code_bits_range here) as Rb. pose proof (code_val_range here) as Rv.
  symex DPSImg.psegsS clE16_C 20%nat [false; true; true] [RVal (EVar 35%nat)]
    [(12, EVar 32%nat); (22, EVar 33%nat); (25, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 256); (35%nat, 65536)]
    NoRegions [A; bits; code_bits here; code_val here] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x620))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (val_read CA).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-16G" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A0; rewrite A0; f_equal; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma cl16_pull : forall (M : word -> option byte) (R : bvmap 5 word) (FR A hold bits have nx byte here : Z),
  getr R 2 = zw FR -> getr R 12 = zw A -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have ->
  getr R 25 = zw (code_bits here) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> code_val here = 16 -> code_bits here <= 7 ->
  code_bits here <= bits < code_bits here + 2 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M A 4 here -> cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_C) M s6p_rom)
                (mkst R' (zw cl_E16) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 9 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 8 = zw (code_bits here + 2)
    /\ (forall q, reg_in q [8; 9; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A hold bits have nx byte here H2 H12 H18 H21 H20 H24 HFR HFRa HA HA2 Hh Hv Hhb Hn Hhv Hnx Hby
    DnF CA Cnx Cby WN.
  unfold cl_C, cl_E16. symex_pc_lit.
  pose proof (code_bits_range here) as Rb. pose proof (code_val_range here) as Rv.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex DPSImg.psegsS clE16_C 40%nat [false; true; false; true; true]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (12, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, EVar 36%nat); (25, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^13); (35%nat, 14); (36%nat, 2^31); (37%nat, 8); (38%nat, 65536);
     (39%nat, 2^63); (40%nat, 256)]
    NoRegions [FR; A; hold; bits; have; code_bits here; code_val here; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x620))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (val_read CA).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-16P" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A0; rewrite A0; rewrite Sll, Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A0; rewrite A0; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (9%bv : reg) as A0; rewrite A0; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A0; rewrite A0; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as A0; rewrite A0; f_equal; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma cl16_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR A CP bits here : Z),
  getr R 2 = zw FR -> getr R 12 = zw A -> getr R 22 = zw bits -> getr R 21 = zw 0 -> getr R 23 = zw AddrPS.f_ib_in ->
  getr R 25 = zw (code_bits here) -> cell DPSImg.psegsS M (FR + 120) 8 CP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 < 2 ^ 63 -> 0 < CP < 2 ^ 63 ->
  0 <= bits -> code_val here = 16 -> code_bits here <= 7 -> bits < code_bits here + 2 ->
  cell DPSImg.psegsS M A 4 here ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_C) M s6p_rom) (mkst R' (zw AddrPS.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw cl_R16
    /\ getr R' 8 = zw (code_bits here + 2) /\ getr R' 9 = zw bits
    /\ (forall q, reg_in q [1; 8; 9; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A CP bits here H2 H12 H21 H20 H22 H24 H25 HFR HFRa HA HA2 HCP Hb Hv Hhb Hn CA.
  unfold cl_C, cl_R16. symex_pc_lit.
  pose proof (code_bits_range here) as Rb. pose proof (code_val_range here) as Rv.
  symex DPSImg.psegsS clI16_C 30%nat [false; true; false; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
    [(2, EVar 32%nat); (12, EVar 33%nat); (22, EVar 34%nat); (21, ELit 0); (23, ELit AddrPS.f_ib_in);
     (25, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 14); (35%nat, 8); (36%nat, 2^63); (37%nat, 65536)]
    NoRegions [FR; A; bits; code_bits here; CP; code_val here] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x620))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (val_read CA).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-16C" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A0; rewrite A0; f_equal; lia|].
  split; [symex_reg HR (9%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma cl16_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_R16) M s6p_rom) (mkst R' (zw (addr! (AddrPS.f_inflateBack + 0xf54))) M s6p_rom)
    /\ getr R' 21 = zw 0 /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold cl_R16. symex_pc_lit.
  symex DPSImg.psegsS clF16_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x6d8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.



Lemma cl16_ret : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte hb : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 9 = zw bits -> getr R 10 = zw n ->
  getr R 8 = zw (hb + 2) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= hb <= 7 -> hb <= bits < hb + 2 -> 0 < n < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_R16) M s6p_rom)
                (mkst R' (zw cl_E16) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 9 = zw (bits + 8)
    /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [9; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte hb H2 H18 H21 H9 H10 H8 HFR HFRa Hh Hhb Hb Hn Hnx Hby DnF Cnx Cby WN.
  unfold cl_R16, cl_E16. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex DPSImg.psegsS clE16_C 30%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat); (9, EVar 34%nat); (10, EVar 35%nat); (8, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 15); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; hold; bits; n; hb + 2; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x6d8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-16R" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A0; rewrite A0; rewrite Sll, Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A0; rewrite A0; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (9%bv : reg) as A0; rewrite A0; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A0; rewrite A0; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.



Definition clK16_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0x7b4))] [].
 
Lemma ib_prev_ofs : forall h, 1 <= h < 2 ^ 31 -> (h * 2 ^ 32 + -4294967296) mod 2 ^ 64 / 2 ^ 31 = 2 * (h - 1).
Proof.
  intros h Hh. replace (h * 2 ^ 32 + -4294967296) with (2 * (h - 1) * 2 ^ 31) by lia.
  rewrite Z.mod_small by lia. apply Z.div_mul. lia.
Qed.
 
Lemma ib_prev_ofs14 : forall h, 1 <= h < 2 ^ 31 -> ((h + -1) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 31 = 2 * (h - 1).
Proof.
  intros h Hh. replace ((h + -1) * 2 ^ 32) with (2 * (h - 1) * 2 ^ 31) by lia.
  rewrite Z.mod_small by lia. apply Z.div_mul. lia.
Qed.
Lemma ib_prev_ofs14' : forall h, 1 <= h < 2 ^ 31 -> ((h - 1) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 31 = 2 * (h - 1).
Proof.
  intros h Hh. replace ((h - 1) * 2 ^ 32) with (2 * (h - 1) * 2 ^ 31) by lia.
  rewrite Z.mod_small by lia. apply Z.div_mul. lia.
Qed.
Lemma cl16_fin : forall (M : word -> option byte) (R : bvmap 5 word) (FR S OUT hold bits hb h prev : Z),
  getr R 2 = zw FR ->
  getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 25 = zw hb ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= OUT < 2 ^ 64 ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= hb <= 7 -> hb + 2 <= bits < 64 -> 0 < h < 320 -> 0 <= prev < 65536 ->
  cell DPSImg.psegsS M (S + 156) 4 h -> cell DPSImg.psegsS M (S + 168 + 2 * (h - 1)) 2 prev ->
  cell DPSImg.psegsS M (FR + 16) 8 OUT ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_E16) M s6p_rom) (mkst R' (zw cl_K) M s6p_rom)
    /\ getr R' 10 = zw prev /\ getr R' 13 = zw (3 + (hold / 2 ^ hb) mod 2 ^ 2)
    /\ getr R' 18 = zw (hold / 2 ^ hb / 2 ^ 2) /\ getr R' 22 = zw (bits - hb - 2) /\ getr R' 9 = zw OUT
    /\ (forall q, reg_in q [9; 10; 13; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S OUT hold bits hb h prev H2 H26 H23 H18 H21 H24 HFR HFRa HOUT HS HS2 HSa Hh Hhb Hb Hhv Hpv
    C140 Cpv C16.
  unfold cl_E16, cl_K. symex_pc_lit.
  assert (P0 : 0 < 2 ^ hb) by (apply Z.pow_pos_nonneg; lia).
  assert (Srl : zalu ALU_SRL hold hb = hold / 2 ^ hb) by (apply zalu_srl_small; lia).
  assert (Dv : 0 <= hold / 2 ^ hb < 2 ^ 64) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]).
  symex DPSImg.psegsS clK16_C 30%nat [false] [RVal (EVar 36%nat); RVal (EVar 39%nat); RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168)); (18, EVar 33%nat); (22, EVar 34%nat); (25, EVar 35%nat);
     (2, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 8); (36%nat, 320); (37%nat, 65536); (38%nat, 2^63);
     (39%nat, 2^64)]
    NoRegions [S; hold; bits; hb; h; prev; FR; OUT] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x758))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?(ib_prev_ofs h), ?(ib_prev_ofs14 h), ?(ib_prev_ofs14' h) by lia.
  all: try (replace (S + 2 * (h - 1) + 168) with (S + 168 + 2 * (h - 1)) by lia).
  all: try side.
  all: try (unfold cell in Cpv; eexists; split;
            [exact Cpv | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-16F" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; rewrite ?Srl; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (18%bv : reg) as A0; rewrite A0; rewrite ?Srl; first [reflexivity | f_equal; lia]|].
  split; [symex_reg HR (22%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (9%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.



Definition itD16_C : cfg := CFG [] [] [] [pcb_disp] [].
Lemma cl16_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP OUT hold bits hb : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 25 = zw hb ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 <= OUT < 2 ^ 64 ->
  0 <= hold < 2 ^ 64 -> 0 <= hb <= 7 -> hb <= bits < 64 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPSImg.psegsS M (S + 156) 4 0 -> cell DPSImg.psegsS M (FR + 16) 8 OUT -> cell DPSImg.psegsS M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_E16) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrPS.a_inflateBack_9))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 9 = zw OUT /\ getr R' 10 = zw BAD
    /\ getr R' 18 = zw (hold / 2 ^ hb) /\ getr R' 22 = zw (bits - hb)
    /\ (forall q, reg_in q [9; 10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP OUT hold bits hb H2 H26 H27 H18 H21 H24 HFR HFRa HS HSa HZ HZa HOUT Hh Hhb Hb D1 D2
    C140 C16 Cbad WZ WM.
  unfold cl_E16, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  assert (Srl : zalu ALU_SRL hold hb = hold / 2 ^ hb) by (apply zalu_srl_small; lia).
  symex DPSImg.psegsS itD16_C 30%nat [true] [RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (25, EVar 36%nat); (27, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 8); (37%nat, 2^63); (38%nat, 2^64)]
    NoRegions [FR; S; hold; bits; hb; ZP; OUT] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x758))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-16B" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (9%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A0; rewrite A0; rewrite ?Srl; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
