(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_Dist1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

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

 
Local Ltac ls_side TAB :=
  rewrite ?ls_idx0_probe, ?ls_idx0_probe' by (first [lia | nia]);
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits DPSImg.psegsS _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op DPSImg.psegsS _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val DPSImg.psegsS _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- _ => rewrite ?Z.mod_small by lia; lia
  end.

 
Definition dd_H : Z := (addr! (AddrPS.f_inflateBack + 0xbf8)).
Definition dd_B : Z := (addr! (AddrPS.f_inflateBack + 0xc10)).
Definition dd_R : Z := (addr! (AddrPS.f_inflateBack + 0xc08)).
Definition ddH_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xbf8))] [].
Definition ddB_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xc10))] [].
Definition ddI_C : cfg := CFG [] [] [ELit AddrPS.f_ib_in] [AddrPS.f_ib_in] [].
Definition ddF_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xe94))] [].

 


Lemma dd_hit1 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n bits hold db : Z) (tab : Z -> Z),
  getr R 19 = zw S -> getr R 22 = zw bits -> getr R 18 = zw hold ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell DPSImg.psegsS M (S + 140) 4 db -> cell DPSImg.psegsS M (S + 128) 8 A -> cells DPSImg.psegsS M A 4 4 n tab ->
  code_bits (tab (BITSv hold db)) <= bits ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_S) M s6p_rom) (mkst R' (zw dd_B) M s6p_rom)
    /\ getr R' 10 = zw A /\ getr R' 11 = zw db /\ getr R' 12 = zw (A + 4 * BITSv hold db)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold db)))
    /\ (forall q, reg_in q [10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n bits hold db tab H26 H21 H18 HS HS2 HSa HA HAn Hb Hh Hdb Hix C124 C112 TAB Hcb.
  unfold dd_S, dd_B. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold db))) as Rb.
  symex DPSImg.psegsS ddB_C 30%nat [true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (22, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 16); (36%nat, 2^63); (37%nat, 256)]
    NoRegions [S; bits; hold; db; A; code_bits (tab (BITSv hold db))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xb78))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDH1" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (25%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_miss1 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n bits hold db : Z) (tab : Z -> Z),
  getr R 19 = zw S -> getr R 22 = zw bits -> getr R 18 = zw hold ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell DPSImg.psegsS M (S + 140) 4 db -> cell DPSImg.psegsS M (S + 128) 8 A -> cells DPSImg.psegsS M A 4 4 n tab ->
  bits < code_bits (tab (BITSv hold db)) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_S) M s6p_rom) (mkst R' (zw dd_H) M s6p_rom)
    /\ getr R' 8 = zw bits /\ getr R' 10 = zw A /\ getr R' 11 = zw db /\ getr R' 12 = zw (A + 4 * BITSv hold db)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold db)))
    /\ (forall q, reg_in q [8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n bits hold db tab H26 H21 H18 HS HS2 HSa HA HAn Hb Hh Hdb Hix C124 C112 TAB Hcb.
  unfold dd_S, dd_H. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold db))) as Rb.
  symex DPSImg.psegsS ddH_C 30%nat [false]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (22, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 16); (36%nat, 2^63); (37%nat, 256)]
    NoRegions [S; bits; hold; db; A; code_bits (tab (BITSv hold db))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xb78))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDM1" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (8%bv : reg)|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (25%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_pull1_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
                           (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 11 = zw lb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 8 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 1 <= lb <= 15 -> 0 < have < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  BITSv (hold + byte * 2 ^ bits) lb < n -> (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPSImg.psegsS M A 4 4 n tab ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_H) M s6p_rom)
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
  symex DPSImg.psegsS ddB_C 40%nat [true; true]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (18, EVar 35%nat); (22, EVar 36%nat);
     (8, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
     (38%nat, 2^63); (39%nat, 256); (40%nat, 256)]
    NoRegions [FR; A; lb; hold; bits; have; nx; byte; code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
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

 
Lemma dd_pull1_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
                            (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 11 = zw lb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 8 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 1 <= lb <= 15 -> 0 < have < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  BITSv (hold + byte * 2 ^ bits) lb < n -> (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPSImg.psegsS M A 4 4 n tab ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  bits + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_H) M s6p_rom)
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
  symex DPSImg.psegsS ddH_C 40%nat [true; false]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (18, EVar 35%nat); (22, EVar 36%nat);
     (8, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
     (38%nat, 2^63); (39%nat, 256); (40%nat, 256)]
    NoRegions [FR; A; lb; hold; bits; have; nx; byte; code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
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

 
Lemma dd_call1 : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrPS.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPSImg.psegsS M (FR + 120) 8 CP ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_H) M s6p_rom) (mkst R' (zw AddrPS.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw dd_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold dd_H, dd_R. symex_pc_lit.
  symex DPSImg.psegsS ddI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrPS.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCL" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_ret1_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_R) M s6p_rom) (mkst R' (zw (addr! (AddrPS.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dd_R. symex_pc_lit.
  symex DPSImg.psegsS ddF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xc08))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dd_R_ret : ret_ok (zw dd_R).
Proof. unfold dd_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
