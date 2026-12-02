(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p.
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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

 
Definition sto_H : Z := (addr! (AddrPS.f_inflateBack + 0x224)).
Definition sto_R : Z := (addr! (AddrPS.f_inflateBack + 0x238)).
Definition sto_E : Z := (addr! (AddrPS.f_inflateBack + 0x328)).
Definition sto_L : Z := (addr! (AddrPS.f_inflateBack + 0x33c)).
Definition sto_C : Z := (addr! (AddrPS.f_inflateBack + 0x394)).
Definition isH_C : cfg := CFG [] [] [] [sto_H; sto_E] [].
Definition isL_C : cfg := CFG [] [] [] [sto_L] [].
Definition isC_C : cfg := CFG [] [] [] [sto_C] [].
Definition isD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition isI_C : cfg := CFG [] [] [ELit AddrPS.f_ib_in] [AddrPS.f_ib_in] [].
Definition isF_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xe94))] [].

Lemma land24 : forall x, 0 <= x < 32 -> Z.land x 24 = x - Z.land x 7.
Proof.
  intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
  revert Hn. generalize (Z.to_nat x). intros n Hn.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.

 


Lemma sto_bb_small : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits : Z),
  getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 32 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm STORED)) M s6p_rom) (mkst R' (zw sto_H) M s6p_rom)
    /\ getr R' 18 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 22 = zw (bits - Z.land bits 7)
    /\ getr R' 10 = zw (bits - Z.land bits 7)
    /\ (forall q, reg_in q [10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits H18 H21 Hh Hb.
  unfold pcb_arm, sto_H. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symex DPSImg.psegsS isH_C 10%nat [false] (@nil (option expr)) [(18, EVar 33%nat); (22, EVar 34%nat)]
    [(33%nat, 2^64); (34%nat, 32)] NoRegions [0; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x1dc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBS" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  assert (L24 : Z.land bits 24 = bits - Z.land bits 7) by (apply land24; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A, L24; reflexivity| fr_done Hfr].
Qed.

 
Lemma sto_bb_big : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits : Z),
  getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 <= hold < 2 ^ 64 -> 32 <= bits < 64 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm STORED)) M s6p_rom) (mkst R' (zw sto_E) M s6p_rom)
    /\ getr R' 18 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 22 = zw (bits - Z.land bits 7)
    /\ (forall q, reg_in q [10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits H18 H21 Hh Hb.
  unfold pcb_arm, sto_E. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symex DPSImg.psegsS isH_C 10%nat [true] (@nil (option expr)) [(18, EVar 33%nat); (22, EVar 34%nat)]
    [(33%nat, 2^64); (34%nat, 64)] NoRegions [0; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x1dc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBB" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split.
  { symex_reg HR (22%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  fr_done Hfr.
Qed.

 
Lemma sto_step_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_H) M s6p_rom)
                (mkst R' (zw sto_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H18 H21 H10 H20 HFR Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold sto_H. symex_pc_lit.
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  symex DPSImg.psegsS isH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (10, EVar 35%nat); (21, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^16); (35%nat, 17); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x224))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

 
Lemma sto_step_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw 24 -> getr R 10 = zw 24 -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ 24 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_H) M s6p_rom)
                (mkst R' (zw sto_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ 24) /\ getr R' 22 = zw 32 /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold have nx byte H2 H18 H21 H10 H20 HFR Hh Hhv Hnx Hby HnF Cnx Cby WN.
  unfold sto_H, sto_E. symex_pc_lit.
  symex DPSImg.psegsS isH_C 20%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, ELit 24); (10, ELit 24); (21, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^24); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; 0; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x224))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

 
Lemma sto_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 10 = zw bits -> getr R 21 = zw 0 -> cell DPSImg.psegsS M (FR + 120) 8 CP ->
  getr R 23 = zw AddrPS.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits < 32 -> 0 < CP < 2 ^ 63 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_H) M s6p_rom) (mkst R' (zw AddrPS.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw sto_R /\ getr R' 8 = zw bits
    /\ (forall q, reg_in q [1; 8; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H10 H20 C120 H22 HFR HFRa Hb HCP.
  unfold sto_H, sto_R. symex_pc_lit.
  symex DPSImg.psegsS isI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (21, ELit 0); (23, ELit AddrPS.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 32); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x224))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CALL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

 
Lemma sto_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_R) M s6p_rom) (mkst R' (zw (addr! (AddrPS.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_R. symex_pc_lit.
  symex DPSImg.psegsS isF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x238))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RF" G end.
  exists R'. split; [exact Hms| fr_done Hfr].
Qed.

 
Lemma sto_ret_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_R) M s6p_rom)
                (mkst R' (zw sto_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H18 H21 H8 H10 HFR Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold sto_R, sto_H. symex_pc_lit.
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  symex DPSImg.psegsS isH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^16); (35%nat, 17); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x238))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

 
Lemma sto_ret_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw 24 -> getr R 8 = zw 24 -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ 24 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_R) M s6p_rom)
                (mkst R' (zw sto_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ 24) /\ getr R' 22 = zw 32 /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold n nx byte H2 H18 H21 H8 H10 HFR Hh Hn Hnx Hby HnF Cnx Cby WN.
  unfold sto_R, sto_E. symex_pc_lit.
  symex DPSImg.psegsS isH_C 20%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, ELit 24); (8, ELit 24); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^24); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; 0; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x238))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

 
Lemma sto_chk_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> 0 < FR < 2 ^ 63 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> cell DPSImg.psegsS M (FR + 88) 8 65535 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_E) M s6p_rom) (mkst R' (zw sto_L) M s6p_rom)
    /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold H2 H18 HFR Hh Hc C88.
  unfold sto_E, sto_L. symex_pc_lit.
  symex DPSImg.psegsS isL_C 10%nat [false] [RVal (ELit 65535)] [(2, EVar 32%nat); (18, EVar 33%nat)]
    [(32%nat, 2^63); (33%nat, 2^64)] NoRegions [FR; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x328))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHK" G end.
  exists R'. split; [exact Hms| fr_done Hfr].
Qed.

 
Lemma sto_chk_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 27 = zw ZP -> 0 < FR < 2 ^ 63 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
  (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 240 <= S) ->
  cell DPSImg.psegsS M (FR + 88) 8 65535 -> cell DPSImg.psegsS M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_E) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrPS.a_inflateBack_3))
                                              (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP hold H2 H26 H18 H9 HFR HS HSa HZ HZa Hh Hc HZF HZS HSF C88 Cbad WS WZ.
  unfold sto_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex DPSImg.psegsS isD_C 20%nat [true] [RVal (ELit 65535); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (27, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^63)]
    NoRegions [FR; S; hold; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x328))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHKB" G end.
  exists R'. split; [unfold BAD; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

 
Lemma sto_len : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> 0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 < CP < 2 ^ 63 -> hold mod 2 ^ 16 <> 0 -> (S + 112 <= FR \/ FR + 240 <= S) ->
  cell DPSImg.psegsS M (FR + 80) 8 CP ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_L) M s6p_rom)
                (mkst R' (zw sto_C) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) s6p_rom)
    /\ getr R' 8 = zw (hold mod 2 ^ 16) /\ getr R' 18 = zw CP
    /\ (forall q, reg_in q [8; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP hold H2 H26 H18 HFR HS HSa Hh HCP Hz HSF C80 WS.
  unfold sto_L, sto_C. symex_pc_lit.
  symex DPSImg.psegsS isC_C 10%nat [false] [RVal (EVar 35%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^63)] NoRegions [FR; S; hold; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x33c))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hz.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEN" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

 
Lemma sto_len0 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> 0 < FR < 2 ^ 63 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= hold < 2 ^ 64 -> hold mod 2 ^ 16 = 0 ->
  (S + 112 <= FR \/ FR + 240 <= S) -> cell DPSImg.psegsS M (FR + 64) 8 TYPE ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw sto_L) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16)))
                                              (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6p_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0 /\ getr R' 10 = zw TYPE
    /\ (forall q, reg_in q [8; 10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold H2 H26 H18 HFR HS HSa Hh Hz HSF C64 WS.
  unfold sto_L, pcb_disp. symex_pc_lit. unfold TYPE in C64.
  symex DPSImg.psegsS isD_C 20%nat [true] [RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64)] NoRegions [FR; S; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x33c))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hz.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEN0" G end.
  exists R'. split; [unfold TYPE; exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
