(* E24b, IbA_Tab1 (       ): inflateBack's TABLE arm, the header (          0x1a4; NEEDBITS(14) loop 0x1b0-0x1f8
   with PULL; the counts and the "too many" check at 0x1fc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
Import ListNotations.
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

(* the code points: NEEDBITS(14)'s head, in()'s return, the decode, the order loop's head *)
Definition tab_H : Z := (addr! (AddrU.f_inflateBack + 0x1a0)).
Definition tab_R : Z := (addr! (AddrU.f_inflateBack + 0x1b4)).
Definition tab_E : Z := (addr! (AddrU.f_inflateBack + 0x1ec)).
Definition tab_O : Z := (addr! (AddrU.f_inflateBack + 0x238)).
Definition itH_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x1a0))] [].
Definition itE_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x1ec))] [].
Definition itO_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x238))] [].
Definition itD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition itI_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition itF_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

(** bits >= 14 at the arm: straight to the decode *)
Lemma tab_skip : forall (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 25 = zw bits -> 14 <= bits < 64 ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TABLE)) M s6u_rom) (mkst R' (zw tab_E) M s6u_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R bits H24 Hb.
  unfold pcb_arm, tab_E. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex s6u_segs itE_C 5%nat [true] (@nil (option expr)) [(25, EVar 32%nat)] [(32%nat, 64)]
    NoRegions [bits] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x194))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits <= 13: to the loop head (a1 = bits) *)
Lemma tab_head : forall (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 25 = zw bits -> 0 <= bits <= 13 ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TABLE)) M s6u_rom) (mkst R' (zw tab_H) M s6u_rom)
    /\ getr R' 11 = zw bits /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R bits H24 Hb.
  unfold pcb_arm, tab_H. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex s6u_segs itH_C 5%nat [false] (@nil (option expr)) [(25, EVar 32%nat)] [(32%nat, 14)]
    NoRegions [bits] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x194))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop: one byte from next, back to the head (bits <= 5) *)
Lemma tab_step_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 11 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_H) M s6u_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 11 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H8 H24 H11 H10 H9 HFR HFRa Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex s6u_segs itH_C 20%nat [true; true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (11, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1a0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's last byte (6 <= bits <= 13): to the decode *)
Lemma tab_step_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 11 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_H) M s6u_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H8 H24 H11 H10 H9 HFR HFRa Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold tab_H, tab_E. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 13) by lia.
  symex s6u_segs itE_C 20%nat [true; true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (11, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^13); (35%nat, 14); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1a0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = 0 at the head: up to in()'s entry (ra = 0x1c4, s2 = bits) *)
Lemma tab_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 11 = zw bits -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits < 14 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw tab_H) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw tab_R /\ getr R' 18 = zw bits
    /\ (forall q, reg_in q [1; 10; 11; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H11 H10 H21 HFR HFRa Hb HCP CCP.
  unfold tab_H, tab_R. symex_pc_lit.
  symex s6u_segs itI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (11, EVar 33%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 14); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1a0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma tab_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw tab_R) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_R. symex_pc_lit.
  symex s6u_segs itF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes: the byte, back to the head (bits <= 5, from s2) *)
Lemma tab_ret_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 18 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_R) M s6u_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 11 = zw (bits + 8)
    /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H8 H24 H18 H10 H9 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex s6u_segs itH_C 20%nat [false; true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (18, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma tab_ret_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 18 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_R) M s6u_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H8 H24 H18 H10 H9 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_E. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 13) by lia.
  symex s6u_segs itE_C 20%nat [false; true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (18, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^13); (35%nat, 14); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
