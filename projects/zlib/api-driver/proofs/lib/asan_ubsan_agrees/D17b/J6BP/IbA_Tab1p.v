(* ZIB_P, IbA_Tab1p (mmap-port): the P twin of              (       ), re-cut on the plain image's code: inflateBack's
   TABLE arm, the header (            the arm +0x18c; NEEDBITS(14)'s loop head +0x1cc, a0 = bits, s0 its copy, s9 = in()'s
   descriptor from FR + 120; the byte at +0x1a0; in() at +0x1dc, its return +0x1e0; on to the counts at +0x258). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the code points: NEEDBITS(14)'s head, in()'s return, the counts *)
Definition tab_H : Z := (addr! (AddrP.f_inflateBack + 0x1bc)).
Definition tab_R : Z := (addr! (AddrP.f_inflateBack + 0x1d0)).
Definition tab_E : Z := (addr! (AddrP.f_inflateBack + 0x248)).
Definition itH_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x1bc))] [].
Definition itE_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x248))] [].
Definition itD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition itI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition itF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** bits >= 14 at the arm: s9 = in()'s descriptor, straight to the counts *)
Lemma tab_skip : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 22 = zw bits -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 14 <= bits < 64 ->
  0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  (* zlib 1.4 (                 , STATEMENT EDIT, the 1.4 code +0x17c .. +0x248): the arm sets s9 = 19 (`li s9,19`);
     in()'s descriptor is no longer kept in s9, each in() call reloads it from 120(sp) (+0x1c8) *)
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw tab_E) M s6p_rom)
    /\ getr R' 25 = zw 19 /\ (forall q, reg_in q [10; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H21 HFR HFRa Hb HCP C120.
  unfold pcb_arm, tab_E. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex DPImg.psegs itE_C 5%nat [true] (@nil (option expr)) [(2, EVar 32%nat); (22, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 64)]
    NoRegions [FR; CP; bits] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x17c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits <= 13: to the loop head (a0 = bits, s9 = in()'s descriptor) *)
Lemma tab_head : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 22 = zw bits -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits <= 13 ->
  0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw tab_H) M s6p_rom)
    /\ getr R' 10 = zw bits /\ getr R' 25 = zw 19 /\ (forall q, reg_in q [10; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H21 HFR HFRa Hb HCP C120.
  unfold pcb_arm, tab_H. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex DPImg.psegs itH_C 6%nat [false] (@nil (option expr)) [(2, EVar 32%nat); (22, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 14)]
    NoRegions [FR; CP; bits] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x17c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-HEAD" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop: one byte from next (have = s4 > 0), back to the head (bits <= 5) *)
Lemma tab_step_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_H) M s6p_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H18 H21 H10 H20 HFR HFRa Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex DPImg.psegs itH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (10, EVar 35%nat); (21, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1bc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STEPH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's last byte (6 <= bits <= 13): to the counts *)
Lemma tab_step_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_H) M s6p_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H18 H21 H10 H20 HFR HFRa Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold tab_H, tab_E. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 13) by lia.
  symex DPImg.psegs itE_C 20%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (10, EVar 35%nat); (21, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^13); (35%nat, 14); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1bc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STEPE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = 0 at the head: up to in()'s entry (a0 = s9, a1 = &next, ra = +0x1e0, s0 = bits) *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x1bc .. + 0x1cc: `mv s0,a0; bnez s5;
   add a1,sp,128; ld a0,120(sp); jalr s7`): in()'s descriptor is loaded from the frame cell FR + 120 at the call
   (1.3.1 kept it in s9; s9 is 19 in this arm at 1.4) *)
Lemma tab_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 10 = zw bits -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  cell DPImg.psegs M (FR + 120) 8 CP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits < 14 -> 0 < CP < 2 ^ 63 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw tab_R /\ getr R' 8 = zw bits
    /\ (forall q, reg_in q [1; 8; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H10 H20 H22 C120 HFR HFRa Hb HCP.
  unfold tab_H, tab_R. symex_pc_lit.
  symex DPImg.psegs itI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 14); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1bc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CALL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: have = s4 = 0, to in_fail (+0xf08) *)
Lemma tab_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ getr R' 21 = zw 0 /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_R. symex_pc_lit.
  symex DPImg.psegs itF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RFAIL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() served n > 0 bytes: have = n, the byte, back to the head (bits <= 5, from s0) *)
Lemma tab_ret_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_R) M s6p_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H18 H21 H8 H10 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex DPImg.psegs itH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RETH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma tab_ret_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_R) M s6p_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H18 H21 H8 H10 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_E. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 13) by lia.
  symex DPImg.psegs itE_C 20%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^13); (35%nat, 14); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RETE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
