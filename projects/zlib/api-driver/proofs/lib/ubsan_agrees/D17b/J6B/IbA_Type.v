(* E24b, IbA_Type (       ): inflateBack's TYPE arm (          0x17c; the header at 0x538; the join at 0x948). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbCb6.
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

Definition ity_C : cfg := CFG [] [] [] [pcb_disp] [].
(* the NEEDBITS(3) segment ends at 0x574, where BITS(1) / BITS(2) are read *)
Definition ityn_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x560))] [].

(** last <> 0: BYTEBITS, mode = DONE, back to the dispatch *)
Lemma type_last_run : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits l : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 0 < l < 2 ^ 31 ->
  cell s6u_segs M (S + 12) 4 l -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)) s6u_rom).
Proof.
  intros M R FR S hold bits l H2 H26 H8 H24 HFR HFRa HS HSa Hh Hb Hl Cl Cbad WS.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold BAD in Cbad.
  symex s6u_segs ity_C 20%nat [false] [RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16208)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^31)]
    NoRegions [FR; S; hold; bits; l] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. unfold DONE. exact Hms.
Qed.

(* the same run, with its registers (     ) *)
Lemma type_last_regs : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits l : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 0 < l < 2 ^ 31 ->
  cell s6u_segs M (S + 12) 4 l -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)) s6u_rom)
    /\ getr R' 8 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 25 = zw (bits - Z.land bits 7)
    /\ getr R' 11 = zw DONE /\ (forall q, reg_in q [8; 11; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits l H2 H26 H8 H24 HFR HFRa HS HSa Hh Hb Hl Cl Cbad WS.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold BAD in Cbad.
  symex s6u_segs ity_C 20%nat [false] [RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16208)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^31)]
    NoRegions [FR; S; hold; bits; l] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  exists R'. split; [unfold DONE; exact Hms|].
  split.
  { symex_reg HR (8%bv : reg) as A. rewrite A, zalu_srl_small by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia).
    f_equal. rewrite L7, Z.shiftr_div_pow2 by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
  split.
  { symex_reg HR (25%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
Qed.

(** BITS(2) after DROPBITS(1), as the machine computes it (sll 61; srl 62) *)
Lemma bits12 : forall h, 0 <= h -> ((h * 2 ^ 61) mod 2 ^ 64) / 2 ^ 62 = (h / 2) mod 4.
Proof.
  intros h Hh. Z.div_mod_to_equations. nia.
Qed.
(* symex's own normal form of the same bits *)
Lemma bits12b : forall h, 0 <= h -> h mod 2 ^ 3 / 2 ^ 1 = (h / 2) mod 4.
Proof. intros h Hh. Z.div_mod_to_equations. nia. Qed.

(** last = 0, bits >= 3, BITS(2) after the last bit = 0 (stored): mode = STORED, DROPBITS(3) *)
Lemma type_stored_A : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 3 <= bits < 64 -> (hold / 2) mod 4 = 0 -> (S + 16 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 12) 4 0 -> cell s6u_segs M (FR + 8) 8 STORED ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                               (Z_to_le_bytes 4 STORED)) s6u_rom).
Proof.
  intros M R FR S hold bits H2 H26 H8 H24 H9 HFR HFRa HS HSa Hh Hb Ht HSF Cl Cst WS.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold STORED in Cst.
  assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 0) by (rewrite bits12b by lia; exact Ht).
  symex s6u_segs ity_C 20%nat [true; true; false; true] [RVal (ELit 0); RVal (ELit 16193); RVal (ELit 16193)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
    NoRegions [FR; S; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. exact Hms.
Qed.

(** t = 2: mode = TABLE *)
Lemma type_table_A : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 3 <= bits < 64 -> (hold / 2) mod 4 = 2 -> (S + 16 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 12) 4 0 ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                               (Z_to_le_bytes 4 TABLE)) s6u_rom).
Proof.
  intros M R FR S hold bits H2 H26 H8 H24 H9 HFR HFRa HS HSa Hh Hb Ht HSF Cl WS.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 2) by (rewrite bits12b by lia; exact Ht).
  symex s6u_segs ity_C 20%nat [true; true; true; false] [RVal (ELit 0); RVal (ELit 16196)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
    NoRegions [FR; S; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. exact Hms.
Qed.

(** t = 3: msg = "invalid block type", mode = BAD *)
Lemma type_bad_A : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 <= hold < 2 ^ 64 -> 3 <= bits < 64 -> (hold / 2) mod 4 = 3 -> (S + 16 <= FR \/ FR + 256 <= S) ->
  (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  cell s6u_segs M (S + 12) 4 0 -> cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom)
                (mkst R' (zw pcb_disp)
                   (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (ZP + 48))
                                   (Z_to_le_bytes 8 AddrU.a_inflateBack_5)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom).
Proof.
  intros M R FR S ZP hold bits H2 H26 H8 H24 H9 HFR HFRa HS HSa HZ HZa Hh Hb Ht HSF HZF HZS Cl CZ Cbad WS WZ.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold BAD in Cbad.
  assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 3) by (rewrite bits12b by lia; exact Ht).
  symex s6u_segs ity_C 20%nat [true; true; true; true] [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
    NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. exact Hms.
Qed.

(** t = 1: the fixed tables (lencode / distcode = infback.c's lenfix / distfix, lenbits 9 / distbits 5), mode = LEN *)
Lemma type_fixed_A : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 3 <= bits < 64 -> (hold / 2) mod 4 = 1 -> (S + 144 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 12) 4 0 -> cell s6u_segs M (FR + 8) 8 STORED ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom)
                (mkst R' (zw pcb_disp)
                   (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                      (zw (S + 120)) (Z_to_le_bytes 8 AddrU.d_infback__fixedtables__lenfix))
                      (zw (S + 128)) (Z_to_le_bytes 8 AddrU.d_infback__fixedtables__distfix))
                      (zw (S + 136)) (Z_to_le_bytes 8 (5 * 2 ^ 32 + 9))) (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6u_rom).
Proof.
  (* zlib 1.4 (                 ): the fixed tables are set by a CALL to inflate_fixed(state) (+ 0x588; UBSan's null
     and 8-alignment checks on state, then the three stores); the frame no longer holds the 5 * 2^32 + 9 spill at
     FR + 0, so that premise is gone (STATEMENT CHANGE: one premise fewer; the 1.4 code at + 0x578 .. + 0x598) *)
  intros M R FR S hold bits H2 H26 H8 H24 H9 HFR HFRa HS HSa Hh Hb Ht HSF Cl Cst WS WS2.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold STORED in Cst.
  assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 1) by (rewrite bits12b by lia; exact Ht).
  assert (HS8 : S mod 8 = 0).
  { apply Z.mod_divide in HSa; [|lia]. destruct HSa as [k Hk]. rewrite Hk.
    replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia. }
  assert (HS7 : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
  symex s6u_segs ity_C 45%nat [true; true; false; false; false; false]
    [RVal (ELit 0); RVal (ELit 16193); RVal (ELit 16200)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
    NoRegions [FR; S; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (rewrite HS7; reflexivity).
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "TYPEFIXED14 LEFT" G end.
  exists R'. exact Hms.
Qed.

(** NEEDBITS(3) with bits <= 2 and have > 0: one byte from next (no in()) *)
Lemma type_need_B : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (S + 12) 4 0 -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom)
                (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x560))) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1)))
                      s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte H2 H26 H8 H24 H10 H9 HFR HFRa HS HSa Hh Hb Hhv Hnx Hby HnF Cl Cnx Cby WN.
  unfold pcb_arm. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  assert (Hh2 : hold < 4) by (assert (2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia); lia).
  symex s6u_segs ityn_C 20%nat [true; false; true; false] [RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; S; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  assert (P4 : 2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  split; [symex_reg HR (8%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal;
          assert (Hb3 : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct Hb3 as [-> | [-> | ->]]; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** NEEDBITS(3) with bits <= 2 and have = 0: up to in()'s entry (a0 = in_desc, a1 = &next, ra = 0x54c) *)
Definition itc_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Lemma type_need_C1 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 25 = zw bits -> getr R 10 = zw 0 -> getr R 9 = zw 2 ->
  getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= bits <= 2 -> 0 < CP < 2 ^ 63 ->
  cell s6u_segs M (S + 12) 4 0 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw (addr! (AddrU.f_inflateBack + 0x538))
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP bits H2 H26 H24 H10 H9 H21 HFR HFRa HS HSa Hb HCP Cl CCP.
  unfold pcb_arm. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  symex s6u_segs itc_C 20%nat [true; false; false] [RVal (ELit 0); RVal (EVar 35%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (25, EVar 34%nat); (10, ELit 0); (9, ELit 2); (22, ELit AddrU.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 3); (35%nat, 2^63)]
    NoRegions [FR; S; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** after in() served n > 0 bytes (next = INP): the byte read, up to 0x574 *)
Lemma type_need_C2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 10 = zw n -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (addr! (AddrU.f_inflateBack + 0x538))) M s6u_rom)
                (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x560))) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1)))
                      s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H8 H24 H10 H9 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  symex_pc_lit.
  assert (Hh2 : hold < 4) by (assert (2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia); lia).
  symex s6u_segs ityn_C 20%nat [false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x538))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  assert (P4 : 2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  split; [symex_reg HR (8%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal;
          assert (Hb3 : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct Hb3 as [-> | [-> | ->]]; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0 at 0x54c: to the in_fail exit *)
Definition itf_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].
Lemma type_need_C0 : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw (addr! (AddrU.f_inflateBack + 0x538))) M s6u_rom)
                (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. symex_pc_lit.
  symex s6u_segs itf_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x538))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** ** The switch after NEEDBITS(3), from 0x574 (bits >= 3): last = BITS(1), then BITS(2) picks the mode *)
Section Switch.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold bits : Z).
  Hypotheses (H2 : getr R 2 = zw FR) (H26 : getr R 19 = zw S) (H8 : getr R 8 = zw hold) (H24 : getr R 25 = zw bits)
             (H9 : getr R 9 = zw 2) (HFR : 0 < FR < 2 ^ 63) (HFRa : FR mod 16 = 0) (HS : 0 < S < 2 ^ 63)
             (HSa : S mod 16 = 0) (Hh : 0 <= hold < 2 ^ 64) (Hb : 3 <= bits < 64)
             (HSF : S + 144 <= FR \/ FR + 256 <= S)
             (WS : forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None).
  Definition sw_pc : Z := (addr! (AddrU.f_inflateBack + 0x560)).

  Lemma type_sw_stored : (hold / 2) mod 4 = 0 -> cell s6u_segs M (FR + 8) 8 STORED ->
    exists R', msteps s6u_segs (mkst R (zw sw_pc) M s6u_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 STORED)) s6u_rom)
      /\ getr R' 8 = zw (hold / 2 ^ 3) /\ getr R' 25 = zw (bits - 3) /\ getr R' 11 = zw STORED
      /\ (forall q, reg_in q [8; 11; 12; 25]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Ht Cst. unfold sw_pc, pcb_disp. symex_pc_lit. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 0) by (rewrite bits12b by lia; exact Ht).
    symex s6u_segs ity_C 20%nat [false; true] [RVal (ELit 16193); RVal (ELit 16193)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x560))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
  Qed.

  Lemma type_sw_table : (hold / 2) mod 4 = 2 ->
    exists R', msteps s6u_segs (mkst R (zw sw_pc) M s6u_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 TABLE)) s6u_rom)
      /\ getr R' 8 = zw (hold / 2 ^ 3) /\ getr R' 25 = zw (bits - 3) /\ getr R' 11 = zw TABLE
      /\ (forall q, reg_in q [8; 11; 12; 25]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Ht. unfold sw_pc, pcb_disp. symex_pc_lit.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 2) by (rewrite bits12b by lia; exact Ht).
    symex s6u_segs ity_C 20%nat [true; false] [RVal (ELit 16196)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x560))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  Qed.

  (* zlib 1.4 (                 ): as type_fixed_A: the tables are set by a call to inflate_fixed(state); the frame has no
     5 * 2^32 + 9 spill at FR + 0, so that premise is gone (STATEMENT CHANGE: one premise fewer) *)
  Lemma type_sw_fixed : (hold / 2) mod 4 = 1 -> cell s6u_segs M (FR + 8) 8 STORED ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
    exists R', msteps s6u_segs (mkst R (zw sw_pc) M s6u_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                        (zw (S + 120)) (Z_to_le_bytes 8 AddrU.d_infback__fixedtables__lenfix))
                        (zw (S + 128)) (Z_to_le_bytes 8 AddrU.d_infback__fixedtables__distfix))
                        (zw (S + 136)) (Z_to_le_bytes 8 (5 * 2 ^ 32 + 9))) (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6u_rom)
      /\ getr R' 8 = zw (hold / 2 ^ 3) /\ getr R' 25 = zw (bits - 3) /\ getr R' 11 = zw LEN
      (* zlib 1.4 (                 , STATEMENT EDIT, a 1.4 code fact): the call writes ra, parks a0 (have) in s2 and
         brings it back, and inflate_fixed may use the caller-saved temporaries; so a0 is stated apart and the clobber
         list is the caller-saved set plus s0 / s2 / s9 (1.3.1: [8; 11; 12; 25]) *)
      /\ getr R' 10 = getr R 10
      /\ (forall q, reg_in q [1; 5; 6; 7; 8; 10; 11; 12; 13; 14; 15; 16; 17; 18; 25; 28; 29; 30; 31]%bv = false
                    -> getr R' q = getr R q).
  Proof.
    intros Ht Cst WS2. unfold sw_pc, pcb_disp. symex_pc_lit. unfold STORED in Cst.
    assert (H10 : getr R 10 = zw (bv_unsigned (getr R 10)))
      by (first [symmetry; apply Z_to_bv_bv_unsigned | unfold zw; symmetry; apply Z_to_bv_bv_unsigned]).
    assert (B10 : 0 <= bv_unsigned (getr R 10) < 2 ^ 64)
      by (pose proof (bv_unsigned_in_range _ (getr R 10)) as X; unfold bv_modulus in X; exact X).
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 1) by (rewrite bits12b by lia; exact Ht).
    assert (HS8 : S mod 8 = 0).
    { pose proof HSa as HSa'. apply Z.mod_divide in HSa'; [|lia]. destruct HSa' as [k Hk]. rewrite Hk.
      replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia. }
    assert (HS7 : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
    symex s6u_segs ity_C 45%nat [false; false; false; false] [RVal (ELit 16193); RVal (ELit 16200)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2); (10, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^64)]
      NoRegions [FR; S; hold; bits; bv_unsigned (getr R 10)] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x560))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (rewrite HS7; reflexivity).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SWFIXED14 LEFT" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; first [exact A | rewrite A; reflexivity | rewrite A; symmetry; exact H10]|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity
          | match type of Hfr with ?T => idtac "SWFIXED14 Hfr" T end; fail].
  Qed.

  Lemma type_sw_bad : (hold / 2) mod 4 = 3 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
    (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
    cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    exists R', msteps s6u_segs (mkst R (zw sw_pc) M s6u_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (ZP + 48))
                                     (Z_to_le_bytes 8 AddrU.a_inflateBack_5)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
      /\ getr R' 8 = zw (hold / 2 ^ 3) /\ getr R' 25 = zw (bits - 3) /\ getr R' 11 = zw BAD
      /\ (forall q, reg_in q [8; 11; 12; 25]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Ht HZ HZa HZF HZS CZ Cbad WZ. unfold sw_pc, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 3) by (rewrite bits12b by lia; exact Ht).
    symex s6u_segs ity_C 20%nat [true; true] [RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x560))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  Qed.
End Switch.

(** last = 0, bits >= 3: straight to the switch (only a1 written) *)
Lemma type_to_sw : forall (M : word -> option byte) (R : bvmap 5 word) (S bits : Z),
  getr R 19 = zw S -> getr R 25 = zw bits -> getr R 9 = zw 2 -> 0 < S < 2 ^ 63 -> 3 <= bits < 64 ->
  cell s6u_segs M (S + 12) 4 0 ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw sw_pc) M s6u_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S bits H26 H24 H9 HS Hb Cl.
  unfold pcb_arm, sw_pc. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  symex s6u_segs ityn_C 10%nat [true; true] [RVal (ELit 0)]
    [(19, EVar 32%nat); (25, EVar 33%nat); (9, ELit 2)] [(32%nat, 2^63); (33%nat, 64)]
    NoRegions [S; bits] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x16c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** ** The model side: one back_step at TYPE *)
(* BITSv's mask on a non-negative hold *)
Lemma land_wrap32_ones : forall x k, 0 <= x -> 0 <= k <= 32 -> Z.land (wrap32 x) (Z.ones k) = x mod 2 ^ k.
Proof.
  intros x k Hx Hk. unfold wrap32.
  replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite <- Z.land_assoc, (Z.land_comm (Z.ones 32)), (Z.land_ones (Z.ones k) 32) by lia.
  rewrite Z.mod_small.
  - apply Z.land_ones. lia.
  - rewrite Z.ones_equiv. pose proof (Z.pow_le_mono_r 2 k 32 ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)). lia.
Qed.

(* NEEDBITS(3): nothing to do at bits >= 3; one byte at bits < 3 (one byte always suffices) *)
Lemma needbits3_noop : forall w : iw, 3 <= ir_bits (w_r w) -> NEEDBITS 3 w = ARun tt w.
Proof.
  intros w Hb. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [lia|]. reflexivity.
Qed.
(* pull1 (PULLBYTE's run) lives in IbLib6 *)
Lemma pullbyte_run : forall w : iw, ir_have (w_r w) <> 0 -> PULLBYTE w = ARun tt (pull1 w).
Proof.
  intros w Hh. unfold PULLBYTE. cbv zeta. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [contradiction|].
  reflexivity.
Qed.
Lemma needbits3_pull : forall w : iw, 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) <> 0 ->
  NEEDBITS 3 w = ARun tt (pull1 w).
Proof.
  intros w Hb Hh. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [|lia]. cbv beta iota.
  rewrite (pullbyte_run w Hh). cbv beta iota.
  assert (B8 : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
    by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
  destruct (Z.ltb_spec (ir_bits (w_r (pull1 w))) 3) as [B'|B']; [lia|]. reflexivity.
Qed.
Lemma needbits3_leave : forall w : iw, 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) = 0 ->
  NEEDBITS 3 w = ALeave w.
Proof.
  intros w Hb Hh. unfold NEEDBITS. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) 3) as [B|B]; [|lia]. cbv beta iota.
  unfold PULLBYTE at 1. cbv zeta. rewrite Hh. reflexivity.
Qed.

(* the header bits after NEEDBITS(3): last = BITS(1), then BITS(2) = t picks the mode *)
Definition type_post_s (t : Z) (s : inflate_state) : inflate_state :=
  if t =? 0 then iset_mode s STORED
  else if t =? 1 then iset_mode (fixedtables s) LEN
  else if t =? 2 then iset_mode s TABLE
  else iset_mode s BAD.
Definition type_post_c (t : Z) (c : icall) : icall :=
  if t =? 0 then c else if t =? 1 then c else if t =? 2 then c else icset_msg c MSG_invalid_block_type.

Lemma back_type_am_hdr : forall w w1 : iw,
  is_last (w_s w) = 0 -> NEEDBITS 3 w = ARun tt w1 ->
  3 <= ir_bits (w_r w1) < 2 ^ 31 -> 0 <= ir_hold (w_r w1) < 2 ^ 64 ->
  exists w', back_type_am w = ARun tt w'
    /\ w_c w' = type_post_c ((ir_hold (w_r w1) / 2) mod 4) (w_c w1)
    /\ w_s w' = type_post_s ((ir_hold (w_r w1) / 2) mod 4) (iset_last (w_s w1) (ir_hold (w_r w1) mod 2))
    /\ ir_hold (w_r w') = ir_hold (w_r w1) / 8 /\ ir_bits (w_r w') = ir_bits (w_r w1) - 3
    /\ ir_next (w_r w') = ir_next (w_r w1) /\ ir_have (w_r w') = ir_have (w_r w1)
    /\ ir_put (w_r w') = ir_put (w_r w1) /\ ir_left (w_r w') = ir_left (w_r w1).
Proof.
  intros w w1 Hl HN Hb Hh.
  assert (T1 : BITSv (ir_hold (w_r w1)) 1 = ir_hold (w_r w1) mod 2).
  { unfold BITSv. replace (InflateFast.zmask 1) with (Z.ones 1) by reflexivity. rewrite land_wrap32_ones by lia. reflexivity. }
  assert (T2 : BITSv (Z.shiftr (ir_hold (w_r w1)) 1) 2 = (ir_hold (w_r w1) / 2) mod 4).
  { unfold BITSv. replace (InflateFast.zmask 2) with (Z.ones 2) by reflexivity.
    rewrite land_wrap32_ones by (try apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  cbv beta iota delta [back_type_am abind gs].
  rewrite Hl. change (negb (0 =? 0)) with false. cbv beta iota.
  rewrite HN. cbv beta iota delta [BITS gr us ur DROPBITS aret].
  cbn [w_s w_c w_r wset_s wset_r iset_last irset_hold irset_bits ir_hold ir_bits].
  rewrite T1, T2.
  assert (Ht : 0 <= (ir_hold (w_r w1) / 2) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  assert (Hb1 : wrap32 (ir_bits (w_r w1) - 1) = ir_bits (w_r w1) - 1) by (apply wrap32_id; lia).
  rewrite Hb1.
  assert (Hb2 : wrap32 (ir_bits (w_r w1) - 1 - 2) = ir_bits (w_r w1) - 3) by (rewrite wrap32_id by lia; lia).
  set (t := (ir_hold (w_r w1) / 2) mod 4) in *.
  assert (Hc : t = 0 \/ t = 1 \/ t = 2 \/ t = 3) by lia.
  destruct Hc as [E|[E|[E|E]]]; rewrite E;
    cbv beta iota delta [Z.eqb Pos.eqb set_mode go_bad set_msg us uc abind type_post_s type_post_c];
    cbn [w_s w_c w_r wset_s wset_c wset_r irset_hold irset_bits ir_hold ir_bits ir_next ir_have ir_put ir_left];
    rewrite ?Hb2;
    (eexists; split; [reflexivity|]);
    cbn [w_s w_c w_r wset_s wset_c wset_r irset_hold irset_bits ir_hold ir_bits ir_next ir_have ir_put ir_left];
    (split; [reflexivity|]); (split; [reflexivity|]);
    (split; [rewrite Z.shiftr_shiftr, Z.shiftr_div_pow2 by lia; reflexivity|]);
    repeat split; first [reflexivity | rewrite Hb2; reflexivity].
Qed.

Lemma back_step_type_last : forall (b : ibst),
  is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) <> 0 ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  BOk bool true (bset_w b (wset_s (wset_r (b_w b)
                               (irset_bits (irset_hold (w_r (b_w b))
                                              (Z.shiftr (ir_hold (w_r (b_w b))) (Z.land (ir_bits (w_r (b_w b))) 7)))
                                           (wrap32 (ir_bits (w_r (b_w b)) - Z.land (ir_bits (w_r (b_w b))) 7))))
                             (iset_mode (w_s (b_w b)) DONE))).
Proof.
  intros b Hm Hl.
  (* back_type_am's run, alone *)
  assert (AM : back_type_am (b_w b) =
               ARun tt (wset_s (wset_r (b_w b)
                         (irset_bits (irset_hold (w_r (b_w b))
                                        (Z.shiftr (ir_hold (w_r (b_w b))) (Z.land (ir_bits (w_r (b_w b))) 7)))
                                     (wrap32 (ir_bits (w_r (b_w b)) - Z.land (ir_bits (w_r (b_w b))) 7))))
                       (iset_mode (w_s (b_w b)) DONE))).
  { unfold back_type_am. unfold abind at 1. unfold gs at 1. cbv beta iota.
    destruct (Z.eqb_spec (is_last (w_s (b_w b))) 0) as [E|E]; [contradiction|]. cbv beta iota.
    reflexivity. }
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|].
  cbn [lift_k]. rewrite AM. reflexivity.
Qed.

(* last = 0, bits < 3, have = 0: back_type_am leaves for input *)
Lemma back_type_am_leave : forall w : iw,
  is_last (w_s w) = 0 -> 0 <= ir_bits (w_r w) < 3 -> ir_have (w_r w) = 0 -> back_type_am w = ALeave w.
Proof.
  intros w Hl Hb Hh. cbv beta iota delta [back_type_am abind gs]. rewrite Hl. change (negb (0 =? 0)) with false.
  cbv beta iota. rewrite (needbits3_leave w Hb Hh). reflexivity.
Qed.
(* in() answering nothing leaves its ctx as it was *)
Lemma ib_in_fst_nil : forall c, snd (ZArmsGen.ib_in c) = [] -> fst (ZArmsGen.ib_in c) = c.
Proof. intros [[|] [|x bs]] H; cbn in H |- *; try reflexivity. discriminate H. Qed.

(* one back_step at TYPE from back_type_am's run: on a run; after in() served bs (the rerun on the refill); after
   in() answered nothing *)
Lemma back_step_type_run : forall (b : ibst) (w' : iw),
  is_mode (w_s (b_w b)) = TYPE -> back_type_am (b_w b) = ARun tt w' ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOk bool true (bset_w b w').
Proof.
  intros b w' Hm AM.
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. cbn [lift_k]. rewrite AM. reflexivity.
Qed.
Lemma back_step_type_refill : forall (b : ibst) (bs : list Z) (w' : iw),
  is_mode (w_s (b_w b)) = TYPE -> back_type_am (b_w b) = ALeave (b_w b) -> b_i b = (false, bs) -> bs <> [] ->
  back_type_am (refill (b_w b) bs) = ARun tt w' ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOk bool true (mkB w' (true, bs) (b_o b)).
Proof.
  intros b bs w' Hm AM Hbi Hne AM2.
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. destruct k as [|k]; [discriminate|].
  cbn [lift_k]. rewrite AM, Hbi.
  destruct bs as [|x bs']; [contradiction|]. cbn [ZArmsGen.ib_in].
  cbn [b_w]. rewrite AM2. reflexivity.
Qed.
Lemma back_step_type_null : forall (b : ibst),
  is_mode (w_s (b_w b)) = TYPE -> back_type_am (b_w b) = ALeave (b_w b) ->
  snd (ZArmsGen.ib_in (b_i b)) = [] ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  BOut bool (mkB (set_ret (null_in (b_w b)) Z_BUF_ERROR) (fst (ZArmsGen.ib_in (b_i b))) (b_o b)).
Proof.
  intros b Hm AM Hn.
  unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (TYPE =? TYPE) with true. cbv iota.
  unfold bseq, bbind, lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. cbn [lift_k]. rewrite AM.
  destruct (ZArmsGen.ib_in (b_i b)) as [i' bytes]. cbn [snd fst] in Hn |- *. subst bytes. reflexivity.
Qed.

(** ** The TYPE arm at last <> 0, over the walk's relation *)
Section ArmTypeLast.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac cwS H := try unfold IB_FRAME in *; apply cell_write_other; [exact H| ..]; rewrite ?length_Z_to_le_bytes; lia.

  Lemma type_arm_last : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> 0 < is_last (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ 64 -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    exists R' M', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hh Hb.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                   NI DNf DNZ DNS DNC DNW].
    clear DfZ DfC DfW DZC DZW DCW DIf DIZ DIC DIW OZ OC OW DNf DNZ DNC DNW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct HF as (F2 & F26 & F21 & F9 & F3 & F4). destruct HV as (V8 & V24 & V10 & V27 & V19).
    pose proof Mfr as Mfr'. destruct Mfr' as (Fsv & F136 & F80 & F88 & F72 & F64 & _).
    unfold IB_FRAME in *.
    destruct (type_last_regs M R (bc_sp v - 256) (bc_S v) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (is_last (w_s (b_w b))) F2 F26 V8 V24 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                ltac:(lia) CS3 Hh Hb Hl Mlast F64 ltac:(intros x Hx; apply MmS; lia))
      as (R' & MS & R8 & R24 & R11 & FRm).
    exists R', (wbytes M (zw (bc_S v + 8)) (Z_to_le_bytes 4 DONE)). split; [exact MS|].
    rewrite (back_step_type_last b Hm ltac:(lia)).
    assert (L7 : Z.land (ir_bits (w_r (b_w b))) 7 = ir_bits (w_r (b_w b)) mod 2 ^ 3)
      by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    assert (L7r : 0 <= Z.land (ir_bits (w_r (b_w b))) 7 <= ir_bits (w_r (b_w b)))
      by (rewrite L7; pose proof (Z.mod_pos_bound (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia));
          pose proof (Z.mod_le (ir_bits (w_r (b_w b))) (2 ^ 3) ltac:(lia) ltac:(lia)); lia).
    unfold ib_arm_post. cbn [b_w bset_w].
    split.
    { split; [intros x Hx; apply wbytes_grows, Hx|].
      intros x Hx1 Hx2 Hx3 Hx4 Hx5. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; lia. }
    split; [reflexivity|].
    split.
    { exists I0. constructor; cbn [b_w bset_w w_s w_r w_c wset_s wset_r iset_mode is_mode is_last is_wsize is_whave is_window
                                  irset_bits irset_hold ir_next ir_have b_i b_o].
      - intros x Hx. unfold ROD6_LO, ROD6_HI in Hx.
        rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes; lia). apply Mrod. unfold ROD6_LO, ROD6_HI. exact Hx.
      - apply cell_write_same; lia.
      - cwS Mlast.
      - cwS Mws.
      - cwS Mwh.
      - cwS Mwin.
      - apply cells_write_other; [exact Mwc| ..]; rewrite ?length_Z_to_le_bytes; lia.
      - destruct Mrng as (Mr0 & [H0|Mr]); [intros j Hj; lia|].
        apply cells_write_other; [exact Min| ..]; rewrite ?length_Z_to_le_bytes; lia.
      - cwS Mnx.
      - exact Mrng.
      - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
        split; [cwS Cinp|]. split; [cwS Cinn|]. split; [cwS Csrv|]. split; [cwS Ctot|]. split; [cwS Ccal|].
        split; [cwS Cstp| cwS Chh].
      - intros H. destruct (Minp H) as [Hl' Hc]. split; [exact Hl'|].
        apply cells_write_other; [exact Hc| ..]; rewrite ?length_Z_to_le_bytes; lia.
      - destruct Mzs as (Zm & Zs). split; [cwS Zm| cwS Zs].
      - intros H. unfold DONE, LEN in H. discriminate H.
      - destruct Mfr as (Gsv & G136 & G80 & G88 & G72 & G64 & G40 & G104 & G128 & G120 & G16 & G24 & G32 & G56 & G112
                         & G8 & G0 & G48 & G96).
        split.
        { intros q o Hin. pose proof (Gsv q o Hin) as Gq.
          assert (Ho : 152 <= o <= 248).
          { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as _ <-; lia|]). contradiction. }
          unfold IB_FRAME in *. cwS Gq. }
        unfold IB_FRAME in *.
        split; [cwS G136|]. split; [cwS G80|]. split; [cwS G88|]. split; [cwS G72|]. split; [cwS G64|].
        split; [cwS G40|]. split; [cwS G104|]. split; [cwS G128|]. split; [cwS G120|]. split; [cwS G16|].
        split; [cwS G24|]. split; [cwS G32|]. split; [cwS G56|]. split; [cwS G112|]. split; [cwS G8|].
        split; [exact I| split; [cwS G48 | cwS G96]].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      - intros x Hx. apply wbytes_grows, MmF, Hx.
      - intros x Hx. apply wbytes_grows, MmZ, Hx.
      - intros x Hx. apply wbytes_grows, MmS, Hx.
      - intros x Hx. apply wbytes_grows, MmW, Hx.
      - intros x Hx. apply wbytes_grows, MmC, Hx.
      - apply (ibarrs_same v (w_s (b_w b))); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |].
        arrs_w Marr. }
    split.
    { unfold IBFIX. rewrite !FRm by reflexivity.
      split; [exact F2|]. split; [exact F26|]. split; [exact F21|]. split; [exact F9|]. split; [exact F3| exact F4]. }
    split.
    { unfold IBVARS. cbn [w_r wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put ir_left].
      split; [exact R8|].
      split; [rewrite R24, wrap32_id by lia; reflexivity|].
      rewrite !FRm by reflexivity. split; [exact V10|]. split; [exact V27| exact V19]. }
    rewrite R11. reflexivity.
  Qed.
End ArmTypeLast.

(** ** The switch over the walk's relation: from 0x574 (bits >= 3, after NEEDBITS) to the dispatch, against
    back_type_am's header bits (back_type_am_hdr) *)
Section TypeJoin.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac mfw :=
    repeat (eapply ib_mframe_trans; [| apply ib_mframe_w]);
    [apply ib_mframe_refl | ..]; try unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia.
  Local Ltac agr :=
    unfold ib_updF;
    repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; intros ?x ?Hx; cbn [in_franges]; lia]);
    apply agree_out_refl.
  (* peel the stores by their syntactic address (a failed apply of cell_write_same unfolds rdn / wbytes) *)
  Local Ltac cwo H :=
    repeat lazymatch goal with
    | |- cell _ (wbytes _ (zw ?a) _) ?a _ _ => apply cell_write_same; lia
    | |- cell _ (wbytes _ (zw _) _) _ _ _ => apply cell_write_other; [| rewrite ?length_Z_to_le_bytes; lia ..]
    | |- _ => exact H
    end.

  Lemma type_join : forall (b1 : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (w' : iw),
    IBMEM v b1 I0 M -> IBFIX v R -> IBVARS v (b_w b1) R ->
    3 <= ir_bits (w_r (b_w b1)) < 64 -> 0 <= ir_hold (w_r (b_w b1)) < 2 ^ 64 ->
    w_c w' = type_post_c ((ir_hold (w_r (b_w b1)) / 2) mod 4) (w_c (b_w b1)) ->
    w_s w' = type_post_s ((ir_hold (w_r (b_w b1)) / 2) mod 4)
                         (iset_last (w_s (b_w b1)) (ir_hold (w_r (b_w b1)) mod 2)) ->
    ir_hold (w_r w') = ir_hold (w_r (b_w b1)) / 8 -> ir_bits (w_r w') = ir_bits (w_r (b_w b1)) - 3 ->
    ir_next (w_r w') = ir_next (w_r (b_w b1)) -> ir_have (w_r w') = ir_have (w_r (b_w b1)) ->
    ir_put (w_r w') = ir_put (w_r (b_w b1)) -> ir_left (w_r w') = ir_left (w_r (b_w b1)) ->
    exists R' M', msteps s6u_segs (mkst R (zw sw_pc) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ ib_mframe v M M' /\ IBMEM v (bset_w b1 w') I0 M' /\ IBFIX v R' /\ IBVARS v w' R'
      /\ getr R' 11 = zw (is_mode (w_s w')).
  Proof.
    intros b1 I0 R M w' HM HF HV Hb Hh Ec Es Eh Eb Enx Ehv Ept Elf.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfC DfW DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CC CW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'.
    destruct HM' as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    clear Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mtab MmF MmW MmC.
    destruct HF as (F2 & F26 & F21 & F9 & F3 & F4). destruct HV as (V8 & V24 & V10 & V27 & V19).
    destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                     & F8 & F0 & F48 & F96).
    clear Fsv F136 F80 F88 F40 F104 F128 F120 F16 F24 F32 F56 F112 F48.
    unfold IB_FRAME in *.
    destruct Mzs as (Zm & Zs).
    set (h := ir_hold (w_r (b_w b1))) in *. set (bits := ir_bits (w_r (b_w b1))) in *.
    assert (Ht : 0 <= (h / 2) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    assert (Hc : (h / 2) mod 4 = 0 \/ (h / 2) mod 4 = 1 \/ (h / 2) mod 4 = 2 \/ (h / 2) mod 4 = 3) by lia.
    destruct Hc as [E|[E|[E|E]]].
    - (* t = 0: STORED *)
      destruct (type_sw_stored M R (bc_sp v - 256) (bc_S v) h bits F2 F26 V8 V24 F9 ltac:(lia) ltac:(lia) Hh Hb
                  ltac:(lia) ltac:(intros x Hx; apply MmS; lia) E F8) as (R' & MS & R8 & R24 & R11 & FRm).
      assert (Mo : is_mode (w_s w') = STORED) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b1))) by (rewrite Ec, E; reflexivity).
      exists R', (wbytes (wbytes M (zw (bc_S v + 12)) (Z_to_le_bytes 4 (h mod 2))) (zw (bc_S v + 8))
                         (Z_to_le_bytes 4 STORED)).
      split; [exact MS|]. split; [mfw|].
      split.
      { eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Zm.
        - rewrite Mo. intros H. unfold STORED, LEN in H. discriminate H. }
      split; [unfold IBFIX; try unfold IB_FRAME; rewrite !FRm by reflexivity;
              split; [exact F2|]; split; [exact F26|]; split; [exact F21|]; split; [exact F9|];
              split; [exact F3| exact F4]|].
      split; [unfold IBVARS; cbv zeta; rewrite Eh, Eb, Ehv, Ept, Elf;
              split; [exact R8|]; split; [exact R24|]; rewrite !FRm by reflexivity;
              split; [exact V10|]; split; [exact V27| exact V19]|].
      rewrite Mo. exact R11.
    - (* t = 1: the fixed tables, LEN *)
      destruct (type_sw_fixed M R (bc_sp v - 256) (bc_S v) h bits F2 F26 V8 V24 F9 ltac:(lia) ltac:(lia) CS3 Hh Hb
                  ltac:(lia) ltac:(intros x Hx; apply MmS; lia) E F8 ltac:(intros x Hx; apply MmS; lia))
        as (R' & MS & R8 & R24 & R11 & R10 & FRm).
      assert (Mo : is_mode (w_s w') = LEN) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b1))) by (rewrite Ec, E; reflexivity).
      assert (Lc : ib_codeptr v (is_lencode (w_s w')) = AddrU.d_infback__fixedtables__lenfix)
        by (rewrite Es, E; reflexivity).
      assert (Dc : ib_codeptr v (is_distcode (w_s w')) = AddrU.d_infback__fixedtables__distfix)
        by (rewrite Es, E; reflexivity).
      assert (Lb : is_lenbits (w_s w') = 9) by (rewrite Es, E; reflexivity).
      assert (Db : is_distbits (w_s w') = 5) by (rewrite Es, E; reflexivity).
      assert (Lcd : is_lencode (w_s w') = CLenfix) by (rewrite Es, E; reflexivity).
      exists R', (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (bc_S v + 12)) (Z_to_le_bytes 4 (h mod 2)))
                    (zw (bc_S v + 120)) (Z_to_le_bytes 8 AddrU.d_infback__fixedtables__lenfix))
                    (zw (bc_S v + 128)) (Z_to_le_bytes 8 AddrU.d_infback__fixedtables__distfix))
                    (zw (bc_S v + 136)) (Z_to_le_bytes 8 (5 * 2 ^ 32 + 9))) (zw (bc_S v + 8)) (Z_to_le_bytes 4 LEN)).
      split; [exact MS|]. split; [mfw|].
      split.
      { eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Zm.
        - intros _. rewrite Lc, Dc, Lb, Db. rewrite (ib_wbytes_sd_split _ (bc_S v + 136)).
          replace (bc_S v + 136 + 4) with (bc_S v + 140) by lia.
          rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.SymExec.Z_to_le_bytes_mod 4 (5 * 2 ^ 32 + 9)).
          change ((5 * 2 ^ 32 + 9) mod 2 ^ (8 * Z.of_nat 4)) with 9.
          change (Z.shiftr (5 * 2 ^ 32 + 9) 32) with 5.
          split; [cwo Lb|]. split; [cwo Lb|]. split; [cwo Lb|]. split; [cwo Lb|].
          intros o Ho. rewrite Lcd in Ho. discriminate Ho. }
      split; [unfold IBFIX; try unfold IB_FRAME; rewrite !FRm by reflexivity;
              split; [exact F2|]; split; [exact F26|]; split; [exact F21|]; split; [exact F9|];
              split; [exact F3| exact F4]|].
      split; [unfold IBVARS; cbv zeta; rewrite Eh, Eb, Ehv, Ept, Elf;
              split; [exact R8|]; split; [exact R24|]; rewrite R10; rewrite !FRm by reflexivity;
              split; [exact V10|]; split; [exact V27| exact V19]|].
      rewrite Mo. exact R11.
    - (* t = 2: TABLE *)
      destruct (type_sw_table M R (bc_sp v - 256) (bc_S v) h bits F2 F26 V8 V24 F9 ltac:(lia) ltac:(lia) Hh Hb
                  ltac:(intros x Hx; apply MmS; lia) E) as (R' & MS & R8 & R24 & R11 & FRm).
      assert (Mo : is_mode (w_s w') = TABLE) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ic_msg (w_c w') = ic_msg (w_c (b_w b1))) by (rewrite Ec, E; reflexivity).
      exists R', (wbytes (wbytes M (zw (bc_S v + 12)) (Z_to_le_bytes 4 (h mod 2))) (zw (bc_S v + 8))
                         (Z_to_le_bytes 4 TABLE)).
      split; [exact MS|]. split; [mfw|].
      split.
      { eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Zm.
        - rewrite Mo. intros H. unfold TABLE, LEN in H. discriminate H. }
      split; [unfold IBFIX; try unfold IB_FRAME; rewrite !FRm by reflexivity;
              split; [exact F2|]; split; [exact F26|]; split; [exact F21|]; split; [exact F9|];
              split; [exact F3| exact F4]|].
      split; [unfold IBVARS; cbv zeta; rewrite Eh, Eb, Ehv, Ept, Elf;
              split; [exact R8|]; split; [exact R24|]; rewrite !FRm by reflexivity;
              split; [exact V10|]; split; [exact V27| exact V19]|].
      rewrite Mo. exact R11.
    - (* t = 3: "invalid block type", BAD *)
      destruct (type_sw_bad M R (bc_sp v - 256) (bc_S v) (bc_ZP v) h bits F2 F26 V8 V24 F9 ltac:(lia) ltac:(lia) Hh Hb
                  ltac:(lia) ltac:(intros x Hx; apply MmS; lia) E ltac:(lia) CZ3 ltac:(lia) ltac:(lia) F72 F64
                  ltac:(intros x Hx; apply MmZ; lia)) as (R' & MS & R8 & R24 & R11 & FRm).
      assert (Mo : is_mode (w_s w') = BAD) by (rewrite Es, E; reflexivity).
      assert (La : is_last (w_s w') = h mod 2) by (rewrite Es, E; reflexivity).
      assert (Ms : ib_msg_addr (ic_msg (w_c w')) = AddrU.a_inflateBack_5) by (rewrite Ec, E; reflexivity).
      exists R', (wbytes (wbytes (wbytes M (zw (bc_S v + 12)) (Z_to_le_bytes 4 (h mod 2))) (zw (bc_ZP v + 48))
                                 (Z_to_le_bytes 8 AddrU.a_inflateBack_5)) (zw (bc_S v + 8)) (Z_to_le_bytes 4 BAD)).
      split; [exact MS|]. split; [mfw|].
      split.
      { eapply (ibmem_upd v C); [exact HM | agr | intros x Hx; repeat apply wbytes_grows; exact Hx
        | exact Enx | exact Ehv | rewrite Ec, E; reflexivity | rewrite Es, E; reflexivity
        | rewrite Es, E; reflexivity | rewrite Es, E; reflexivity | | | | | rewrite Es, E; repeat split].
        - rewrite Mo. cwo Mo.
        - rewrite La. cwo La.
        - rewrite Ms. cwo Ms.
        - rewrite Mo. intros H. unfold BAD, LEN in H. discriminate H. }
      split; [unfold IBFIX; try unfold IB_FRAME; rewrite !FRm by reflexivity;
              split; [exact F2|]; split; [exact F26|]; split; [exact F21|]; split; [exact F9|];
              split; [exact F3| exact F4]|].
      split; [unfold IBVARS; cbv zeta; rewrite Eh, Eb, Ehv, Ept, Elf;
              split; [exact R8|]; split; [exact R24|]; rewrite !FRm by reflexivity;
              split; [exact V10|]; split; [exact V27| exact V19]|].
      rewrite Mo. exact R11.
  Qed.

  (** last = 0, bits >= 3: no input needed *)
  Lemma type_arm_A : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ 64 -> 3 <= ir_bits (w_r (b_w b)) < 64 ->
    exists R' M', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hh Hb.
    pose proof C as C'. destruct C' as [_ _ _ CS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. rewrite Hl in Mlast.
    pose proof HV as (V8 & V24 & V10 & V27 & V19).
    destruct (type_to_sw M R (bc_S v) (ir_bits (w_r (b_w b))) F26 V24 F9 ltac:(lia) Hb Mlast) as (R1 & MS1 & FR1).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HV1 : IBVARS v (b_w b) R1) by (unfold IBVARS; rewrite !FR1 by reflexivity; exact HV).
    destruct (back_type_am_hdr (b_w b) (b_w b) Hl (needbits3_noop (b_w b) ltac:(lia)) ltac:(lia) Hh)
      as (w' & AM & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    destruct (type_join b I0 R1 M w' HM HF1 HV1 Hb Hh Ec Es Eh Eb Enx Ehv Ept Elf)
      as (R' & M' & MS2 & MF & HM' & HF' & HV' & R11).
    exists R', M'. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
    rewrite (back_step_type_run b w' Hm AM).
    unfold ib_arm_post. cbn [b_w bset_w].
    split; [exact MF|]. split; [reflexivity|]. split; [exists I0; exact HM'|].
    split; [exact HF'|]. split; [exact HV'| exact R11].
  Qed.

  (** last = 0, bits < 3, have > 0: one byte off next (PULLBYTE), then the switch *)
  Lemma type_arm_B : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 < ir_have (w_r (b_w b)) -> 0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))) < 256 ->
    exists R' M', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hb Hh Hhv Hby.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CC CW CZ.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ Min Mnx Mrng _ _ _ _ _ MmF _ _ _ _].
    rewrite Hl in Mlast. destruct Mrng as (Mrng0 & Mrng1).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    unfold IB_FRAME in *.
    pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    assert (Hnx : 1 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63 - 1) by (clear - Mrng1 Hhv CI1 CI2 NI1 NI2 NI4; lia).
    assert (HnF : I0 + ir_next (w_r (b_w b)) + 1 <= bc_sp v - 256 + 144
                  \/ bc_sp v - 256 + 152 <= I0 + ir_next (w_r (b_w b))) by (clear - Mrng1 Hhv DIf DNf; lia).
    assert (Hhv2 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Mrng1 CI3 NI3; lia).
    destruct (type_need_B M R (bc_sp v - 256) (bc_S v) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                F2 F26 V8 V24 V10 F9 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh
                ltac:(lia) ltac:(lia) Hnx Hby HnF Mlast Mnx Cby ltac:(intros x Hx; apply MmF; lia))
      as (R1 & MS1 & R8 & R24 & R10 & FR1).
    pose proof (ibmem_pull1 v C b I0 M HM Hhv) as HM1. unfold IB_FRAME in HM1.
    assert (P4 : 2 ^ ir_bits (w_r (b_w b)) <= 4) by (apply (Z.pow_le_mono_r 2 _ 2); lia).
    assert (P0 : 0 < 2 ^ ir_bits (w_r (b_w b))) by (apply Z.pow_pos_nonneg; lia).
    assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                 = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                           * 2 ^ ir_bits (w_r (b_w b))).
    { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
      rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ 64)
      by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HV1 : IBVARS v (pull1 (b_w b)) R1).
    { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R8|]. split; [exact R24|]. split; [exact R10|].
      rewrite !FR1 by reflexivity. split; [exact V27| exact V19]. }
    destruct (back_type_am_hdr (b_w b) (pull1 (b_w b)) Hl (needbits3_pull (b_w b) ltac:(lia) ltac:(lia))
                ltac:(rewrite Pb; lia) Ph64) as (w' & AM & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    destruct (type_join (bset_w b (pull1 (b_w b))) I0 R1 _ w' HM1 HF1 HV1 ltac:(cbn [b_w bset_w]; rewrite Pb; lia)
                Ph64 Ec Es Eh Eb Enx Ehv Ept Elf) as (R' & M' & MS2 & MF & HM' & HF' & HV' & R11).
    exists R', M'. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
    rewrite (back_step_type_run b w' Hm AM).
    unfold ib_arm_post. cbn [b_w bset_w].
    split; [eapply ib_mframe_trans; [| exact MF]; apply ib_mframe_w; try unfold IB_FRAME;
            rewrite ?length_Z_to_le_bytes; lia|].
    split; [reflexivity|]. split; [exists I0; exact HM'|].
    split; [exact HF'|]. split; [exact HV'| exact R11].
  Qed.

  (* the frame's next is 8-aligned *)
  Local Lemma np_align : bc_sp v mod 16 = 0 -> (bc_sp v - 256 + 144) mod 8 = 0.
  Proof.
    intros H. apply (proj2 (Z.mod_divide _ 8 ltac:(lia))).
    destruct (proj1 (Z.mod_divide _ 16 ltac:(lia)) H) as [k Hk]. exists (2 * k - 14). lia.
  Qed.

  (** last = 0, bits < 3, have = 0, in() answers nothing (served before, or no bytes staged): in_fail, then
      inf_leave with Z_BUF_ERROR *)
  Lemma type_arm_C0 : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> ir_have (w_r (b_w b)) = 0 ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    exists R' M', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw pcb_leave) M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_leave.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hb Hh0 Hn Hz.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CZ CW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ Mctx _ _ _ Mfr MmF _ _ _ MmC].
    rewrite Hl in Mlast.
    destruct Mctx as (Cinp & Cinn & Csrv & _).
    destruct Mfr as (_ & F136 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    rewrite Hh0 in V10.
    unfold IB_FRAME in *.
    destruct (type_need_C1 M R (bc_sp v - 256) (bc_S v) (bc_CP v) (ir_bits (w_r (b_w b))) F2 F26 V24 V10 F9 F21
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) ltac:(lia) Mlast F136)
      as (R1 & MS1 & R1_10 & R1_11 & R1_1 & FR1).
    assert (RET : ret_ok (zw (addr! (AddrU.f_inflateBack + 0x538)))).
    { unfold ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. }
    destruct (ib_in_run M R1 (bc_CP v) (bc_sp v - 256 + 144) (bc_INP v) (fst (b_i b)) (snd (b_i b)) _
                R1_10 R1_11 R1_1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) (np_align Csp3) ltac:(lia) ltac:(lia) Hz
                Cinp Cinn Csrv ltac:(intros x Hx; apply MmC; lia) ltac:(intros x Hx; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    assert (EM : ibin_mem M (bc_CP v) (bc_sp v - 256 + 144) (bc_INP v) (fst (b_i b)) (snd (b_i b)) = M).
    { revert Hn. destruct (b_i b) as [[|] [|x bs]]; cbn; intros Hn; try reflexivity. discriminate Hn. }
    rewrite EM in MS2.
    rewrite <- surjective_pairing, Hn in R2_10.
    destruct (type_need_C0 M R2 R2_10) as (R3 & MS3 & FR3).
    destruct (in_fail_run M R3 (bc_sp v - 256) ltac:(rewrite FR3, FR2, FR1 by reflexivity; exact F2) ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(intros x Hx; apply MmF; lia))
      as (R4 & MS4 & R4_18 & R4_23 & FR4).
    exists R4, (wbytes M (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 0)).
    split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2
                     (msteps_trans s6u_segs _ _ _ MS3 MS4)))|].
    rewrite (back_step_type_null b Hm (back_type_am_leave (b_w b) Hl Hb Hh0) Hn), (ib_in_fst_nil (b_i b) Hn).
    unfold ib_arm_post. cbn [b_w].
    split; [apply ib_mframe_w; try unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
    split; [reflexivity|].
    split; [exists 0; pose proof (ibmem_null v C b I0 M Z_BUF_ERROR HM) as P; unfold IB_FRAME in P; exact P|].
    split.
    { unfold IBFIX. rewrite !FR4 by reflexivity. rewrite !FR3. rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity.
      exact HF. }
    split.
    { unfold IBVARSL. cbv zeta.
      cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_hold ir_bits ir_have ir_put ir_left].
      rewrite !FR4 by reflexivity. rewrite !FR3.
      split; [exact R2_10|].
      rewrite FR2, FR1 by reflexivity; exact V19. }
    split; [rewrite R4_23; reflexivity| rewrite R4_18; reflexivity].
  Qed.

  (** last = 0, bits < 3, have = 0, in() serves bs <> []: the rerun on the refill pulls one byte, then the switch *)
  Lemma type_arm_C : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (bs : list Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    (forall j, 0 <= arr_get (arr_of_list bs) j < 256) ->
    exists R' M', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M bs HM HF HV Hm Hl Hb Hh Hh0 Hbi Hne Hby.
    destruct bs as [|x bs']; [contradiction|].
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW].
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW CZ CW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3).
    pose proof HM as HM'.
    destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ Mctx Minp _ _ Mfr MmF _ _ _ MmC].
    rewrite Hl in Mlast.
    destruct Mctx as (Cinp & Cinn & Csrv & _). rewrite Hbi in Cinn, Csrv. cbn [fst snd] in Cinn, Csrv.
    destruct (Minp ltac:(rewrite Hbi; reflexivity)) as [Hlen _]. rewrite Hbi in Hlen. cbn [snd] in Hlen.
    assert (L1 : 1 <= zlength (x :: bs')) by (unfold zlength; cbn [length]; lia).
    destruct Mfr as (_ & F136 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    rewrite Hh0 in V10.
    unfold IB_FRAME in *.
    (* to in(), and its serving *)
    destruct (type_need_C1 M R (bc_sp v - 256) (bc_S v) (bc_CP v) (ir_bits (w_r (b_w b))) F2 F26 V24 V10 F9 F21
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) ltac:(lia) Mlast F136)
      as (R1 & MS1 & R1_10 & R1_11 & R1_1 & FR1).
    assert (RET : ret_ok (zw (addr! (AddrU.f_inflateBack + 0x538)))).
    { unfold ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. }
    destruct (ib_in_run M R1 (bc_CP v) (bc_sp v - 256 + 144) (bc_INP v) false (x :: bs') _
                R1_10 R1_11 R1_1 RET ltac:(lia) CC3 ltac:(lia) ltac:(lia) (np_align Csp3) ltac:(lia) ltac:(lia)
                ltac:(lia) Cinp Cinn Csrv ltac:(intros x0 Hx; apply MmC; lia) ltac:(intros x0 Hx; apply MmF; lia))
      as (R2 & MS2 & R2_10 & FR2).
    cbn [ibin_mem ZArmsGen.ib_in snd] in MS2, R2_10.
    (* the refilled walk state, at INP *)
    pose proof (ibmem_pull v C b I0 M (x :: bs') HM Hh0 Hbi ltac:(discriminate)) as HM2. unfold IB_FRAME in HM2.
    assert (Rest : rest_in (b_w b) = []) by (unfold rest_in; rewrite Hh0; reflexivity).
    set (w2 := refill (b_w b) (x :: bs')) in *.
    assert (V2h : ir_have (w_r w2) = zlength (x :: bs')) by (subst w2; unfold refill; rewrite Rest; reflexivity).
    assert (V2i : ic_input (w_c w2) = arr_of_list (x :: bs')) by (subst w2; unfold refill; rewrite Rest; reflexivity).
    assert (V2n : ir_next (w_r w2) = 0) by reflexivity.
    assert (V2b : ir_bits (w_r w2) = ir_bits (w_r (b_w b))) by reflexivity.
    assert (V2o : ir_hold (w_r w2) = ir_hold (w_r (b_w b))) by reflexivity.
    pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ Min2 Mnx2 _ _ _ _ _ _ _ _ _ _ _].
    cbn [b_w] in Min2, Mnx2. unfold IB_FRAME in Mnx2.
    pose proof (Min2 0 ltac:(rewrite V2h; lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r in Cby.
    rewrite (Z.add_0_r (bc_INP v + ir_next (w_r w2))), (Z.add_0_r (ir_next (w_r w2))) in Cby.
    destruct (type_need_C2 _ R2 (bc_sp v - 256) (ir_hold (w_r w2)) (ir_bits (w_r w2)) (zlength (x :: bs'))
                (bc_INP v + ir_next (w_r w2)) (arr_get (ic_input (w_c w2)) (ir_next (w_r w2)))
                ltac:(rewrite FR2, FR1 by reflexivity; exact F2) ltac:(rewrite FR2, FR1 by reflexivity; exact V8)
                ltac:(rewrite FR2, FR1 by reflexivity; exact V24) R2_10 ltac:(rewrite FR2, FR1 by reflexivity; exact F9)
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(rewrite V2o, V2b; exact Hh)
                ltac:(rewrite V2b; lia) ltac:(lia) ltac:(rewrite V2n; lia) ltac:(rewrite V2i; apply Hby)
                ltac:(rewrite V2n; lia) Mnx2 Cby ltac:(intros x0 Hx; apply wbytes_grows, wbytes_grows, MmF; lia))
      as (R3 & MS3 & R3_8 & R3_24 & R3_10 & FR3).
    pose proof (ibmem_pull1 v C _ (bc_INP v) _ HM2 ltac:(cbn [b_w]; rewrite V2h; lia)) as HM1.
    cbn [b_w] in HM1. unfold IB_FRAME in HM1.
    assert (P4 : 2 ^ ir_bits (w_r w2) <= 4) by (apply (Z.pow_le_mono_r 2 _ 2); rewrite ?V2b; lia).
    assert (P0 : 0 < 2 ^ ir_bits (w_r w2)) by (apply Z.pow_pos_nonneg; rewrite ?V2b; lia).
    assert (Hby2 : 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) < 256) by (rewrite V2i; apply Hby).
    assert (Ph : ir_hold (w_r (pull1 w2))
                 = ir_hold (w_r w2) + arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) * 2 ^ ir_bits (w_r w2)).
    { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by (rewrite ?V2b; lia).
      assert (Hh2 : 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2)) by (rewrite V2o, V2b; exact Hh).
      rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 w2)) < 2 ^ 64)
      by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pb : ir_bits (w_r (pull1 w2)) = ir_bits (w_r w2) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; rewrite V2b; lia).
    assert (Pv : ir_have (w_r (pull1 w2)) = zlength (x :: bs') - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; rewrite V2h; apply wrap32_id; lia).
    assert (HF3 : IBFIX v R3)
      by (unfold IBFIX; rewrite !FR3 by reflexivity; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HF).
    assert (HV3 : IBVARS v (pull1 w2) R3).
    { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R3_8|]. split; [exact R3_24|]. split; [exact R3_10|].
      rewrite !FR3 by reflexivity. rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity.
      split; [exact V27| exact V19]. }
    destruct (back_type_am_hdr w2 (pull1 w2) Hl (needbits3_pull w2 ltac:(rewrite V2b; lia) ltac:(rewrite V2h; lia))
                ltac:(rewrite Pb, V2b; lia) Ph64) as (w' & AM2 & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    destruct (type_join _ (bc_INP v) R3 _ w' HM1 HF3 HV3 ltac:(cbn [b_w bset_w]; rewrite Pb, V2b; lia)
                Ph64 Ec Es Eh Eb Enx Ehv Ept Elf) as (R' & M' & MS4 & MF & HM' & HF' & HV' & R11).
    exists R', M'.
    split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2
                     (msteps_trans s6u_segs _ _ _ MS3 MS4)))|].
    rewrite (back_step_type_refill b (x :: bs') w' Hm (back_type_am_leave (b_w b) Hl Hb Hh0) Hbi
               ltac:(discriminate) AM2).
    unfold ib_arm_post. cbn [b_w].
    split; [eapply ib_mframe_trans; [| exact MF]; mfw|].
    split; [reflexivity|]. split; [exists (bc_INP v); exact HM'|].
    split; [exact HF'|]. split; [exact HV'| exact R11].
  Qed.

  (** ** The TYPE arm, every case: one back_step at TYPE, from the arm's entry to the dispatch or to inf_leave *)
  Lemma type_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = TYPE -> 0 <= is_last (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw (pcb_arm TYPE)) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hl Hb Hh Hin Hbs Hbl.
    assert (H64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    destruct (Z.eq_dec (is_last (w_s (b_w b))) 0) as [L0|L1].
    2:{ destruct (type_arm_last v C b I0 R M HM HF HV Hm ltac:(lia) H64 Hb) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w b))) 3) as [B3|B3].
    2:{ destruct (type_arm_A b I0 R M HM HF HV Hm L0 H64 ltac:(lia)) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ (Hv0 & _) _ _ _ _ _ _ _ _ _ _].
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [V0|V1].
    2:{ pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        destruct (type_arm_B b I0 R M HM HF HV Hm L0 ltac:(lia) Hh ltac:(lia) Hby) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    destruct (b_i b) as [[|] [|x bs]] eqn:Ebi.
    4:{ destruct (type_arm_C b I0 R M (x :: bs) HM HF HV Hm L0 ltac:(lia) Hh V0 Ebi ltac:(discriminate)
                   ltac:(intros j; specialize (Hbs j); rewrite ?Ebi in Hbs; exact Hbs)) as (R' & M' & MS & P).
        exists R', M', pcb_disp. split; [exact MS | exact P]. }
    all: destruct (type_arm_C0 b I0 R M HM HF HV Hm L0 ltac:(lia) V0 ltac:(rewrite Ebi; reflexivity)
                     ltac:(rewrite Ebi; rewrite ?Ebi in Hbl; exact Hbl)) as (R' & M' & MS & P);
         exists R', M', pcb_leave; split; [exact MS | exact P].
  Qed.
End TypeJoin.
End FXG.
