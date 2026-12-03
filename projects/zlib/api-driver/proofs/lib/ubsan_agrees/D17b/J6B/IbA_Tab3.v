(* E24b, IbA_Tab3 (       ): inflateBack's TABLE arm, the order loop's PULL (bits <= 2): a byte off next (have > 0),
   or in() (have = 0), then the same body as IbA_Tab2.tab_ord_a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab1 IbA_Tab2.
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

Local Ltac order_read :=
  lazymatch goal with
  | H : rod6_clear ?m |- exists bs, rdn s6u_segs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(* in()'s return in the order loop *)
Definition tab_OR : Z := (addr! (AddrU.f_inflateBack + 0x24c)).

(** bits <= 2, have > 0: the byte at next, then the body *)
Lemma tab_ord_b : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte h nc : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= h < 19 -> 0 <= nc < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  (nx + 1 <= FR \/ FR + 256 <= nx) -> AddrU.img_hi <= FR -> (nx + 1 <= S + 156 \/ S + 206 <= nx) -> rod6_clear M ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte -> cell s6u_segs M (S + 156) 4 h ->
  cell s6u_segs M (S + 144) 4 nc -> cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) ->
  cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  exists R' pc', msteps s6u_segs (mkst R (zw tab_O) M s6u_rom)
    (mkst R' (zw pc') (wbytes (wbytes (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1)))
                                      (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                              (zw (S + arr_get order_a h * 2 ^ 1 + 168))
                              (Z_to_le_bytes 2 ((hold + byte * 2 ^ bits) mod 2 ^ 3))) s6u_rom)
    /\ pc' = (if h + 1 <? nc then tab_O else tab_X)
    /\ getr R' 8 = zw ((hold + byte * 2 ^ bits) / 2 ^ 3) /\ getr R' 25 = zw (bits + 5) /\ getr R' 13 = zw (h + 1)
    /\ getr R' 10 = zw (have - 1)
    /\ getr R' 11 = zw h /\ getr R' 12 = zw (- (IB_ORDER + 1)) /\ getr R' 14 = zw IB_ORDER
    /\ (forall q, reg_in q [5; 8; 10; 11; 12; 13; 14; 15; 16; 17; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte h nc H2 H26 H8 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hhh Hnc
    DfS OS DnF OF DnS Rod Cnx Cby C140 Cnc C120 C128 WN W140 WL.
  unfold tab_O, tab_X. symex_pc_lit.
  pose proof (ib_order_range h Hhh) as Hor.
  assert (P2 : 2 ^ bits <= 2 ^ 2) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Lor : Z.lor bits 8 = bits + 8)
    by (assert (E : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct E as [-> | [-> | ->]]; reflexivity).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  destruct (Z.ltb_spec (h + 1) nc) as [Hc|Hc].
  - (* zlib 1.4 (                 ): the next + 1 overflow check at + 0x258 is `bltu .. trap` (1.3.1: `bgeu .. ok; j trap`),
       so its decision is false where it was true; the same in the three runs below *)
    symex s6u_segs itOX_C 50%nat [false; true; false; false; false; false; true]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 37%nat);
       RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, EVar 38%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; have; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x238))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (rewrite ib_lxor_m1_mod64 by lia; lia).
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OB1" G end.
    symex_reg HR (8%bv : reg) as A8. symex_reg HR (25%bv : reg) as A24.
    rewrite Sll in Hms, A8. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A8 by lia.
    exists R', (addr! (AddrU.f_inflateBack + 0x238)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A8; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A24, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs itOX_C 50%nat [false; true; false; false; false; false; false]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 37%nat);
       RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, EVar 38%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; have; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x238))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (rewrite ib_lxor_m1_mod64 by lia; lia).
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OB2" G end.
    symex_reg HR (8%bv : reg) as A8. symex_reg HR (25%bv : reg) as A24.
    rewrite Sll in Hms, A8. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A8 by lia.
    exists R', (addr! (AddrU.f_inflateBack + 0x2d8)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A8; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A24, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits <= 2, have = 0: up to in()'s entry (ra = tab_OR) *)
Lemma tab_ord_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 25 = zw bits -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits <= 2 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw tab_O) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw tab_OR
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H24 H10 H21 H9 HFR HFRa Hb HCP CCP.
  unfold tab_O, tab_OR. symex_pc_lit.
  symex s6u_segs itI_C 10%nat [false; false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (25, EVar 33%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 3); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x238))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0 in the order loop: to in_fail (0x1194) *)
Lemma tab_ord_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw tab_OR) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_OR. symex_pc_lit.
  symex s6u_segs itF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x24c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes in the order loop: the first byte (have from the state's cell, a3 was clobbered), then
    the body *)
Lemma tab_ord_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits n nx byte h nc : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= h < 19 -> 0 <= nc < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  (nx + 1 <= FR \/ FR + 256 <= nx) -> AddrU.img_hi <= FR -> (nx + 1 <= S + 156 \/ S + 206 <= nx) -> rod6_clear M ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte -> cell s6u_segs M (S + 156) 4 h ->
  cell s6u_segs M (S + 144) 4 nc -> cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) ->
  cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  exists R' pc', msteps s6u_segs (mkst R (zw tab_OR) M s6u_rom)
    (mkst R' (zw pc') (wbytes (wbytes (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1)))
                                      (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                              (zw (S + arr_get order_a h * 2 ^ 1 + 168))
                              (Z_to_le_bytes 2 ((hold + byte * 2 ^ bits) mod 2 ^ 3))) s6u_rom)
    /\ pc' = (if h + 1 <? nc then tab_O else tab_X)
    /\ getr R' 8 = zw ((hold + byte * 2 ^ bits) / 2 ^ 3) /\ getr R' 25 = zw (bits + 5) /\ getr R' 13 = zw (h + 1)
    /\ getr R' 10 = zw (n - 1)
    /\ getr R' 11 = zw h /\ getr R' 12 = zw (- (IB_ORDER + 1)) /\ getr R' 14 = zw IB_ORDER
    /\ (forall q, reg_in q [5; 8; 10; 11; 12; 13; 14; 15; 16; 17; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits n nx byte h nc H2 H26 H8 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hhh Hnc
    DfS OS DnF OF DnS Rod Cnx Cby C140 Cnc C120 C128 WN W140 WL.
  unfold tab_OR, tab_O, tab_X. symex_pc_lit.
  pose proof (ib_order_range h Hhh) as Hor.
  assert (P2 : 2 ^ bits <= 2 ^ 2) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Lor : Z.lor bits 8 = bits + 8)
    by (assert (E : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct E as [-> | [-> | ->]]; reflexivity).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  destruct (Z.ltb_spec (h + 1) nc) as [Hc|Hc].
  - symex s6u_segs itOX_C 50%nat [false; false; false; false; false; true]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 37%nat);
       RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, EVar 38%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; n; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x24c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (rewrite ib_lxor_m1_mod64 by lia; lia).
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OE1" G end.
    symex_reg HR (8%bv : reg) as A8. symex_reg HR (25%bv : reg) as A24.
    rewrite Sll in Hms, A8. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A8 by lia.
    exists R', (addr! (AddrU.f_inflateBack + 0x238)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A8; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A24, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs itOX_C 50%nat [false; false; false; false; false; false]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 37%nat);
       RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, EVar 38%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; n; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x24c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (rewrite ib_lxor_m1_mod64 by lia; lia).
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OE2" G end.
    symex_reg HR (8%bv : reg) as A8. symex_reg HR (25%bv : reg) as A24.
    rewrite Sll in Hms, A8. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A8 by lia.
    exists R', (addr! (AddrU.f_inflateBack + 0x2d8)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A8; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A24, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
