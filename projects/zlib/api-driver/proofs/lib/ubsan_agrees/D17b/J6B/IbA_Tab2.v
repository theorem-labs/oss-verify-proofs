(* E24b, IbA_Tab2 (       ): inflateBack's TABLE arm, the counts (0x1fc: nlen / ndist / ncode, the "too many" check)
   and the order loop (0x248: lens[order[have++]] = BITS(3), with PULL). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab1.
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

(* the order loop's exit (the zero fill) *)
Definition tab_X : Z := (addr! (AddrU.f_inflateBack + 0x2d8)).
Definition itOX_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x238)); (addr! (AddrU.f_inflateBack + 0x2d8))] [].

(* as J6U/InflA_Ll (a copy: that file's chain is not needed here) *)
Lemma ib_lxor_m1_mod64 : forall a, 0 <= a < 2 ^ 64 -> Z.lxor a (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - a.
Proof.
  intros a Ha. rewrite Z.lxor_m1_r. unfold Z.lnot. rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma ib_order_range : forall i, 0 <= i < 19 -> 0 <= arr_get order_a i < 19.
Proof.
  intros i Hi.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  repeat (destruct E as [->|E]; [vm_compute; split; [intro HH; discriminate HH | reflexivity]|]).
  subst i. vm_compute; split; [intro HH; discriminate HH | reflexivity].
Qed.

(* infback.c's own copy of order[19] (inflate.c's is J6U's A6_ORDER) *)
Definition IB_ORDER : Z := AddrU.d_inflateBack__order.
Lemma iborder_chk : chk_rom s6u_segs IB_ORDER (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma iborder_cells : forall mem, rod6_clear mem -> cells s6u_segs mem IB_ORDER 2 2 19 (arr_get order_a).
Proof.
  intros mem HM. apply (tab16_cells s6u_segs IB_ORDER order_a 19 mem iborder_chk order6_u16); [| unfold IB_ORDER; lia | unfold IB_ORDER; lia].
  intros x Hx. apply HM. unfold IB_ORDER, ROD6_LO, ROD6_HI in *. lia.
Qed.

Lemma ib_order_read : forall mem (a : Z) i e,
  rod6_clear mem -> 0 <= i < 19 -> a = IB_ORDER + 2 * i -> e = arr_get order_a i ->
  exists bs, rdn s6u_segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a i e HM Hi -> ->. pose proof (iborder_cells mem HM i Hi) as Ci. unfold cell in Ci.
  pose proof (ib_order_range i Hi) as Hr.
  eexists. split; [exact Ci|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 2) with 16. lia.
Qed.

Local Ltac order_read :=
  lazymatch goal with
  | H : rod6_clear ?m |- exists bs, rdn s6u_segs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(* an 8-byte read of a cell holding a value in [0, 2^64) *)
Lemma ib_cell_read8 : forall mem a v e, cell s6u_segs mem a 8 v -> 0 <= v < 2 ^ 64 -> e = v ->
  exists bs, rdn s6u_segs mem (zw a) 8 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 8) with 64. lia.
Qed.

(** the counts, both in range: to the order loop's head (have = 0 in a3 and at state + 140) *)
Lemma tab_dec_ok : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits : Z),
  getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= hold < 2 ^ 64 -> 14 <= bits < 64 ->
  hold mod 2 ^ 5 <= 29 -> hold mod 2 ^ 10 / 2 ^ 5 < 30 ->
  (forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_E) M s6u_rom)
    (mkst R' (zw tab_O)
       (wbytes (wbytes (wbytes (wbytes M (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                               (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                       (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
               (zw (S + 156)) (Z_to_le_bytes 4 0)) s6u_rom)
    /\ getr R' 8 = zw (hold / 2 ^ 14) /\ getr R' 25 = zw (bits - 14) /\ getr R' 13 = zw 0
    /\ (forall q, reg_in q [8; 11; 12; 13; 14; 15; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits H26 H8 H24 HS HSa Hh Hb Hn Hd WS.
  unfold tab_E, tab_O. symex_pc_lit.
  symex s6u_segs itO_C 30%nat [false; false] (@nil (option expr))
    [(19, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64)]
    NoRegions [S; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1ec))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DOK" G end.
  match type of Hms with ?T => idtac "HMS-DOK" T end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** a count out of range: msg "too many length or distance symbols", mode = BAD, back to the dispatch *)
Lemma tab_dec_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 <= hold < 2 ^ 64 -> 14 <= bits < 64 ->
  (29 < hold mod 2 ^ 5 \/ 30 <= hold mod 2 ^ 10 / 2 ^ 5) ->
  (S + 160 <= FR \/ FR + 256 <= S + 144) -> (ZP + 56 <= S + 144 \/ S + 160 <= ZP + 48) ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_E) M s6u_rom)
    (mkst R' (zw pcb_disp)
       (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                                       (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                               (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                       (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_4))
               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 8 = zw (hold / 2 ^ 14) /\ getr R' 25 = zw (bits - 14) /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [8; 11; 12; 13; 14; 15; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP hold bits H2 H26 H8 H24 HFR HFRa HS HSa HZ HZa Hh Hb Hbad D1 D2 D3 D4 CZ Cbad WS WZ WM.
  unfold tab_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct (Z_le_gt_dec (hold mod 2 ^ 5) 29) as [Hn|Hn].
  - assert (Hd : 30 <= hold mod 2 ^ 10 / 2 ^ 5) by lia.
    symex s6u_segs itD_C 30%nat [false; true] [RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1ec))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs itD_C 30%nat [true] [RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1ec))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the order loop, bits >= 3: lens[order[h]] = hold & 7 (have = h + 1 stored first); back to the head while
    h + 1 < ncode, else to the zero fill *)
Lemma tab_ord_a : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits h nc : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 13 = zw h ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 3 <= bits < 64 -> 0 <= h < 19 -> 0 <= nc < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (S + 144) 4 nc -> cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  exists R' pc', msteps s6u_segs (mkst R (zw tab_O) M s6u_rom)
    (mkst R' (zw pc') (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                              (zw (S + arr_get order_a h * 2 ^ 1 + 168)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) s6u_rom)
    /\ pc' = (if h + 1 <? nc then tab_O else tab_X)
    /\ getr R' 8 = zw (hold / 2 ^ 3) /\ getr R' 25 = zw (bits - 3) /\ getr R' 13 = zw (h + 1)
    /\ getr R' 11 = zw h /\ getr R' 12 = zw (- (IB_ORDER + 1)) /\ getr R' 14 = zw IB_ORDER
    /\ (forall q, reg_in q [5; 8; 11; 12; 13; 14; 15; 16; 17; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits h nc H2 H26 H8 H24 H13 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnc DfS OS Rod Cnc C120 C128 W140 WL.
  unfold tab_O, tab_X. symex_pc_lit.
  pose proof (ib_order_range h Hhv) as Hor.
  destruct (Z.ltb_spec (h + 1) nc) as [Hc|Hc].
  - symex s6u_segs itOX_C 40%nat [true; false; false; false; true]
      [RVal (EVar 37%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 36%nat);
       RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (13, EVar 38%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^31); (37%nat, 19); (38%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x238))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (rewrite ib_lxor_m1_mod64 by lia; lia).
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OA1" G end.
    match type of Hms with ?T => idtac "HMS-OA1" T end.
    exists R', (addr! (AddrU.f_inflateBack + 0x238)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs itOX_C 40%nat [true; false; false; false; false]
      [RVal (EVar 37%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 36%nat);
       RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (13, EVar 38%nat); (9, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^31); (37%nat, 19); (38%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x238))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (rewrite ib_lxor_m1_mod64 by lia; lia).
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OA2" G end.
    exists R', (addr! (AddrU.f_inflateBack + 0x2d8)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
