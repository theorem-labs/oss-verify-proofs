(* ZIB_P, IbA_Tab3p (mmap-port): the P twin of              (       ), re-cut on the plain image's code: the order
   loop's PULL (bits <= 2 at the head +0x314): a byte off next at +0x2b8 (have > 0), or in() at +0x324 (have = 0) whose
   return +0x328 reloads ncode / have from the state at +0x2ac; then the same body as IbA_Tab2p.tab_ord_a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_Tab1p IbA_Tab2p.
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

Local Ltac order_read :=
  lazymatch goal with
  | H : rod6p_clear ?m |- exists bs, rdn DPImg.psegs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(* in()'s return in the order loop *)
Definition tab_OR : Z := (addr! (AddrP.f_inflateBack + 0x31c)).

(** bits <= 2, have > 0: the byte at next, then the body *)
Lemma tab_ord_b : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte h nc : Z),
  (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x29c .. + 0x320; see
     IbA_Tab2p): bits is in s6 (x22), have in s5 (x21); the loop sets its own a2 = 2, so no `s0 = 2` premise;
     tab_ord_call loads in()'s descriptor from FR + 120 and writes a2 *)
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 21 = zw have -> getr R 11 = zw h -> getr R 10 = zw nc ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= h < 19 -> 0 <= nc < 2 ^ 31 ->
  (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) -> AddrP.img_hi <= FR ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) -> rod6p_clear M ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  exists R' pc', msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom)
    (mkst R' (zw pc') (wbytes (wbytes (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1)))
                                      (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                              (zw (S + arr_get order_a h * 2 ^ 1 + 168))
                              (Z_to_le_bytes 2 ((hold + byte * 2 ^ bits) mod 2 ^ 3))) s6p_rom)
    /\ pc' = (if h + 1 <? nc then tab_O else tab_X)
    /\ getr R' 18 = zw ((hold + byte * 2 ^ bits) / 2 ^ 3) /\ getr R' 22 = zw (bits + 5) /\ getr R' 11 = zw (h + 1)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw IB_ORDER
    /\ (forall q, reg_in q [11; 12; 13; 14; 15; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte h nc H2 H26 H23 H18 H21 H20 H11 H10 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx
    Hby Hhh Hnc OS OF DnF Rod Cnx Cby WN W140 WL.
  unfold tab_O, tab_X. symex_pc_lit.
  pose proof (ib_order_range h Hhh) as Hor.
  assert (P2 : 2 ^ bits <= 2 ^ 2) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Lor : Z.lor bits 8 = bits + 8)
    by (assert (E : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct E as [-> | [-> | ->]]; reflexivity).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  destruct (Z.ltb_spec (h + 1) nc) as [Hc|Hc].
  - symex DPImg.psegs itOX_C 40%nat [false; true; false]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (18, EVar 34%nat); (22, EVar 35%nat);
       (21, EVar 38%nat); (11, EVar 41%nat); (10, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; have; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x304))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OB1" G end.
    symex_reg HR (18%bv : reg) as A18. symex_reg HR (22%bv : reg) as A21.
    rewrite Sll in Hms, A18. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A18 by lia.
    exists R', (addr! (AddrP.f_inflateBack + 0x304)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A18; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A21, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs itOX_C 40%nat [false; true; true]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (18, EVar 34%nat); (22, EVar 35%nat);
       (21, EVar 38%nat); (11, EVar 41%nat); (10, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; have; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x304))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OB2" G end.
    symex_reg HR (18%bv : reg) as A18. symex_reg HR (22%bv : reg) as A21.
    rewrite Sll in Hms, A18. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A18 by lia.
    exists R', (addr! (AddrP.f_inflateBack + 0x468)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A18; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A21, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits <= 2, have = 0: up to in()'s entry (a0 = s9, a1 = &next, ra = tab_OR) *)
Lemma tab_ord_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 22 = zw bits -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  cell DPImg.psegs M (FR + 120) 8 CP -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits <= 2 -> 0 < CP < 2 ^ 63 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw tab_OR
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H21 H20 H22 C120 HFR HFRa Hb HCP.
  unfold tab_O, tab_OR. symex_pc_lit.
  symex DPImg.psegs itI_C 10%nat [false; false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (22, EVar 33%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 3); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x304))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-OC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0 in the order loop: to in_fail (+0xf08), no register written *)
Lemma tab_ord_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_OR) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_OR. symex_pc_lit.
  symex DPImg.psegs itF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x31c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes in the order loop: have = n, ncode / have reloaded from the state (+0x2ac; a0 .. a4 were
    clobbered by in()), the first byte, then the body *)
Lemma tab_ord_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits n nx byte h nc : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= h < 19 -> 0 <= nc < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) -> AddrP.img_hi <= FR ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) -> rod6p_clear M ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte -> cell DPImg.psegs M (S + 156) 4 h ->
  cell DPImg.psegs M (S + 144) 4 nc ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  exists R' pc', msteps DPImg.psegs (mkst R (zw tab_OR) M s6p_rom)
    (mkst R' (zw pc') (wbytes (wbytes (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1)))
                                      (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                              (zw (S + arr_get order_a h * 2 ^ 1 + 168))
                              (Z_to_le_bytes 2 ((hold + byte * 2 ^ bits) mod 2 ^ 3))) s6p_rom)
    /\ pc' = (if h + 1 <? nc then tab_O else tab_X)
    /\ getr R' 18 = zw ((hold + byte * 2 ^ bits) / 2 ^ 3) /\ getr R' 22 = zw (bits + 5) /\ getr R' 11 = zw (h + 1)
    /\ getr R' 10 = zw nc /\ getr R' 21 = zw (n - 1) /\ getr R' 12 = zw IB_ORDER
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 15; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits n nx byte h nc H2 H26 H23 H18 H21 H10 HFR HFRa HS HS2 HSa Hh Hb Hn Hnx Hby Hhh Hnc
    DfS OS OF DnF Rod Cnx Cby C140 Cnc WN W140 WL.
  unfold tab_OR, tab_O, tab_X. symex_pc_lit.
  pose proof (ib_order_range h Hhh) as Hor.
  assert (P2 : 2 ^ bits <= 2 ^ 2) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Lor : Z.lor bits 8 = bits + 8)
    by (assert (E : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct E as [-> | [-> | ->]]; reflexivity).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  destruct (Z.ltb_spec (h + 1) nc) as [Hc|Hc].
  - symex DPImg.psegs itOX_C 40%nat [true; false]
      [RVal (EVar 36%nat); RVal (EVar 41%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (18, EVar 34%nat); (22, EVar 35%nat);
       (10, EVar 38%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; n; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x31c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OE1" G end.
    symex_reg HR (18%bv : reg) as A18. symex_reg HR (22%bv : reg) as A21.
    rewrite Sll in Hms, A18. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A18 by lia.
    exists R', (addr! (AddrP.f_inflateBack + 0x304)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A18; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A21, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs itOX_C 40%nat [true; true]
      [RVal (EVar 36%nat); RVal (EVar 41%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (18, EVar 34%nat); (22, EVar 35%nat);
       (10, EVar 38%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 19); (38%nat, 2^31);
       (39%nat, 2^63); (40%nat, 256); (41%nat, 19)]
      NoRegions [FR; S; hold; bits; nc; arr_get order_a h; n; nx; byte; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x31c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OE2" G end.
    symex_reg HR (18%bv : reg) as A18. symex_reg HR (22%bv : reg) as A21.
    rewrite Sll in Hms, A18. replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in Hms, A18 by lia.
    exists R', (addr! (AddrP.f_inflateBack + 0x468)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [rewrite A18; f_equal; rewrite Z.mod_small by nia; reflexivity|].
    split; [rewrite A21, Lor; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
