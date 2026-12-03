(* ZIB_P, IbA_Tab2p (mmap-port): the P twin of              (       ), re-cut on the plain image's code: TABLE's
   counts (+0x258: nlen / ndist / ncode, the "too many" check, its BAD exit +0x11c -> +0x124 -> the dispatch) and the
   order loop's body (head +0x314 with s0 = 2, a0 = ncode, a1 = have; lens[order[have]] = BITS(3) at +0x2d8; back to the
   head, or on to the zero fill at +0x478). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_Tab1p.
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

(* the order loop's head and its exit (the zero fill) *)
Definition tab_O : Z := (addr! (AddrP.f_inflateBack + 0x304)).
Definition tab_X : Z := (addr! (AddrP.f_inflateBack + 0x468)).
Definition itO_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x304))] [].
Definition itOX_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x304)); (addr! (AddrP.f_inflateBack + 0x468))] [].

Lemma ib_order_range : forall i, 0 <= i < 19 -> 0 <= arr_get order_a i < 19.
Proof.
  intros i Hi.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  repeat (destruct E as [->|E]; [vm_compute; split; [intro HH; discriminate HH | reflexivity]|]).
  subst i. vm_compute; split; [intro HH; discriminate HH | reflexivity].
Qed.

(* infback.c's own copy of order[19] in the P image (inflate.c's is J6P's A6P_ORDER) *)
Definition IB_ORDER : Z := AddrP.d_inflateBack__order.
Lemma iborder_chk : chk_rom DPImg.psegs IB_ORDER (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma iborder_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem IB_ORDER 2 2 19 (arr_get order_a).
Proof.
  intros mem HM.
  apply (tab16_cells DPImg.psegs IB_ORDER order_a 19 mem iborder_chk order6p_u16); [| unfold IB_ORDER; lia | unfold IB_ORDER; lia].
  intros x Hx. apply HM. unfold IB_ORDER, ROD6P_LO, ROD6P_HI in *. lia.
Qed.

Lemma ib_order_read : forall mem (a : Z) i e,
  rod6p_clear mem -> 0 <= i < 19 -> a = IB_ORDER + 2 * i -> e = arr_get order_a i ->
  exists bs, rdn DPImg.psegs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a i e HM Hi -> ->. pose proof (iborder_cells mem HM i Hi) as Ci. unfold cell in Ci.
  pose proof (ib_order_range i Hi) as Hr.
  eexists. split; [exact Ci|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 2) with 16. lia.
Qed.

Local Ltac order_read :=
  lazymatch goal with
  | H : rod6p_clear ?m |- exists bs, rdn DPImg.psegs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(** the counts, both in range: to the order loop's head (a0 = ncode, a1 = have = 0 and at state + 156) *)
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x248 .. + 0x320): after the
   counts 1.4 loads s0 from the frame constant 72(sp) = state + 160 (`ld s0,72(sp)` at + 0x294; it is inflate_table's
   fourth argument later, + 0x4c0), where 1.3.1 set s0 = 2 for the order loop's compare; the 1.4 order loop compares
   with its own `li a2,2` (+ 0x304). So `s0 = 2` is `s0 = state + 160`, tab_dec_ok reads the frame, and tab_ord_a
   takes no fact about s0; bits is in s6 (x22). *)
Lemma tab_dec_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= hold < 2 ^ 64 -> 14 <= bits < 64 ->
  hold mod 2 ^ 5 <= 29 -> hold mod 2 ^ 10 / 2 ^ 5 < 30 ->
  (S + 160 <= FR \/ FR + 240 <= S + 144) -> cell DPImg.psegs M (FR + 72) 8 (S + 160) ->
  (forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_E) M s6p_rom)
    (mkst R' (zw tab_O)
       (wbytes (wbytes (wbytes (wbytes M (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                               (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                       (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
               (zw (S + 156)) (Z_to_le_bytes 4 0)) s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ 14) /\ getr R' 22 = zw (bits - 14) /\ getr R' 8 = zw (S + 160)
    /\ getr R' 10 = zw (hold mod 2 ^ 14 / 2 ^ 10 + 4) /\ getr R' 11 = zw 0
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 14; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb Hn Hd DSF C72 WS.
  unfold tab_E, tab_O. symex_pc_lit.
  symex DPImg.psegs itO_C 30%nat [false; false] [RVal (EAdd (EVar 32%nat) (ELit 160))]
    [(19, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat); (2, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63)]
    NoRegions [S; hold; bits; FR] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x248))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DOK" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?Z.mod_small by lia; lia]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** a count out of range: msg "too many length or distance symbols" (+0x11c), mode = BAD (+0x124), a0 = mode, to the
    dispatch *)
Lemma tab_dec_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 <= hold < 2 ^ 64 -> 14 <= bits < 64 ->
  (29 < hold mod 2 ^ 5 \/ 30 <= hold mod 2 ^ 10 / 2 ^ 5) ->
  (S + 160 <= FR \/ FR + 240 <= S + 144) -> (ZP + 56 <= S + 144 \/ S + 160 <= ZP + 48) ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_E) M s6p_rom)
    (mkst R' (zw pcb_disp)
       (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                                       (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                               (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                       (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_2))
               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ 14) /\ getr R' 22 = zw (bits - 14) /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP hold bits H2 H26 H9 H18 H21 HFR HFRa HS HSa HZ HZa Hh Hb Hbad D1 D2 D3 D4 Cbad WS WZ WM.
  unfold tab_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct (Z_le_gt_dec (hold mod 2 ^ 5) 29) as [Hn|Hn].
  - assert (Hd : 30 <= hold mod 2 ^ 10 / 2 ^ 5) by lia.
    symex DPImg.psegs itD_C 30%nat [false; true] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 36%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x248))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs itD_C 30%nat [true] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 36%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x248))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the order loop, bits >= 3: have + 1 to a1 and state + 140, lens[order[have]] = hold & 7 (a2 = order's base); back
    to the head while have + 1 < ncode (a0), else to the zero fill *)
Lemma tab_ord_a : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits h nc : Z),
  getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 11 = zw h -> getr R 10 = zw nc ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 3 <= bits < 64 -> 0 <= h < 19 -> 0 <= nc < 2 ^ 31 ->
  (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) -> rod6p_clear M ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  exists R' pc', msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom)
    (mkst R' (zw pc') (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                              (zw (S + arr_get order_a h * 2 ^ 1 + 168)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) s6p_rom)
    /\ pc' = (if h + 1 <? nc then tab_O else tab_X)
    /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 11 = zw (h + 1)
    /\ getr R' 12 = zw IB_ORDER
    /\ (forall q, reg_in q [11; 12; 13; 14; 15; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits h nc H26 H23 H18 H21 H11 H10 HS HS2 HSa Hh Hb Hhv Hnc OS Rod W140 WL.
  unfold tab_O, tab_X. symex_pc_lit.
  pose proof (ib_order_range h Hhv) as Hor.
  destruct (Z.ltb_spec (h + 1) nc) as [Hc|Hc].
  - symex DPImg.psegs itOX_C 30%nat [true; false] [RVal (EVar 36%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168)); (18, EVar 33%nat); (22, EVar 34%nat);
       (11, EVar 37%nat); (10, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^31); (36%nat, 19); (37%nat, 19)]
      NoRegions [S; hold; bits; nc; arr_get order_a h; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x304))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OA1" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x304)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs itOX_C 30%nat [true; true] [RVal (EVar 36%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168)); (18, EVar 33%nat); (22, EVar 34%nat);
       (11, EVar 37%nat); (10, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^31); (36%nat, 19); (37%nat, 19)]
      NoRegions [S; hold; bits; nc; arr_get order_a h; h] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x304))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFT-OA2" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x468)). split; [symex_pc_lit; exact Hms|]. split; [reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
