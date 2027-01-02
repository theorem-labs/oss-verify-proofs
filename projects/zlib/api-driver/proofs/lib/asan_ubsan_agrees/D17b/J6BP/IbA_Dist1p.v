(* unit-d (ZIB_P DIST,           ): the P twin of           's               on the plain dsl build: a length symbol's
   extra bits (infback.c [:511-519]), from IbA_DistSp.dist_E (+0xae8, `and a0,a1,64`, op in a1, val in s0). P keeps
   extra in a0 through its NEEDBITS(extra) loop and tests the bits at the loop's BOTTOM, so the loop is cut so:
   - +0xaf0 extra = op & 15 to state + 100; extra = 0 goes to the distance code's setup (dd_S, +0xbe0) with a2 = -1;
     bits >= extra to the add (dx_A, +0xbc0, s0 = length); else to the have test (dx_L, +0xb28);
   - from dx_L with have != 0: one byte off next (+0xb04), then bits >= extra (+0xb24) to +0xbbc (s0 = length
     from state + 92) and the add, else dx_L again;
   - from dx_L with have = 0: in() (a0 = s9, a1 = &next, ra = dx_R +0xb38); in() answering 0 goes to in_fail (+0xf08);
   - the add (+0xbc0): length += BITS(extra) to state + 92, DROPBITS(extra), a2 = -1, to dd_S. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_DistSp.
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

(* the code points: the loop's have test, in()'s return there, the add, the distance code's setup *)
Definition dx_L : Z := (addr! (AddrP.f_inflateBack + 0xad0)).
Definition dx_R : Z := (addr! (AddrP.f_inflateBack + 0xae0)).
(* zlib 1.4 (                 , read off inflateBack + 0xa8c .. + 0xb78): the add is at + 0xb5c and takes a1 = -1
   on entry (set at + 0xa9c on the straight path, at + 0xb58 after the loop's last byte); 1.3.1 set a2 = -1 inside
   the add (+ 0xbc0) and kept it for the distance code's setup, which at 1.4 sets its own (+ 0xb80). So in this
   text every `a2 = -1` conclusion is `a1 = -1` where 1.4 has it (de_x0, de_xb, dx_pull_exit) and is gone from
   dx_add; dx_add takes `a1 = -1`. STATEMENT EDITS, each a 1.4 code fact. *)
Definition dx_A : Z := (addr! (AddrP.f_inflateBack + 0xb5c)).
Definition dd_S : Z := (addr! (AddrP.f_inflateBack + 0xb78)).
Definition dxL_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xad0))] [].
Definition dxA_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xb5c))] [].
Definition ddS_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xb78))] [].
Definition dxI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition dxF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** a length symbol, extra = 0: to the distance code's setup (a2 = -1) *)
Lemma de_x0 : forall (M : word -> option byte) (R : bvmap 5 word) (S op : Z),
  getr R 19 = zw S -> getr R 11 = zw op ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 64 = 0 -> Z.land op 15 = 0 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 0)) s6p_rom)
    /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op H26 H11 HS HS2 HSa Hop H64 H15 WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  unfold dist_E, dd_S. symex_pc_lit.
  symex DPImg.psegs ddS_C 12%nat [false; true] (@nil (option expr))
    [(19, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 256)]
    NoRegions [S; op] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa8c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *. all: rewrite ?H15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DX0" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** extra > 0 and bits >= extra: to the add (a0 = extra) *)
Lemma de_xb : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 11 = zw op -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 64 = 0 ->
  0 < Z.land op 15 <= bits -> 0 <= bits < 64 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6p_rom)
    /\ getr R' 10 = zw (Z.land op 15) /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op bits H26 H11 H21 HS HS2 HSa Hop H64 H15 Hb WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold dist_E, dx_A. symex_pc_lit.
  symex DPImg.psegs dxA_C 12%nat [false; false; false] (@nil (option expr))
    [(19, EVar 32%nat); (11, EVar 33%nat); (22, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 256); (34%nat, 64)]
    NoRegions [S; op; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa8c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits < extra: to the loop's have test (a0 = extra) *)
Lemma de_xl : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 11 = zw op -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 64 = 0 ->
  0 <= bits < Z.land op 15 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6p_rom)
    /\ getr R' 10 = zw (Z.land op 15)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op bits H26 H11 H21 HS HS2 HSa Hop H64 Hb WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold dist_E, dx_L. symex_pc_lit.
  symex DPImg.psegs dxL_C 12%nat [false; false; true] (@nil (option expr))
    [(19, EVar 32%nat); (11, EVar 33%nat); (22, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 256); (34%nat, 16)]
    NoRegions [S; op; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa8c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop with have != 0: one byte from next; bits + 8 < extra: the have test again *)
Lemma dx_pull_loop : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have -> getr R 10 = zw ex ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> bits + 8 < ex ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [11; 12; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte ex H2 H18 H21 H20 H10 HFR HFRa Hh Hb Hhv Hnx Hby Hex Hlt DnF Cnx Cby WN.
  unfold dx_L. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex DPImg.psegs dxL_C 30%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat); (21, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^40); (34%nat, 41); (35%nat, 2^31); (36%nat, 16); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; hold; bits; have; ex; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xad0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's last byte (extra <= bits + 8): s0 = length from state + 92, to the add (a0 = extra) *)
Lemma dx_pull_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex len : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have ->
  getr R 10 = zw ex ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> ex <= bits + 8 -> 0 <= len < 2 ^ 16 ->
  (S + 7176 <= FR + 128 \/ FR + 136 <= S) -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (S + 108) 4 len -> cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ getr R' 8 = zw len /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [8; 11; 12; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex len H2 H26 H18 H21 H20 H10 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hle
    Hlen DfS DnF Clen Cnx Cby WN.
  unfold dx_L, dx_A. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex DPImg.psegs dxA_C 30%nat [true; true] [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, EVar 36%nat);
     (10, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 16); (38%nat, 2^63);
     (39%nat, 256); (40%nat, 2^16)]
    NoRegions [FR; S; hold; bits; have; ex; nx; byte; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xad0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop with have = 0: up to in()'s entry (a0 = in()'s descriptor off FR + 120, a1 = &next, ra = dx_R) *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0xad0 .. + 0xadc): the descriptor is loaded
   from the frame cell FR + 120 (1.3.1 kept it in s9) *)
Lemma dx_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw dx_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold dx_L, dx_R. symex_pc_lit.
  symex DPImg.psegs dxI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xad0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: to in_fail (+0xf08), no register written *)
Lemma dx_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dx_R. symex_pc_lit.
  symex DPImg.psegs dxF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xae0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dx_R_ret : ret_ok (zw dx_R).
Proof. unfold dx_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.

(** length += BITS(extra), DROPBITS(extra): to the distance code's setup (a1 = -1 on entry at 1.4) *)
Lemma dx_add : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits ex len : Z),
  getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw ex -> getr R 8 = zw len ->
  getr R 11 = zw (-1) ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= ex <= 15 -> ex <= bits < 64 -> 0 <= len < 2 ^ 16 ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_A) M s6p_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + BITSv hold ex))) s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ ex) /\ getr R' 22 = zw (bits - ex)
    /\ (forall q, reg_in q [11; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits ex len H26 H18 H21 H10 H8 H11m HS HS2 HSa Hh Hex Hb Hlen WS.
  pose proof (BITSv_bound hold ex ltac:(lia)) as Bi.
  assert (P15 : 2 ^ ex <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Eb : Z.land (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) hold = BITSv hold ex) by (apply idx0_probe; lia).
  assert (Eb' : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) = BITSv hold ex)
    by (rewrite Z.land_comm; apply idx0_probe; lia).
  unfold dx_A, dd_S. symex_pc_lit.
  symex DPImg.psegs ddS_C 14%nat (@nil bool) (@nil (option expr))
    [(19, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat); (10, EVar 35%nat); (8, EVar 36%nat); (11, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 16); (36%nat, 2^16)]
    NoRegions [S; hold; bits; ex; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb5c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?Eb, ?Eb' in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXA" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
