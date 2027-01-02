(* unit-d (ZIB_P DIST,           ): the P twin of           's               on the plain dsl build: after the distance
   symbol (infback.c [:542-562]), from IbA_Dist3p.dd_T (+0xd54, after DROPBITS(here.bits): a0 = op & 64, a3 = op,
   s0 = val): an invalid distance code (+0xdb8: strm->msg through s1, mode = BAD,
   s8 = 24, to the dispatch) [dd_bad]; else offset = val and extra = op & 15 to state + 96 / + 100, s8 = 24, and
   extra = 0 to the "too far back" check (dt_C, +0xdfc) [do_x0], bits >= extra to the add (do_A, +0xddc) [do_xb],
   bits < extra to the loop's have test (do_L, +0xd98) [do_xl]. The loop is IbA_Dist1p's (+0xd74 the byte, +0xd94 the
   test at the bottom, in() at +0xda4 with ra = do_R +0xda8, the exit +0xdd8 reloading s0 = offset) [do_pull_loop,
   do_pull_exit, do_call, do_ret_fail]; the add offset += BITS(extra) (addw into s0, to state + 96) [do_add]; the check
   (wsize - (whave < wsize ? left : 0) >= offset) to MATCH's head (IbA_DistSp.dist_M, +0xe24) [dt_ok], or "invalid
   distance too far back" through +0x124 to the dispatch [dt_bad]. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_DistSp IbA_Dist3p.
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

Definition do_L : Z := (addr! (AddrP.f_inflateBack + 0xd40)).
Definition do_R : Z := (addr! (AddrP.f_inflateBack + 0xd50)).
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0xcf4 .. + 0xdac; as
   IbA_Dist1p's): the add is at + 0xd6c and takes a1 = -1 on entry (`li a1,-1` at + 0xd04 on the straight path,
   at + 0xd68 after the loop's last byte); no `s8 := 24` anywhere (the carried `x11 = 24` parts are `a1 = -1`);
   state in s3 (x19), strm in s11 (x27); in()'s descriptor from FR + 120 at the call *)
Definition do_A : Z := (addr! (AddrP.f_inflateBack + 0xd6c)).
Definition dt_C : Z := (addr! (AddrP.f_inflateBack + 0xd88)).
Definition doL_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xd40))] [].
Definition doA_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xd6c))] [].
Definition dtC_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xd88))] [].
Definition dM_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xdb0))] [].
Definition dD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition doI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition doF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** op & 64: strm->msg = "invalid distance code", mode = BAD, to the dispatch *)
Lemma dd_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw 64 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_T) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_11))
                                               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP H2 H26 H9 H10 HFR HFRa HS HS2 HSa HZ HZa HZF HZS HSF Cbad WS WZ.
  unfold dd_T, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex DPImg.psegs dD_C 20%nat [true] [RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit 64)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
    NoRegions [FR; S; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xcf4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBAD" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(* the three ways on from the symbol (op & 64 = 0): offset = val and extra = op & 15 stored, s8 = 24; extra = 0 to the
   check, bits >= extra to the add, bits < extra to the loop *)
Lemma do_x0 : forall (M : word -> option byte) (R : bvmap 5 word) (S op val : Z),
  getr R 19 = zw S -> getr R 10 = zw 0 -> getr R 13 = zw op -> getr R 8 = zw val ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= op < 256 -> Z.land op 15 = 0 -> 0 <= val < 2 ^ 16 ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_T) M s6p_rom)
                (mkst R' (zw dt_C) (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 val))
                                           (zw (S + 116)) (Z_to_le_bytes 4 0)) s6p_rom)
    /\ getr R' 10 = zw 0 /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op val H26 H10 H13 H8 HS HS2 HSa Hop H15 Hv WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  unfold dd_T, dt_C. symex_pc_lit.
  symex DPImg.psegs dtC_C 20%nat [false; true] (@nil (option expr))
    [(19, EVar 32%nat); (10, ELit 0); (13, EVar 33%nat); (8, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 256); (34%nat, 2^16)]
    NoRegions [S; op; val] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xcf4))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *. all: rewrite ?H15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOX0" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; rewrite <- ?E15, ?H15; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma do_xb : forall (M : word -> option byte) (R : bvmap 5 word) (S op val bits : Z),
  getr R 19 = zw S -> getr R 10 = zw 0 -> getr R 13 = zw op -> getr R 8 = zw val -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= op < 256 -> 0 < Z.land op 15 <= bits -> 0 <= bits < 64 ->
  0 <= val < 2 ^ 16 ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_T) M s6p_rom)
                (mkst R' (zw do_A) (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 val))
                                           (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6p_rom)
    /\ getr R' 10 = zw (Z.land op 15) /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op val bits H26 H10 H13 H8 H21 HS HS2 HSa Hop H15 Hb Hv WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold dd_T, do_A. symex_pc_lit.
  symex DPImg.psegs doA_C 20%nat [false; false; false] (@nil (option expr))
    [(19, EVar 32%nat); (10, ELit 0); (13, EVar 33%nat); (8, EVar 34%nat); (22, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 256); (34%nat, 2^16); (35%nat, 64)]
    NoRegions [S; op; val; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xcf4))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOXB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma do_xl : forall (M : word -> option byte) (R : bvmap 5 word) (S op val bits : Z),
  getr R 19 = zw S -> getr R 10 = zw 0 -> getr R 13 = zw op -> getr R 8 = zw val -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= op < 256 -> 0 <= bits < Z.land op 15 ->
  0 <= val < 2 ^ 16 ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_T) M s6p_rom)
                (mkst R' (zw do_L) (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 val))
                                           (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6p_rom)
    /\ getr R' 10 = zw (Z.land op 15) /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op val bits H26 H10 H13 H8 H21 HS HS2 HSa Hop H15 Hv WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold dd_T, do_L. symex_pc_lit.
  symex DPImg.psegs doL_C 20%nat [false; false; true] (@nil (option expr))
    [(19, EVar 32%nat); (10, ELit 0); (13, EVar 33%nat); (8, EVar 34%nat); (22, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 256); (34%nat, 2^16); (35%nat, 16)]
    NoRegions [S; op; val; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xcf4))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOXL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the offset's loop with have != 0: one byte from next; bits + 8 < extra: the have test again *)
Lemma do_pull_loop : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have -> getr R 10 = zw ex ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> bits + 8 < ex ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw do_L) M s6p_rom)
                (mkst R' (zw do_L) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [11; 12; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte ex H2 H18 H21 H20 H10 HFR HFRa Hh Hb Hhv Hnx Hby Hex Hlt DnF Cnx Cby WN.
  unfold do_L. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex DPImg.psegs doL_C 30%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat); (21, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^40); (34%nat, 41); (35%nat, 2^31); (36%nat, 16); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; hold; bits; have; ex; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xd40))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the offset's loop's last byte (extra <= bits + 8): s0 = offset from state + 96, to the add (a0 = extra) *)
Lemma do_pull_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex off : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have ->
  getr R 10 = zw ex ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> ex <= bits + 8 -> 0 <= off < 2 ^ 16 ->
  (S + 7176 <= FR + 128 \/ FR + 136 <= S) -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (S + 112) 4 off -> cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw do_L) M s6p_rom)
                (mkst R' (zw do_A) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ getr R' 8 = zw off /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [8; 11; 12; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex off H2 H26 H18 H21 H20 H10 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hle
    Hoff DfS DnF Coff Cnx Cby WN.
  unfold do_L, do_A. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex DPImg.psegs doA_C 30%nat [true; true] [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, EVar 36%nat);
     (10, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 16); (38%nat, 2^63);
     (39%nat, 256); (40%nat, 2^16)]
    NoRegions [FR; S; hold; bits; have; ex; nx; byte; off] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xd40))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the offset's loop with have = 0: up to in()'s entry (a0 = in()'s descriptor off FR + 120, a1 = &next, ra = do_R) *)
Lemma do_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw do_L) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw do_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold do_L, do_R. symex_pc_lit.
  symex DPImg.psegs doI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xd40))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: to in_fail (+0xf08), no register written *)
Lemma do_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw do_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold do_R. symex_pc_lit.
  symex DPImg.psegs doF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xd50))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma do_R_ret : ret_ok (zw do_R).
Proof. unfold do_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.

(** offset += BITS(extra) (addw into s0, to state + 96), DROPBITS(extra): to the check *)
Lemma do_add : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits ex off : Z),
  getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw ex -> getr R 8 = zw off ->
  getr R 11 = zw (-1) ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= ex <= 15 -> ex <= bits < 64 -> 0 <= off < 2 ^ 16 ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 116 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw do_A) M s6p_rom)
                (mkst R' (zw dt_C) (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (off + BITSv hold ex))) s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ ex) /\ getr R' 22 = zw (bits - ex) /\ getr R' 8 = zw (off + BITSv hold ex)
    /\ (forall q, reg_in q [8; 11; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits ex off H26 H18 H21 H10 H8 H11m HS HS2 HSa Hh Hex Hb Hoff WS.
  pose proof (BITSv_bound hold ex ltac:(lia)) as Bi.
  assert (P15 : 2 ^ ex <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Eb : Z.land (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) hold = BITSv hold ex) by (apply idx0_probe; lia).
  assert (Eb' : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) = BITSv hold ex)
    by (rewrite Z.land_comm; apply idx0_probe; lia).
  unfold do_A, dt_C. symex_pc_lit.
  symex DPImg.psegs dtC_C 14%nat (@nil bool) (@nil (option expr))
    [(19, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat); (10, EVar 35%nat); (8, EVar 36%nat); (11, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 16); (36%nat, 2^16)]
    NoRegions [S; hold; bits; ex; off] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xd6c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?Eb, ?Eb' in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOA" G end.
  exists R'. split; [rewrite szwrap32_small in Hms by lia; exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the "too far back" check: wsize - (whave < wsize ? left : 0) >= offset: to MATCH's head *)
Lemma dt_ok : forall (M : word -> option byte) (R : bvmap 5 word) (S ws wh left off : Z),
  getr R 19 = zw S -> getr R 20 = zw left -> getr R 8 = zw off ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= ws < 2 ^ 31 -> 0 <= wh < 2 ^ 31 -> 0 <= left <= ws ->
  0 <= off < 2 ^ 31 -> off <= ws - (if wh <? ws then left else 0) ->
  cell DPImg.psegs M (S + 72) 4 ws -> cell DPImg.psegs M (S + 76) 4 wh ->
  exists R', msteps DPImg.psegs (mkst R (zw dt_C) M s6p_rom) (mkst R' (zw dist_M) M s6p_rom)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S ws wh left off H26 H19 H8 HS HS2 HSa Hws Hwh Hl Hoff Hok Cws Cwh.
  unfold dt_C, dist_M. symex_pc_lit.
  symex DPImg.psegs dM_C 12%nat [true] [RVal (EVar 34%nat); RVal (EVar 35%nat)]
    [(19, EVar 32%nat); (20, EVar 33%nat); (8, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^31)]
    NoRegions [S; left; ws; wh; off] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xd88))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (destruct (Z.ltb_spec wh ws) as [Lw|Lw];
            [replace (szwrap 32 (0 - 1)) with (-1) by (vm_compute; reflexivity); rewrite Z.land_m1_l
            | replace (szwrap 32 (0 - 0)) with 0 by (vm_compute; reflexivity); rewrite Z.land_0_l];
            rewrite szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DTOK" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** ... too far back: strm->msg = "invalid distance too far back" (through +0x124), mode = BAD, to the dispatch *)
Lemma dt_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP ws wh left off : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 20 = zw left -> getr R 8 = zw off ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 <= ws < 2 ^ 31 -> 0 <= wh < 2 ^ 31 -> 0 <= left <= ws -> 0 <= off < 2 ^ 31 ->
  ws - (if wh <? ws then left else 0) < off ->
  (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (S + 72) 4 ws -> cell DPImg.psegs M (S + 76) 4 wh -> cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dt_C) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_12))
                                               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP ws wh left off H2 H26 H9 H19 H8 HFR HFRa HS HS2 HSa HZ HZa Hws Hwh Hl Hoff Hbad HZF HZS HSF Cws
    Cwh Cbad WS WZ.
  unfold dt_C, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex DPImg.psegs dD_C 20%nat [false] [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 16209);
                                         RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (20, EVar 35%nat); (8, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^31)]
    NoRegions [FR; S; ZP; left; ws; wh; off] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xd88))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (destruct (Z.ltb_spec wh ws) as [Lw|Lw];
            [replace (szwrap 32 (0 - 1)) with (-1) by (vm_compute; reflexivity); rewrite Z.land_m1_l
            | replace (szwrap 32 (0 - 0)) with 0 by (vm_compute; reflexivity); rewrite Z.land_0_l];
            rewrite szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DTBAD" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
