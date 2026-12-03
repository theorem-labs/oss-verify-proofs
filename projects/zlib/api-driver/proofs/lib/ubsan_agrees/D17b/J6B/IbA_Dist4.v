(* E24b, IbA_Dist4 (          ): after the distance symbol (infback.c [:542-562];          0xfb8): an invalid
   distance code (op & 64), or offset = val and extra = op & 15 to state + 96 / + 100, the NEEDBITS(extra) loop at
   0xfd8 (in()'s return 0xfe8), 0x102c offset += BITS(extra), 0x1050 the "too far back" check: to the copy (0x1078) or
   to "invalid distance too far back". *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_LenSym2 IbA_Dist3.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma land64_cases : forall x, Z.land x 64 = 0 \/ Z.land x 64 = 64.
Proof.
  intros x. destruct (Z.testbit x 6) eqn:T; [right | left]; apply Z.bits_inj'; intros n Hn; rewrite Z.land_spec.
  - destruct (Z.eq_dec n 6) as [->|N]; [rewrite T; reflexivity|].
    change 64 with (2 ^ 6). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
  - rewrite Z.bits_0. destruct (Z.eq_dec n 6) as [->|N]; [rewrite T; reflexivity|].
    change 64 with (2 ^ 6). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Definition do_L : Z := (addr! (AddrU.f_inflateBack + 0xfa0)).
Definition do_R : Z := (addr! (AddrU.f_inflateBack + 0xfb0)).
Definition do_A : Z := (addr! (AddrU.f_inflateBack + 0xff4)).
Definition dt_C : Z := (addr! (AddrU.f_inflateBack + 0x1018)).
Definition dc_S : Z := (addr! (AddrU.f_inflateBack + 0x1040)).
Definition doL_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xfa0))] [].
Definition doA_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xff4))] [].
Definition dtC_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x1018))] [].
Definition dcS_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x1040))] [].
Definition dD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition doI_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition doF_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

(** op & 64: strm->msg = "invalid distance code", mode = BAD, to the dispatch *)
Lemma dd_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 11 = zw 64 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dd_T) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_11))
                                               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP H2 H26 H11 HFR HFRa HS HS2 HSa HZ HZa HZF HZS HSF CZ Cbad WS WZ.
  unfold dd_T, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex s6u_segs dD_C 16%nat [true] [RVal (EVar 34%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (11, ELit 64)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
    NoRegions [FR; S; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xf80))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBAD" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(* the three ways on from the symbol: extra = 0 (to the check, a2 = offset), bits >= extra (to offset += BITS(extra),
   a1 = extra), bits < extra (to the loop, s2 = bits) *)
Lemma do_x0 : forall (M : word -> option byte) (R : bvmap 5 word) (S c bits : Z),
  getr R 19 = zw S -> getr R 11 = zw 0 -> getr R 14 = zw (code_op c) -> getr R 12 = zw c -> getr R 25 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= c < 2 ^ 32 -> Z.land (code_op c) 15 = 0 -> 0 <= bits < 64 ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dd_T) M s6u_rom)
                (mkst R' (zw dt_C) (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (code_val c)))
                                           (zw (S + 116)) (Z_to_le_bytes 4 0)) s6u_rom)
    /\ getr R' 12 = zw (code_val c)
    /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S c bits H26 H11 H14 H12 H24 HS HS2 HSa Hc H15 Hb WS.
  pose proof (code_op_range c). pose proof (code_val_range c).
  destruct (code_fields c Hc) as (Eop & Eval & Ebits & Ec).
  assert (E15 : Z.land (code_op c) 15 = code_op c mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  unfold dd_T, dt_C. symex_pc_lit.
  symex s6u_segs dtC_C 12%nat [false; true] (@nil (option expr))
    [(19, EVar 32%nat); (11, ELit 0); (14, EVar 33%nat); (12, EVar 34%nat); (25, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 256); (34%nat, 2^32); (35%nat, 64)]
    NoRegions [S; code_op c; c; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xf80))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15, ?H15, ?Eval in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOX0" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Eval; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma do_xb : forall (M : word -> option byte) (R : bvmap 5 word) (S c bits : Z),
  getr R 19 = zw S -> getr R 11 = zw 0 -> getr R 14 = zw (code_op c) -> getr R 12 = zw c -> getr R 25 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= c < 2 ^ 32 -> 0 < Z.land (code_op c) 15 <= bits -> bits < 64 ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dd_T) M s6u_rom)
                (mkst R' (zw do_A) (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (code_val c)))
                                           (zw (S + 116)) (Z_to_le_bytes 4 (Z.land (code_op c) 15))) s6u_rom)
    /\ getr R' 11 = zw (Z.land (code_op c) 15)
    /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S c bits H26 H11 H14 H12 H24 HS HS2 HSa Hc H15 Hb WS.
  pose proof (code_op_range c). pose proof (code_val_range c).
  destruct (code_fields c Hc) as (Eop & Eval & Ebits & Ec).
  assert (E15 : Z.land (code_op c) 15 = code_op c mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound (code_op c) (2 ^ 4) ltac:(lia)) as L15.
  unfold dd_T, do_A. symex_pc_lit.
  symex s6u_segs doA_C 12%nat [false; false; true] (@nil (option expr))
    [(19, EVar 32%nat); (11, ELit 0); (14, EVar 33%nat); (12, EVar 34%nat); (25, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 256); (34%nat, 2^32); (35%nat, 64)]
    NoRegions [S; code_op c; c; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xf80))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15, ?Eval in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOXB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma do_xl : forall (M : word -> option byte) (R : bvmap 5 word) (S c bits : Z),
  getr R 19 = zw S -> getr R 11 = zw 0 -> getr R 14 = zw (code_op c) -> getr R 12 = zw c -> getr R 25 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= c < 2 ^ 32 -> 0 <= bits < Z.land (code_op c) 15 ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dd_T) M s6u_rom)
                (mkst R' (zw do_L) (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (code_val c)))
                                           (zw (S + 116)) (Z_to_le_bytes 4 (Z.land (code_op c) 15))) s6u_rom)
    /\ getr R' 18 = zw bits
    /\ (forall q, reg_in q [11; 12; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S c bits H26 H11 H14 H12 H24 HS HS2 HSa Hc Hb WS.
  pose proof (code_op_range c). pose proof (code_val_range c).
  destruct (code_fields c Hc) as (Eop & Eval & Ebits & Ec).
  assert (E15 : Z.land (code_op c) 15 = code_op c mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound (code_op c) (2 ^ 4) ltac:(lia)) as L15.
  unfold dd_T, do_L. symex_pc_lit.
  symex s6u_segs doL_C 12%nat [false; false; false] (@nil (option expr))
    [(19, EVar 32%nat); (11, ELit 0); (14, EVar 33%nat); (12, EVar 34%nat); (25, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 256); (34%nat, 2^32); (35%nat, 16)]
    NoRegions [S; code_op c; c; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xf80))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15, ?Eval in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOXL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the offset's extra loop: one byte, then the head again (s2 + 8 < extra) *)
Lemma do_pull_loop : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 25 = zw bits ->
  getr R 10 = zw have -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> bits + 8 < ex ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) -> (nx + 1 <= S \/ S + 7176 <= nx) ->
  cell s6u_segs M (S + 116) 4 ex -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw do_L) M s6u_rom)
                (mkst R' (zw do_L) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 25 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex H2 H26 H8 H18 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hlt
    DfS DnF DnS Cex Cnx Cby WN.
  unfold do_L. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs doL_C 30%nat [true; false; false; true] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (18, EVar 35%nat); (25, EVar 35%nat); (10, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 16)]
    NoRegions [FR; S; hold; bits; have; nx; byte; ex] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xfa0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the offset's extra loop's last byte: to offset += BITS(extra) (a1 = extra) *)
Lemma do_pull_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 25 = zw bits ->
  getr R 10 = zw have -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> ex <= bits + 8 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) -> (nx + 1 <= S \/ S + 7176 <= nx) ->
  cell s6u_segs M (S + 116) 4 ex -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw do_L) M s6u_rom)
                (mkst R' (zw do_A) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (have - 1)
    /\ getr R' 11 = zw ex
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex H2 H26 H8 H18 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hle
    DfS DnF DnS Cex Cnx Cby WN.
  unfold do_L, do_A. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs doA_C 30%nat [true; false; false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat);
                                                                   RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (18, EVar 35%nat); (25, EVar 35%nat); (10, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 16)]
    NoRegions [FR; S; hold; bits; have; nx; byte; ex] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xfa0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma do_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw do_L) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw do_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H10 H21 HFR HFRa HCP C136.
  unfold do_L, do_R. symex_pc_lit.
  symex s6u_segs doI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xfa0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma do_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw do_R) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold do_R. symex_pc_lit.
  symex s6u_segs doF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xfb0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma do_R_ret : ret_ok (zw do_R).
Proof. unfold do_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.

(** offset += BITS(extra), DROPBITS(extra): to the check (a2 = the new offset) *)
Lemma do_add : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits ex off : Z),
  getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 11 = zw ex ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= ex <= 15 -> ex <= bits < 64 -> 0 <= off < 2 ^ 16 ->
  cell s6u_segs M (S + 112) 4 off ->
  (forall x : word, S + 112 <= bv_unsigned x < S + 116 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw do_A) M s6u_rom)
                (mkst R' (zw dt_C) (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (off + BITSv hold ex))) s6u_rom)
    /\ getr R' 8 = zw (hold / 2 ^ ex) /\ getr R' 25 = zw (bits - ex) /\ getr R' 12 = zw (off + BITSv hold ex)
    /\ (forall q, reg_in q [8; 11; 12; 13; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits ex off H26 H8 H24 H11 HS HS2 HSa Hh Hex Hb Hoff Coff WS.
  pose proof (BITSv_bound hold ex ltac:(lia)) as Bi.
  assert (P15 : 2 ^ ex <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Eb : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) = BITSv hold ex)
    by (rewrite Z.land_comm; apply idx0_probe; lia).
  unfold do_A, dt_C. symex_pc_lit.
  symex s6u_segs dtC_C 14%nat (@nil bool) [RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat); (11, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 16); (37%nat, 2^16)]
    NoRegions [S; hold; bits; ex; 0; off] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xff4))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?Eb in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOA" G end.
  rewrite ?szwrap32_small in Hms by lia.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Eb; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the check: wsize - (whave < wsize ? left : 0) >= offset: to the copy *)
Lemma dt_ok : forall (M : word -> option byte) (R : bvmap 5 word) (S ws wh left off : Z),
  getr R 19 = zw S -> getr R 20 = zw left -> getr R 12 = zw off ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= ws < 2 ^ 31 -> 0 <= wh < 2 ^ 31 -> 0 <= left <= ws ->
  0 <= off < 2 ^ 31 -> off <= ws - (if wh <? ws then left else 0) ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 76) 4 wh ->
  exists R', msteps s6u_segs (mkst R (zw dt_C) M s6u_rom) (mkst R' (zw dc_S) M s6u_rom)
    /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S ws wh left off H26 H19 H12 HS HS2 HSa Hws Hwh Hl Hoff Hok Cws Cwh.
  unfold dt_C, dc_S. symex_pc_lit.
  symex s6u_segs dcS_C 12%nat [true] [RVal (EVar 34%nat); RVal (EVar 35%nat)]
    [(19, EVar 32%nat); (20, EVar 33%nat); (12, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^31)]
    NoRegions [S; left; ws; wh; off] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1018))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (destruct (Z.ltb_spec wh ws) as [Lw|Lw];
            [replace (szwrap 32 (0 - 1)) with (-1) by (vm_compute; reflexivity); rewrite Z.land_m1_l
            | replace (szwrap 32 (0 - 0)) with 0 by (vm_compute; reflexivity); rewrite Z.land_0_l];
            rewrite szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DTOK" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** ... too far back: strm->msg = "invalid distance too far back", mode = BAD, to the dispatch *)
Lemma dt_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP ws wh left off : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 20 = zw left -> getr R 12 = zw off ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 <= ws < 2 ^ 31 -> 0 <= wh < 2 ^ 31 -> 0 <= left <= ws -> 0 <= off < 2 ^ 31 ->
  ws - (if wh <? ws then left else 0) < off ->
  (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 76) 4 wh ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dt_C) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_10))
                                               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP ws wh left off H2 H26 H19 H12 HFR HFRa HS HS2 HSa HZ HZa Hws Hwh Hl Hoff Hbad HZF HZS HSF Cws
    Cwh CZ Cbad WS WZ.
  unfold dt_C, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex s6u_segs dD_C 20%nat [false] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (ELit 16209);
                                      RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (20, EVar 34%nat); (12, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^63)]
    NoRegions [FR; S; left; ws; wh; off; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1018))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (destruct (Z.ltb_spec wh ws) as [Lw|Lw];
            [replace (szwrap 32 (0 - 1)) with (-1) by (vm_compute; reflexivity); rewrite Z.land_m1_l
            | replace (szwrap 32 (0 - 0)) with 0 by (vm_compute; reflexivity); rewrite Z.land_0_l];
            rewrite szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DTBAD" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
