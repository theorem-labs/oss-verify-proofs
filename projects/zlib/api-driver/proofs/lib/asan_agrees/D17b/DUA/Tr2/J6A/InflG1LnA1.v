(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1LnA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): LENGTH, part 1: the walks (                 ). LENGTH reads
   wrap (frame 400 = S + 16) and flags (t4 = S + 24), each behind its shadow check:
   - iln_nw / iln_nf: wrap = 0, or flags = 0: +0x4ac4, mode := DONE (frame 488 - 1), into DONE's code (+0x4ad8);
   - iln_skip: bits > 31: on to +0x2528 (a2 = wrap);
   - iln_head: bits <= 31: a1 = a4 = next, a5 = bits, to the loop's head (+0x24d0);
   - iln_dry: have = 0 at the head: +0x49b0, s5 := a4, s11 := ret (frame 296), next_out's shadow, to inf_leave;
   - iln_step_h / iln_step_e: one byte, back to the head (old bits <= 23) or on to +0x2528 (old bits >= 24);
   - iln_x0 / iln_xok: +0x2528 with wrap & 4 = 0, or hold = total mod 2^32 (lwu of S + 40, frame 304): +0x4abc,
     INITBITS, mode := DONE, into DONE's code;
   - iln_xbad: hold <> total mod 2^32: frame 496 := next, strm->msg := "incorrect length check" (.str.18, frame 224),
     mode := BAD, the dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*            11-15 AddrAStr not ported (                 ): its d_inflate__str_18 = AddrA.d_inflate____str__18, "incorrect length check" by content *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1BdA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.
Local Ltac fin := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc;
                  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

Definition iln_A : Z := (addr! (AddrA.f_inflate + 0x23d0)).
Definition iln_H : Z := (addr! (AddrA.f_inflate + 0x2428)).
Definition iln_X : Z := (addr! (AddrA.f_inflate + 0x2480)).
Definition ilnD_C : cfg := CFG [] [] [] [idn_A] [].
Definition ilnX_C : cfg := CFG [] [] [] [iln_X] [].
Definition ilnH_C : cfg := CFG [] [] [] [iln_H] [].
Definition ilnL_C : cfg := CFG [] [] [] [pca_leave] [].
Definition ilnP_C : cfg := CFG [] [] [] [ihd_D] [].

(** the arm's head: wrap and flags *)
Section Head.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S wrap fu x bits : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis Hfu : 0 <= fu < 2 ^ 32.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis C16 : cell s6a_segs M (S + 16) 4 wrap.
  Hypothesis C24 : cell s6a_segs M (S + 28) 4 fu.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    rewrite shadow_of_div in R8, R16, R24; unfold SHB in R8, R16, R24;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  (** wrap = 0: mode := DONE, DONE's code *)
  Lemma iln_nw : wrap = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros ->. pre. unfold iln_A, idn_A.
    symexF s6a_segs ilnD_C 30%nat [true; false; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (1, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^48)]
      NoRegions [FA; S + 16; (S + 8) / 2 ^ 3; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNNW" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNNW" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, flags = 0: mode := DONE, DONE's code *)
  Lemma iln_nf : wrap <> 0 -> fu = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 ->. pre. unfold iln_A, idn_A.
    symexF s6a_segs ilnD_C 30%nat [true; true; true; false; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (1, EVar 35%nat);
       (28, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 8); (37%nat, 2^48)]
      NoRegions [FA; S + 16; (S + 8) / 2 ^ 3; S + 8; wrap; S + 28] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNNF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNNF" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, flags <> 0, bits > 31: on to +0x2528 with a2 = wrap *)
  Lemma iln_skip : wrap <> 0 -> szwrap 32 fu mod 2 ^ 64 <> 0 -> 32 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw iln_X) M s6a_rom)
      /\ getr R' 12 = zw wrap
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 Hf0 B32. pre. unfold iln_A, iln_X.
    symexF s6a_segs ilnX_C 30%nat [true; true; true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (28, EVar 37%nat); (19, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (36%nat, 8); (37%nat, 2^48); (38%nat, 2^32); (39%nat, 64)]
      NoRegions [FA; S + 16; 0; 0; wrap; S + 28; fu; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNSK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNSK" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                                             | match goal with |- ?G => idtac "G12" G end; fail])|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, flags <> 0, bits <= 31: to the loop's head, a1 = a4 = next, a5 = bits, a2 = wrap *)
  Lemma iln_head : wrap <> 0 -> szwrap 32 fu mod 2 ^ 64 <> 0 -> bits <= 31 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw iln_H) M s6a_rom)
      /\ getr R' 12 = zw wrap /\ getr R' 11 = zw x /\ getr R' 14 = zw x /\ getr R' 15 = zw bits
      /\ (forall q, reg_in q [11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 Hf0 B31. pre. unfold iln_A, iln_H.
    symexF s6a_segs ilnH_C 30%nat [true; true; true; true; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (28, EVar 37%nat); (19, EVar 39%nat); (26, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (36%nat, 8); (37%nat, 2^48); (38%nat, 2^32); (39%nat, 32); (40%nat, 2^64)]
      NoRegions [FA; S + 16; 0; 0; wrap; S + 28; fu; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNHD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNHD" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                                             | match goal with |- ?G => idtac "G12" G end; fail])|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Head.

(** have = 0 at the head: s5 := a4, s11 := ret, next_out's shadow, inf_leave *)
Lemma iln_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP x ret : Z),
  getr R 27 = zw 0 -> getr R 14 = zw x -> getr R 9 = zw FA -> getr R 21 = zw SHB -> 0 <= x < 2 ^ 64 ->
  0 < FA < 2 ^ 59 -> 0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= ret < 2 ^ 64 -> LayoutA.amem_rng ZP 112 ->
  shz0 s6a_segs M ZP 112 -> cell s6a_segs M (FA + 288) 8 ret ->
  cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) -> rng RNG FA 640 ->
  rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
    /\ getr R' 26 = zw x /\ getr R' 23 = zw ret
    /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP x ret H24 H14 H9 H25 Hx HFA HZ HZa Hret AmZ Zz C296 C368 FpF FpZs.
  unfold SHB in H25. pose proof AmZ as AmZ'.
  pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24. rewrite shadow_of_div in R24. unfold SHB in R24.
  pose proof AmZ as AmZ2. unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2.
  assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold iln_H, pca_leave.
  symexF s6a_segs ilnL_C 20%nat [false; true] [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
    [(27, ELit 0); (14, EVar 33%nat); (9, EVar 32%nat); (21, ELit 2147450880)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^48)]
    NoRegions [FA; x; ret; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
  all: fin.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNDRY" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNDRY" T end; fail]|].
  split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0). LENGTH's loop keeps
    a1 = x, a4 = x, a5 = bits (a3 = the old bits, a6 = 24) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H14 : getr R 14 = zw x.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 31.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Variable RNG : footprint.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 31 ltac:(lia) ltac:(lia)) as P31.

  Local Ltac post HR Hfr :=
    split; [rg HR (20%bv : reg) ltac:(first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G26" G end; fail])|];
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (15%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 23: back to the head *)
  Lemma iln_step_h : bits <= 23 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw iln_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hb23. pre. unfold iln_H.
    pose proof (Z.pow_le_mono_r 2 bits 23 ltac:(lia) ltac:(lia)) as P23.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ilnH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ilnH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNH1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 24: on past the loop to +0x2528 *)
  Lemma iln_step_e : 24 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw iln_X) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hb24. pre. unfold iln_H, iln_X.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ilnX_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ilnX_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.

(** past the loop (+0x2528) *)
Section X.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP wrap hold tot x : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H12 : getr R 12 = zw wrap.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Ht : 0 <= tot < 2 ^ 32.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C304 : cell s6a_segs M (FA + 296) 8 (S + 48).
  Hypothesis C40 : cell s6a_segs M (S + 48) 4 tot.
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 48) ltac:(lia)) as R40;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    rewrite shadow_of_div in R8, R40, R48; unfold SHB in R8, R40, R48;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (DZ48 : 0 <= (ZP + 48) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  (** wrap & 4 = 0: INITBITS, mode := DONE, DONE's code *)
  Lemma iln_x0 : Z.land wrap 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_X) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4. pre. unfold iln_X, idn_A.
    symexF s6a_segs ilnD_C 30%nat [false; false] [RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (12, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880));
       (1, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^57); (35%nat, 2^48)]
      NoRegions [FA; wrap; (S + 8) / 2 ^ 3; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2480))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNX0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNX0" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** wrap & 4 <> 0, hold = total mod 2^32: INITBITS, mode := DONE, DONE's code *)
  Lemma iln_xok : Z.land wrap 4 <> 0 -> hold = tot ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_X) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4 ->. pre. unfold iln_X, idn_A.
    symexF s6a_segs ilnD_C 30%nat [true; true; false; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (12, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880));
       (1, EVar 35%nat); (20, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^32)]
      NoRegions [FA; wrap; (S + 8) / 2 ^ 3; S + 8; S + 48; tot] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2480))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNXOK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNXOK" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** hold <> total mod 2^32: frame 496 := next, strm->msg := "incorrect length check", mode := BAD, the dispatch *)
  Lemma iln_xbad : Z.land wrap 4 <> 0 -> hold <> tot ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_X) M s6a_rom)
                 (mkst R' (zw ihd_D)
                    (wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                    (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__18))
                            (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4 Hne. pre. unfold iln_X, ihd_D.
    symexF s6a_segs ilnP_C 40%nat [true; true; true; true; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (12, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880));
       (1, EVar 35%nat); (20, EVar 38%nat); (26, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^32);
       (38%nat, 2^64); (39%nat, 2^48); (40%nat, 2^64)]
      NoRegions [FA; wrap; (S + 8) / 2 ^ 3; S + 8; S + 48; tot; hold; ZP + 48; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2480))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNXBAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNXBAD" T end; fail]|].
    fr_done Hfr.
  Qed.
End X.
End FXG.
