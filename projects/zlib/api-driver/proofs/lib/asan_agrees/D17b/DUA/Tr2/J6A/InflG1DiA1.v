(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1DiA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): DICTID, part 1: the walks (                 ). The NEEDBITS(32)
   byte loop is TIME's (InflGzTmA1) at other offsets, with a6 := &strm->adler (frame 360) loaded before it.
   - idi_skip: the arm (+0xa18), bits > 31: a6 := ZP + 96 (+0xe68), on to +0xe6c;
   - idi_head: bits <= 31: a1 = a3 = next, a4 = bits, a6 := ZP + 96, to the loop's head (+0xa30);
   - idi_dry: have = 0 at the head: to OS's leave entry +0x4998 (InflGzOsA1.ios_V);
   - idi_step_h / idi_step_e: one byte, back to the head (old bits <= 23) or on to +0xe6c (old bits >= 24);
   - idi_tail: +0xe6c, state->check := ZSWAP32(hold) (frame 416), strm->adler := it (a6), hold := 0, bits := 0,
     mode := DICT (frame 488 - 19), into DICT's code (+0xef4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1.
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

Definition idi_A : Z := (addr! (AddrA.f_inflate + 0x9fc)).
Definition idi_H : Z := (addr! (AddrA.f_inflate + 0xa14)).
Definition idi_E : Z := (addr! (AddrA.f_inflate + 0xe4c)).
Definition idi_D : Z := (addr! (AddrA.f_inflate + 0xed4)).
Definition idiE_C : cfg := CFG [] [] [] [idi_E] [].
Definition idiH_C : cfg := CFG [] [] [] [idi_H] [].
Definition idiD_C : cfg := CFG [] [] [] [idi_D] [].

(** +0xa18: bits > 31, a6 := &strm->adler, on to +0xe6c *)
Lemma idi_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP bits : Z),
  getr R 19 = zw bits -> getr R 9 = zw FA -> 32 <= bits < 64 -> 0 < FA < 2 ^ 59 -> FA mod 32 = 0 ->
  0 < ZP < 2 ^ 47 -> cell s6a_segs M (FA + 344) 8 (ZP + 96) -> rng RNG FA 640 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw idi_A) M s6a_rom) (mkst R' (zw idi_E) M s6a_rom)
    /\ getr R' 16 = zw (ZP + 96) /\ (forall q, reg_in q [11; 16]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP bits H19 H9 Hb HFA HFAa HZ C360 FpF. unfold idi_A, idi_E.
  symexF s6a_segs idiE_C 11%nat [true] [RVal (EVar 34%nat)] [(19, EVar 32%nat); (9, EVar 33%nat)]
    [(32%nat, 64); (33%nat, 2^59); (34%nat, 2^48)]
    NoRegions [bits; FA; ZP + 96] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x9fc))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISK" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DISK" T end; fail]|].
  split; [rg HR (16%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** +0xa18: bits <= 31, to the loop's head with a1 = a3 = next, a4 = bits, a6 := &strm->adler *)
Lemma idi_head : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP bits x : Z),
  getr R 19 = zw bits -> getr R 26 = zw x -> getr R 9 = zw FA -> 0 <= bits <= 31 -> 0 <= x < 2 ^ 64 ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 < ZP < 2 ^ 47 -> cell s6a_segs M (FA + 344) 8 (ZP + 96) -> rng RNG FA 640 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw idi_A) M s6a_rom) (mkst R' (zw idi_H) M s6a_rom)
    /\ getr R' 11 = zw x /\ getr R' 13 = zw x /\ getr R' 14 = zw bits /\ getr R' 16 = zw (ZP + 96)
    /\ (forall q, reg_in q [11; 13; 14; 16]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP bits x H19 H21 H9 Hb Hx HFA HFAa HZ C360 FpF. unfold idi_A, idi_H.
  symexF s6a_segs idiH_C 14%nat [false] [RVal (EVar 35%nat)] [(19, EVar 32%nat); (26, EVar 33%nat); (9, EVar 34%nat)]
    [(32%nat, 32); (33%nat, 2^64); (34%nat, 2^59); (35%nat, 2^48)]
    NoRegions [bits; x; FA; ZP + 96] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x9fc))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DIHD" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIHD" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (16%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** have = 0 at the head: to the leave entry (+0x4998) *)
Lemma idi_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw ios_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold idi_H, ios_V.
  symexF s6a_segs iosV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DIDRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H13 : getr R 13 = zw x.
  Hypothesis H14 : getr R 14 = zw bits.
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
  Hypothesis AmP : LayoutA.amem_rng P L.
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
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (13%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 23: back to the head *)
  Lemma idi_step_h : bits <= 23 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw idi_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb23. pre. unfold idi_H.
    pose proof (Z.pow_le_mono_r 2 bits 23 ltac:(lia) ltac:(lia)) as P23.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs idiH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs idiH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIH1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 24: on past the loop to +0xe6c *)
  Lemma idi_step_e : 24 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw idi_E) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb24. pre. unfold idi_H, idi_E.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs idiE_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs idiE_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.

(** +0xe6c: check := ZSWAP32(hold), strm->adler := it, INITBITS, mode := DICT, into DICT's code *)
Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP hold : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H16 : getr R 16 = zw (ZP + 96).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (ZP + 96) ltac:(lia)) as R96;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    rewrite shadow_of_div in R96, R8, R32; unfold SHB in R96, R8, R32;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmF2;
    assert (D96 : 0 <= (ZP + 96) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D32 : 0 <= (S + 40) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma idi_tail :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_E) M s6a_rom)
                 (mkst R' (zw idi_D) (wbytes (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 (ZSWAP32 hold)))
                                                     (zw (ZP + 96)) (Z_to_le_bytes 8 (ZSWAP32 hold)))
                                             (zw (S + 8)) (Z_to_le_bytes 4 16190)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    pre. unfold idi_E, idi_D.
    symexF s6a_segs idiD_C 40%nat [true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (16, EVar 35%nat); (20, EVar 33%nat);
       (30, EAdd (EVar 36%nat) (ELit 2147450880)); (1, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^48)]
      NoRegions [FA; hold; S + 40; ZP + 96; (S + 8) / 2 ^ 3; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xe4c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DITL" G end.
    rewrite (InflArmLib6b.zswap_exec hold) in Hms.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DITL" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Tail.
End FXG.
