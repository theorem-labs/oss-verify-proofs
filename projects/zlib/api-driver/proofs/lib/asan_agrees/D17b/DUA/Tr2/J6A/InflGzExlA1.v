(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExlA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): EXLEN's machine walks, part 1, on the dsl ASan image, footprint form,
   offsets from AddrA.f_inflate (my S17 listing h2/infl-A17.off). At the arm (+0xa88) the flags cell (t4 = S + 24) has
   its shadow checked and a2 := flags (lwu); FEXTRA clear goes to +0xaa8, set to +0x1090: bits > 15 to +0x10fc, else
   NEEDBITS(16)'s loop (+0x1098: a1 = a4 = next, a5 = bits; head +0x10a4; the leave +0x49b0, HEAD's). OS's tail enters
   at +0xaa8 or +0x1098 (bits = 0) with a2 = flags. The trips are HEAD's (InflGzHdA1) at EXLEN's offsets.
   zlib 1.4 (mmap-port           , against t1/mg-asan14-inflate.dis): FEXTRA clear stops at +0xa8c (iex_N), the
   `ld a1, 504(s1)` that starts the head->extra test (1.4 reads frame 504 = (S + 56) >> 3 where the 1.3.1 text had
   x22; that read is now InflGzExlA2.iex_noext0 / 1's); the text had +0xa90, one instruction into it. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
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

(* the code points: the arm, FEXTRA clear, OS's entry to the loop, the loop head, after the loop, the leave *)
Definition iex_A : Z := (addr! (AddrA.f_inflate + 0xa6c)).
Definition iex_N : Z := (addr! (AddrA.f_inflate + 0xa8c)).
Definition iex_P : Z := (addr! (AddrA.f_inflate + 0x1078)).
Definition iex_H : Z := (addr! (AddrA.f_inflate + 0x1084)).
Definition iex_L : Z := (addr! (AddrA.f_inflate + 0x10dc)).
Definition iex_V : Z := (addr! (AddrA.f_inflate + 0x48a8)).
Definition iexN_C : cfg := CFG [] [] [] [iex_N] [].
Definition iexH_C : cfg := CFG [] [] [] [iex_H] [].
Definition iexL_C : cfg := CFG [] [] [] [iex_L] [].
Definition iexV_C : cfg := CFG [] [] [] [iex_V] [].

(** the flags bits inflate tests read the same in the low 32 bits *)
Lemma land_mod32 : forall x k, 0 <= k < 2 ^ 32 -> Z.land k (Z.ones 32) = k -> Z.land (x mod 2 ^ 32) k = Z.land x k.
Proof.
  intros x k Hk Hm. rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc.
  rewrite (Z.land_comm (Z.ones 32) k), Hm. reflexivity.
Qed.

Section Ent.
  Variables (M : word -> option byte) (R : bvmap 5 word) (S fl bits x : Z).
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Cf : cell s6a_segs M (S + 28) 4 fl.
  Hypothesis Hf : 0 <= fl < 2 ^ 32.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Variable RNG : footprint.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    rewrite shadow_of_div in R24; unfold SHB in R24.

  (** FEXTRA clear: to +0xa8c, a2 = flags *)
  Lemma iex_noext : Z.land fl 1024 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw iex_N) M s6a_rom)
      /\ getr R' 12 = zw fl /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hx0. pre. unfold iex_A, iex_N.
    symexF s6a_segs iexN_C 20%nat [true; false] [RVal (ELit 0); RVal (EVar 33%nat)]
      [(28, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 2^32)]
      NoRegions [S + 28; fl] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xa6c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try exact Hx0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOEXT" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-NOEXT" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    fr_done Hfr.
  Qed.

  (** FEXTRA set, bits > 15: to +0x10fc, a2 = flags *)
  Lemma iex_ext_skip : Z.land fl 1024 <> 0 -> 16 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw iex_L) M s6a_rom)
      /\ getr R' 12 = zw fl /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hx1 Hb. pre. unfold iex_A, iex_L.
    symexF s6a_segs iexL_C 20%nat [true; true; true] [RVal (ELit 0); RVal (EVar 33%nat)]
      [(28, EVar 32%nat); (21, ELit 2147450880); (19, EVar 34%nat)]
      [(32%nat, 2^48); (33%nat, 2^32); (34%nat, 64)]
      NoRegions [S + 28; fl; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xa6c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try exact Hx1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EXTSK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-EXTSK" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    fr_done Hfr.
  Qed.

  (** FEXTRA set, bits <= 15: to the loop head with a1 = a4 = next, a5 = bits, a2 = flags *)
  Lemma iex_ext_head : Z.land fl 1024 <> 0 -> 0 <= bits <= 15 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw iex_H) M s6a_rom)
      /\ getr R' 11 = zw x /\ getr R' 14 = zw x /\ getr R' 15 = zw bits /\ getr R' 12 = zw fl
      /\ (forall q, reg_in q [11; 12; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hx1 Hb. pre. unfold iex_A, iex_H.
    symexF s6a_segs iexH_C 20%nat [true; true; false] [RVal (ELit 0); RVal (EVar 33%nat)]
      [(28, EVar 32%nat); (21, ELit 2147450880); (19, EVar 34%nat); (26, EVar 35%nat)]
      [(32%nat, 2^48); (33%nat, 2^32); (34%nat, 16); (35%nat, 2^64)]
      NoRegions [S + 28; fl; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xa6c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try exact Hx1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EXTHD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-EXTHD" T end; fail]|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    fr_done Hfr.
  Qed.
End Ent.

(** OS's entry (+0x1098): to the loop head with a1 = a4 = next, a5 = bits *)
Lemma iex_pre : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (x bits : Z),
  getr R 26 = zw x -> getr R 19 = zw bits -> 0 <= x < 2 ^ 64 -> 0 <= bits < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw iex_P) M s6a_rom) (mkst R' (zw iex_H) M s6a_rom)
    /\ getr R' 11 = zw x /\ getr R' 14 = zw x /\ getr R' 15 = zw bits
    /\ (forall q, reg_in q [11; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R x bits H21 H19 Hx Hb. unfold iex_P, iex_H.
  symexF s6a_segs iexH_C 10%nat (@nil bool) (@nil (option expr)) [(26, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^64); (33%nat, 2^64)]
    NoRegions [x; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x1078))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRE" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-PRE" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** have = 0 at the head: to the leave path's entry (+0x49b0) *)
Lemma iex_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw iex_H) M s6a_rom) (mkst R' (zw iex_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold iex_H, iex_V.
  symexF s6a_segs iexV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x1084))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0) *)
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
  Hypothesis Hb : 0 <= bits <= 15.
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
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as P15.

  Local Ltac post HR Hfr :=
    split; [rg HR (20%bv : reg) ltac:(first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G26" G end; fail])|];
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (15%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 7: back to the head *)
  Lemma iex_step_h : bits <= 7 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_H) M s6a_rom) (mkst R' (zw iex_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb7. pre. unfold iex_H.
    pose proof (Z.pow_le_mono_r 2 bits 7 ltac:(lia) ltac:(lia)) as P7.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs iexH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1084))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs iexH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1084))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 8: on past the loop *)
  Lemma iex_step_e : 8 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_H) M s6a_rom) (mkst R' (zw iex_L) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb8. pre. unfold iex_H, iex_L.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs iexL_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1084))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs iexL_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1084))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.
End FXG.
