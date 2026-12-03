(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHcrcA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the HCRC arm,           ): the machine walks of HCRC (+0x2c0c) on the set-17 dsl
   ASan image, footprint form, the twin of       's                 over        's InflA_Tab1a pattern. At the arm,
   flags' shadow byte (t4 = S + 24), then flags (lwu, kept in a2 to the header stores):
   - ihc_nofl: FHCRC (512) clear: s11 := frame 360 (&adler), to the tail +0x2cf4;
   - ihc_skip: FHCRC set, bits >= 16: s11 := frame 360, to the check +0x2ca8;
   - ihc_head: FHCRC set, bits <= 15: NEEDBITS(16)'s head +0x2c4c with a1 = a4 = s5 = next, a5 = s3 = bits;
   - ihc_dry / ihc_leave: have = 0 at the head: +0x49b0 (s5 := a4), s11 := ret (frame 296), &next_out's shadow byte
     (frame 368), inf_leave;
   - ihc_step_h / ihc_step_e: one byte (its shadow byte, the partial-granule `blt` when not 0), next++, have--,
     hold += byte << bits, bits += 8; back to the head (old bits <= 7) or on to the check (old bits >= 8).
   zlib 1.4 (mmap-port           ): the walks match the 1.4 code at f_inflate + 0x2b4c (registers as stated); the
   tail ihc_T is +0x2c34 (`ld a0,504(s1)`, after INITBITS), where the text had 1.3.1's +0x2cf4. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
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

(* the code points: the arm, NEEDBITS(16)'s head, the check, the tail, the leave path *)
Definition ihc_A : Z := (addr! (AddrA.f_inflate + 0x2b4c)).
Definition ihc_H : Z := (addr! (AddrA.f_inflate + 0x2b8c)).
Definition ihc_E : Z := (addr! (AddrA.f_inflate + 0x2be8)).
Definition ihc_T : Z := (addr! (AddrA.f_inflate + 0x2c34)).
Definition ihc_V : Z := (addr! (AddrA.f_inflate + 0x48a8)).
Definition ihcH_C : cfg := CFG [] [] [] [ihc_H] [].
Definition ihcE_C : cfg := CFG [] [] [] [ihc_E] [].
Definition ihcT_C : cfg := CFG [] [] [] [ihc_T] [].
Definition ihcV_C : cfg := CFG [] [] [] [ihc_V] [].

(** the arm's entry: flags' shadow byte (S + 24 in the state, shz0), flags (lwu), FHCRC *)
Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP fl bits : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hfl : 0 <= fl < 2 ^ 32.
  Hypothesis Hbits : 0 <= bits < 64.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C24 : cell s6a_segs M (S + 28) 4 fl.
  Hypothesis C360 : cell s6a_segs M (FA + 344) 8 (ZP + 96).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24; rewrite shadow_of_div in R24; unfold SHB in R24.

  (** FHCRC clear: to the tail *)
  Lemma ihc_nofl : Z.land fl 512 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_A) M s6a_rom) (mkst R' (zw ihc_T) M s6a_rom)
      /\ getr R' 12 = zw fl /\ getr R' 23 = zw (ZP + 96)
      /\ (forall q, reg_in q [11; 12; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros FL0. pre. unfold ihc_A, ihc_T.
    symexF s6a_segs ihcT_C 20%nat [true; false] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^32); (35%nat, 2^48)]
      NoRegions [FA; S + 28; fl; ZP + 96] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2b4c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOFL" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-NOFL" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(reflexivity)|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** FHCRC set, bits >= 16: to the check *)
  Lemma ihc_skip : Z.land fl 512 <> 0 -> 16 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_A) M s6a_rom) (mkst R' (zw ihc_E) M s6a_rom)
      /\ getr R' 12 = zw fl /\ getr R' 23 = zw (ZP + 96)
      /\ (forall q, reg_in q [11; 12; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros FL1 B16. pre. unfold ihc_A, ihc_E.
    symexF s6a_segs ihcE_C 20%nat [true; true; true] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (19, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^32); (35%nat, 2^48); (36%nat, 64)]
      NoRegions [FA; S + 28; fl; ZP + 96; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2b4c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SKIP" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(reflexivity)|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** FHCRC set, bits <= 15: to NEEDBITS(16)'s head with a1 = a4 = next, a5 = bits *)
  Lemma ihc_head : forall x, getr R 26 = zw x -> 0 <= x < 2 ^ 64 -> Z.land fl 512 <> 0 -> bits <= 15 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_A) M s6a_rom) (mkst R' (zw ihc_H) M s6a_rom)
      /\ getr R' 12 = zw fl /\ getr R' 23 = zw (ZP + 96)
      /\ getr R' 11 = zw x /\ getr R' 14 = zw x /\ getr R' 15 = zw bits
      /\ (forall q, reg_in q [11; 12; 14; 15; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros x H21 Hx FL1 B15. pre. unfold ihc_A, ihc_H.
    symexF s6a_segs ihcH_C 21%nat [true; true; false] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (19, EVar 36%nat); (26, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^32); (35%nat, 2^48); (36%nat, 16); (37%nat, 2^64)]
      NoRegions [FA; S + 28; fl; ZP + 96; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2b4c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HEAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HEAD" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(reflexivity)|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Entry.

(** have = 0 at the head: to the leave path *)
Lemma ihc_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_H) M s6a_rom) (mkst R' (zw ihc_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold ihc_H, ihc_V.
  symexF s6a_segs ihcV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x2b8c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** the leave path from +0x49b0: s5 := a4, s11 := ret (frame 296), &next_out's shadow byte (frame 368) *)
Section Leave.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP rt : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hrt : 0 <= rt < 2 ^ 64.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 rt.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Lemma ihc_leave : forall x, getr R 14 = zw x -> 0 <= x < 2 ^ 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_V) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 26 = zw x /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros x H14 Hx. unfold SHB in H25.
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24; rewrite shadow_of_div in R24; unfold SHB in R24.
    unfold ihc_V, pca_leave.
    symexF s6a_segs (CFG [] [] [] [pca_leave] []) 20%nat [true] [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^60)]
      NoRegions [FA; x; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x48a8))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Leave.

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
    split; [rg HR (19%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (15%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 7: back to the head *)
  Lemma ihc_step_h : bits <= 7 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_H) M s6a_rom) (mkst R' (zw ihc_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb7. pre. unfold ihc_H.
    pose proof (Z.pow_le_mono_r 2 bits 7 ltac:(lia) ltac:(lia)) as P7.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ihcH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2b8c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ihcH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2b8c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 8: on to the check *)
  Lemma ihc_step_e : 8 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_H) M s6a_rom) (mkst R' (zw ihc_E) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb8. pre. unfold ihc_H, ihc_E.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ihcE_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2b8c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ihcE_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2b8c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.
End FXG.
