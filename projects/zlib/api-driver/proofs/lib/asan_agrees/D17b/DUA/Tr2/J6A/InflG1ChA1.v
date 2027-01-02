(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1ChA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): CHECK, part 1: the head and the NEEDBITS(32) loop's walks
   (                ). CHECK reads wrap with `lw` (frame 400 = S + 16, s5 := its shadow address, which s5 keeps to
   +0x23c0), and its loop takes next from frame 496 (a1 = a4 = next, a5 = bits, a2 = the old bits, a7 = next + 1):
   - ick_nw: wrap = 0: s5 := frame 496, mode := LENGTH (frame 488 - 2), into LENGTH's code (+0x2478);
   - ick_skip: bits > 31: a7 := frame 496, on to +0x1df0;
   - ick_head: bits <= 31: to the loop's head (+0xb98);
   - ick_dry: have = 0 at the head: +0x49b0 (LENGTH's), s5 := a4, s11 := ret, to inf_leave;
   - ick_step_h / ick_step_e: one byte, back to the head or on to +0x1df0.
   zlib 1.4 (pc-inflate           ; listing mmap-port/t1/mg-asan14-inflate.dis, offsets from f_inflate        ):
   CHECK +0xb44 reads wrap through frame 384 (S + 16) and keeps its shadow address in s7; next stays in s10 (no
   frame 496 load anywhere on these walks), so the section takes R 26 = nx in place of 1.3.1's frame 496 cell:
   - ick_nw: wrap = 0: mode := LENGTH (frame 472 - 2, through t5 / ra), on into LENGTH's code at +0x23d0 (ick_L, the
     same point as InflG1LnA1.iln_A, defined here so this text does not import LnA1); s10 kept;
   - ick_skip: bits > 31 (`bltu`): straight on to +0x13b0 (ick_X), s10 kept;
   - ick_head: bits <= 31: a1 = a4 = s10, a5 = bits, the head +0xb7c;
   - ick_dry: as 1.3.1 (s10 := a4, s7 := ret, to inf_leave's RESTORE +0x4b5c);
   - ick_step_h / ick_step_e: as 1.3.1 but next + 1 goes to s10 (1.3.1: a7); on to +0x13b0. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1.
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

Definition ick_A : Z := (addr! (AddrA.f_inflate + 0xb44)).
Definition ick_H : Z := (addr! (AddrA.f_inflate + 0xb7c)).
Definition ick_X : Z := (addr! (AddrA.f_inflate + 0x13b0)).
(* LENGTH's code after CHECK's mode store (zlib 1.4); InflG1LnA1.iln_A is the same address *)
Definition ick_L : Z := (addr! (AddrA.f_inflate + 0x23d0)).
Definition ickL_C : cfg := CFG [] [] [] [ick_L] [].
Definition ickX_C : cfg := CFG [] [] [] [ick_X] [].
Definition ickH_C : cfg := CFG [] [] [] [ick_H] [].
Definition ickV_C : cfg := CFG [] [] [] [pca_leave] [].

Section Head.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S wrap nx bits : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis C16 : cell s6a_segs M (S + 16) 4 wrap.
  (* zlib 1.4: next in s10 (1.3.1: the frame 496 cell) *)
  Hypothesis H26 : getr R 26 = zw nx.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    rewrite shadow_of_div in R8, R16; unfold SHB in R8, R16;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D16 : 0 <= (S + 16) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  (** wrap = 0: mode := LENGTH, LENGTH's code (zlib 1.4: s10 = next kept, s7 := wrap's shadow address) *)
  Lemma ick_nw : wrap = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_A) M s6a_rom)
                 (mkst R' (zw ick_L) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16207)) s6a_rom)
      /\ getr R' 26 = zw nx
      /\ (forall q, reg_in q [11; 13; 23]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros ->. pre. unfold ick_A, ick_L.
    symexF s6a_segs ickL_C 30%nat [true; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (1, EVar 35%nat);
       (26, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^63)]
      NoRegions [FA; S + 16; (S + 8) / 2 ^ 3; S + 8; nx] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xb44))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKNW" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKNW" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, bits > 31: on to +0x13b0 (zlib 1.4: s10 = next kept, s7 := wrap's shadow address) *)
  Lemma ick_skip : wrap <> 0 -> 32 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_A) M s6a_rom) (mkst R' (zw ick_X) M s6a_rom)
      /\ getr R' 13 = zw wrap /\ getr R' 26 = zw nx /\ getr R' 23 = zw ((S + 16) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 13; 23]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 B32. pre. unfold ick_A, ick_X.
    symexF s6a_segs ickX_C 30%nat [true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (19, EVar 38%nat); (26, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (36%nat, 2^63); (37%nat, 8); (38%nat, 64)]
      NoRegions [FA; S + 16; 0; 0; nx; wrap; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xb44))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKSK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKSK" T end; fail]|].
    split; [rg HR (13%bv : reg) ltac:(first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                                             | match goal with |- ?G => idtac "G13" G end; fail])|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (23%bv : reg) ltac:(first [reflexivity | (f_equal; lia)
                                             | match goal with |- ?G => idtac "G23" G end; fail])|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, bits <= 31: to the loop's head, a1 = a4 = next (s10), a5 = bits *)
  Lemma ick_head : wrap <> 0 -> bits <= 31 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_A) M s6a_rom) (mkst R' (zw ick_H) M s6a_rom)
      /\ getr R' 13 = zw wrap /\ getr R' 23 = zw ((S + 16) / 2 ^ 3 + 2147450880)
      /\ getr R' 11 = zw nx /\ getr R' 14 = zw nx /\ getr R' 15 = zw bits
      /\ (forall q, reg_in q [11; 13; 14; 15; 23]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 B31. pre. unfold ick_A, ick_H.
    symexF s6a_segs ickH_C 30%nat [true; true; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (19, EVar 38%nat); (26, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (36%nat, 2^63); (37%nat, 8); (38%nat, 32)]
      NoRegions [FA; S + 16; 0; 0; nx; wrap; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xb44))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKHD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKHD" T end; fail]|].
    split; [rg HR (13%bv : reg) ltac:(first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                                             | match goal with |- ?G => idtac "G13" G end; fail])|].
    split; [rg HR (23%bv : reg) ltac:(first [reflexivity | (f_equal; lia)
                                             | match goal with |- ?G => idtac "G23" G end; fail])|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Head.

(** have = 0 at the head: +0x49b0, s5 := a4, s11 := ret, next_out's shadow, inf_leave *)
Lemma ick_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP x ret : Z),
  getr R 27 = zw 0 -> getr R 14 = zw x -> getr R 9 = zw FA -> getr R 21 = zw SHB -> 0 <= x < 2 ^ 64 ->
  0 < FA < 2 ^ 59 -> 0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= ret < 2 ^ 64 -> LayoutA.amem_rng ZP 112 ->
  shz0 s6a_segs M ZP 112 -> cell s6a_segs M (FA + 288) 8 ret ->
  cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) -> rng RNG FA 640 ->
  rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
    /\ getr R' 26 = zw x /\ getr R' 23 = zw ret
    /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP x ret H24 H14 H9 H25 Hx HFA HZ HZa Hret AmZ Zz C296 C368 FpF FpZs.
  unfold SHB in H25. pose proof AmZ as AmZ'.
  pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24. rewrite shadow_of_div in R24. unfold SHB in R24.
  pose proof AmZ as AmZ2. unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2.
  assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold ick_H, pca_leave.
  symexF s6a_segs ickV_C 20%nat [false; true] [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
    [(27, ELit 0); (14, EVar 33%nat); (9, EVar 32%nat); (21, ELit 2147450880)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^48)]
    NoRegions [FA; x; ret; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xb7c))) M s6a_rom) R' HR Hfr Hms.
  all: fin.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKDRY" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKDRY" T end; fail]|].
  split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** a trip from the head (have <> 0): a1 = a4 = x, a5 = bits; s10 := x + 1, a4 := s10 (zlib 1.4; 1.3.1: a7) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H14 : getr R 14 = zw x.
  Hypothesis H15 : getr R 15 = zw bits.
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
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 23: back to the head *)
  Lemma ick_step_h : bits <= 23 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw ick_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1) /\ getr R' 26 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 14; 15; 16; 19; 20; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hb23. pre. unfold ick_H.
    pose proof (Z.pow_le_mono_r 2 bits 23 ltac:(lia) ltac:(lia)) as P23.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ickH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xb7c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ickH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xb7c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKH1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 24: on past the loop to +0x13b0 (zlib 1.4; 1.3.1: +0x1df0) *)
  Lemma ick_step_e : 24 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw ick_X) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1) /\ getr R' 26 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 14; 15; 16; 19; 20; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hb24. pre. unfold ick_H, ick_X.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ickX_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xb7c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ickX_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xb7c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.
End FXG.
