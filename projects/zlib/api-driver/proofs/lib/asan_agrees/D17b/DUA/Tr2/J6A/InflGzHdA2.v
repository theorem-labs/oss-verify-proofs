(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD's machine walks, part 2: the tail after NEEDBITS(16) (+0x12e0):
   next to frame 496, then the gzip test (wrap & 2 and hold = 0x8b1f) to the gzip path (+0x12f8) or the zlib path
   (+0x1ea8); the zlib path's header record cell (head at S + 48, its shadow byte through ra) and, with a record, the
   store head->done := -1 (+0x1ec0 .. +0x1edc, the shadow byte of head + 72 checked); then the zlib check's first
   test, wrap & 1 (+0x1ee0). Offsets from AddrA.f_inflate (g-residue's infl-A.off). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1.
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

(* the code points: the gzip path, the zlib path, its check *)
Definition ihd_G : Z := (addr! (AddrA.f_inflate + 0x12e0)).
Definition ihd_Z : Z := (addr! (AddrA.f_inflate + 0x1e30)).   (* 1.4: the record check's reload of frame 504 *)
Definition ihd_Z1 : Z := (addr! (AddrA.f_inflate + 0x1e6c)).
Definition ihdG_C : cfg := CFG [] [] [] [ihd_G] [].
Definition ihdZ_C : cfg := CFG [] [] [] [ihd_Z] [].
Definition ihdZ1_C : cfg := CFG [] [] [] [ihd_Z1] [].

(** the tail's first block: frame 496 := next, then the gzip test *)
Section T0.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA wrap x hold : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H12 : getr R 12 = zw wrap.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis Hw : 0 < wrap < 8.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.

  (** wrap & 2 = 0: to the zlib path *)
  Lemma ihd_t0_z2 : Z.land wrap 2 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_T) M s6a_rom)
                 (mkst R' (zw ihd_Z) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x)) s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H2. unfold ihd_T, ihd_Z.
    symexF s6a_segs ihdZ_C 20%nat [true] (@nil (option expr))
      [(9, EVar 32%nat); (12, EVar 33%nat); (26, EVar 34%nat); (20, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^64); (35%nat, 2^64)]
      NoRegions [FA; wrap; x; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x12c8))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0Z2" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-T0Z2" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** wrap & 2 <> 0 and hold <> 0x8b1f: to the zlib path *)
  Lemma ihd_t0_zm : Z.land wrap 2 <> 0 -> hold <> 35615 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_T) M s6a_rom)
                 (mkst R' (zw ihd_Z) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x)) s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H2 Hm. unfold ihd_T, ihd_Z.
    symexF s6a_segs ihdZ_C 20%nat [false; true] (@nil (option expr))
      [(9, EVar 32%nat); (12, EVar 33%nat); (26, EVar 34%nat); (20, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^64); (35%nat, 2^64)]
      NoRegions [FA; wrap; x; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x12c8))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0ZM" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-T0ZM" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** wrap & 2 <> 0 and hold = 0x8b1f: to the gzip path *)
  Lemma ihd_t0_gz : Z.land wrap 2 <> 0 -> hold = 35615 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_T) M s6a_rom)
                 (mkst R' (zw ihd_G) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x)) s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H2 Hm. unfold ihd_T, ihd_G.
    symexF s6a_segs ihdG_C 20%nat [false; false] (@nil (option expr))
      [(9, EVar 32%nat); (12, EVar 33%nat); (26, EVar 34%nat); (20, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^64); (35%nat, 2^64)]
      NoRegions [FA; wrap; x; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x12c8))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0GZ" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-T0GZ" T end; fail]|].
    fr_done Hfr.
  Qed.
End T0.

(** the zlib path's record cell: head (at S + 48, its shadow byte through ra = (S + 48) >> 3) *)
(* zlib 1.4 (                 ): the record check starts one instruction earlier, at the reload `ld a1,504(s1)`
   (+0x1e30), since no 1.4 register holds (S + 56) >> 3. So the section takes FA, s1 = FA, and frame 504's cell
   (ENTRYA's 5th conjunct, carried past the frame-496 store) where 1.3.1 had ra. *)
Section ZH.
  Variables (M : word -> option byte) (R : bvmap 5 word) (S FA : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    rewrite shadow_of_div in R48; unfold SHB in R48;
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45)
      by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).

  (** no record (head = 0): on to the check *)
  Lemma ihd_zh0 : cell s6a_segs M (S + 56) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z) M s6a_rom) (mkst R' (zw ihd_Z1) M s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof.
    intros C48. pre. unfold ihd_Z, ihd_Z1.
    symexF s6a_segs ihdZ1_C 20%nat [true; true] [RVal (EVar 32%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 34%nat); (21, ELit 2147450880); (7, EVar 33%nat)]
      [(32%nat, 2^45); (33%nat, 2^48); (34%nat, 2^59)]
      NoRegions [(S + 56) / 2 ^ 3; S + 56; FA] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1e30))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZH0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZH0" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** a record at H: head->done := -1 (its shadow byte checked), then on to the check *)
  Lemma ihd_zh1 : forall hd, cell s6a_segs M (S + 56) 8 hd -> 0 < hd < 2 ^ 47 -> hd mod 8 = 0 ->
    LayoutA.amem_rng hd 80 -> shz0 s6a_segs M hd 80 ->
    (forall y : word, hd + 72 <= bv_unsigned y < hd + 76 -> M y <> None) ->
    rng RNG hd 80 -> rng RNG (hd / 2 ^ 3 + 2147450880) 10 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z) M s6a_rom)
                 (mkst R' (zw ihd_Z1) (wbytes M (zw (hd + 72)) (Z_to_le_bytes 4 (-1))) s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros hd C48 Hhd Hhda AmH ZH WH FpH FpHs. pre. pose proof AmH as AmH'.
    pose proof (ia_shadow_of_range (hd + 72) ltac:(lia)) as R72. rewrite shadow_of_div in R72. unfold SHB in R72.
    unfold ihd_Z, ihd_Z1.
    symexF s6a_segs ihdZ1_C 20%nat [true; false; true]
      [RVal (EVar 32%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0)]
      [(9, EVar 35%nat); (21, ELit 2147450880); (7, EVar 33%nat)]
      [(32%nat, 2^45); (33%nat, 2^48); (34%nat, 2^47); (35%nat, 2^59)]
      NoRegions [(S + 56) / 2 ^ 3; S + 56; hd; FA] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1e30))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZH1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZH1" T end; fail]|].
    fr_done Hfr.
  Qed.
End ZH.
End FXG.
