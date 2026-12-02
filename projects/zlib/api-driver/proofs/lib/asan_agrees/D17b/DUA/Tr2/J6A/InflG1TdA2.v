(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1TdA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): TYPE and TYPEDO, part 2: the walks from +0x1044 (bits >= 3;
                    ): last := hold & 1, frame 496 := next, then by (hold >> 1) & 3, each to the dispatch:
   - itd_st: 0, mode := STORED;
   - itd_tb: 2, mode := TABLE;
   - itd_bd: 3, strm->msg := "invalid block type", mode := BAD.
   The fixed tables (1) are InflG1TdA3 / A4. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*            11-15 AddrAStr not ported (                 ): its d_inflate__str_6 = AddrA.d_inflate____str__6, "invalid block type" by content *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA1.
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

Section W.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP x hold bits have ret fl last : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hret : 0 <= ret < 2 ^ 64.
  Hypothesis Hfl : 0 <= fl <= 6.
  Hypothesis Hlast : 0 <= last < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C344 : cell s6a_segs M (FA + 352) 8 (S + 12).
  Hypothesis C184 : cell s6a_segs M (FA + 120) 8 (S + 140).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 ret.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C192 : cell s6a_segs M (FA + 184) 8 (S + 120).
  Hypothesis C176 : cell s6a_segs M (FA + 176) 8 (S + 136).
  Hypothesis C160 : cell s6a_segs M (FA + 192) 8 (S + 128).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 fl.
  Hypothesis C12 : cell s6a_segs M (S + 12) 4 last.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 12) ltac:(lia)) as R12;
    pose proof (ia_shadow_of_range (S + 120) ltac:(lia)) as R104;
    pose proof (ia_shadow_of_range (S + 128) ltac:(lia)) as R112;
    pose proof (ia_shadow_of_range (S + 136) ltac:(lia)) as R120;
    pose proof (ia_shadow_of_range (S + 140) ltac:(lia)) as R124;
    rewrite shadow_of_div in R24, R48, R8, R12, R104, R112, R120, R124;
    unfold SHB in R24, R48, R8, R12, R104, R112, R120, R124;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmF2;
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (DZ48 : 0 <= (ZP + 48) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Local Ltac g19 := first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                          | match goal with |- ?G => idtac "G19" G end; fail].
  Local Ltac g26 := first [reflexivity | (rewrite zalu_srl_small by lia; reflexivity)
                          | match goal with |- ?G => idtac "G26" G end; fail].

  (** +0x1044, (hold >> 1) & 3 = 0: last := hold & 1, frame 496 := next, mode := STORED, DROPBITS(3), the dispatch *)
  Lemma itd_st : getr R 11 = zw ((S + 12) / 2 ^ 3 + 2147450880) -> getr R 14 = zw (S + 12) -> 3 <= bits ->
    hold mod 2 ^ 3 / 2 ^ 1 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_J) M s6a_rom)
                 (mkst R' (zw ihd_D) (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                                                     (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                             (zw (S + 8)) (Z_to_le_bytes 4 16193)) s6a_rom)
      /\ getr R' 19 = zw (bits - 3) /\ getr R' 20 = zw (hold / 2 ^ 3)
      /\ (forall q, reg_in q [11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H11 H14 B3 Ht. pre. unfold itd_J, ihd_D.
    symexF s6a_segs itdP_C 30%nat [true; false; false; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 35%nat); (19, EVar 36%nat); (20, EVar 37%nat);
       (30, EVar 38%nat); (1, EVar 39%nat); (11, EVar 40%nat); (14, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48); (40%nat, 2^60)]
      NoRegions [FA; S + 12; 0; x; bits; hold; (S + 8) / 2 ^ 3 + 2147450880; S + 8; (S + 12) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1020))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDST" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDST" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(g19)|].
    split; [rg HR (20%bv : reg) ltac:(g26)|].
    fr_done Hfr.
  Qed.

  (** (hold >> 1) & 3 = 2: mode := TABLE *)
  Lemma itd_tb : getr R 11 = zw ((S + 12) / 2 ^ 3 + 2147450880) -> getr R 14 = zw (S + 12) -> 3 <= bits ->
    hold mod 2 ^ 3 / 2 ^ 1 = 2 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_J) M s6a_rom)
                 (mkst R' (zw ihd_D) (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                                                     (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                             (zw (S + 8)) (Z_to_le_bytes 4 16196)) s6a_rom)
      /\ getr R' 19 = zw (bits - 3) /\ getr R' 20 = zw (hold / 2 ^ 3)
      /\ (forall q, reg_in q [11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H11 H14 B3 Ht. pre. unfold itd_J, ihd_D.
    symexF s6a_segs itdP_C 30%nat [true; true; false; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 35%nat); (19, EVar 36%nat); (20, EVar 37%nat);
       (30, EVar 38%nat); (1, EVar 39%nat); (11, EVar 40%nat); (14, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48); (40%nat, 2^60)]
      NoRegions [FA; S + 12; 0; x; bits; hold; (S + 8) / 2 ^ 3 + 2147450880; S + 8; (S + 12) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1020))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDTB" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDTB" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(g19)|].
    split; [rg HR (20%bv : reg) ltac:(g26)|].
    fr_done Hfr.
  Qed.

  (** (hold >> 1) & 3 = 3: strm->msg := "invalid block type", mode := BAD *)
  Lemma itd_bd : getr R 11 = zw ((S + 12) / 2 ^ 3 + 2147450880) -> getr R 14 = zw (S + 12) -> 3 <= bits ->
    hold mod 2 ^ 3 / 2 ^ 1 = 3 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_J) M s6a_rom)
                 (mkst R' (zw ihd_D)
                    (wbytes (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                                            (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                    (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__6))
                            (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ getr R' 19 = zw (bits - 3) /\ getr R' 20 = zw (hold / 2 ^ 3)
      /\ (forall q, reg_in q [11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H11 H14 B3 Ht. pre. unfold itd_J, ihd_D.
    symexF s6a_segs itdP_C 30%nat [true; true; true; true; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 35%nat); (19, EVar 36%nat); (20, EVar 37%nat);
       (30, EVar 38%nat); (1, EVar 39%nat); (11, EVar 40%nat); (14, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48); (40%nat, 2^60); (41%nat, 2^48)]
      NoRegions [FA; S + 12; 0; x; bits; hold; (S + 8) / 2 ^ 3 + 2147450880; S + 8; (S + 12) / 2 ^ 3 + 2147450880;
                 ZP + 48]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1020))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDBD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDBD" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(g19)|].
    split; [rg HR (20%bv : reg) ltac:(g26)|].
    fr_done Hfr.
  Qed.

End W.
End FXG.
