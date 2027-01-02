(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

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

 
Definition ihc_E2 : Z := (addr! (AddrAS.f_inflate + 0x2be8)).
Definition ihc_T2 : Z := (addr! (AddrAS.f_inflate + 0x2c34)).
Definition ihc_RC : Z := (addr! (AddrAS.f_inflate + 0x2ca8)).

Section Check.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold wb : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hwb : 0 <= wb < 256.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis CW : cell s6a_segs M (S + 16) 1 wb.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16; rewrite shadow_of_div in R16; unfold SHB in R16;
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32; rewrite shadow_of_div in R32; unfold SHB in R32.

   
  Lemma ihc_chk_off : Z.land wb 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_E2) M s6a_rom) (mkst R' (zw ihc_T2) M s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 14; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros W0. pre. unfold ihc_E2, ihc_T2.
    symexF s6a_segs (CFG [] [] [] [ihc_T2] []) 20%nat [true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 256)]
      NoRegions [FA; hold; S + 16; wb] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x2be8))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OFF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OFF" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  Variable c16 : Z.
  Hypothesis Hc16 : 0 <= c16 < 2 ^ 16.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis CK : cell s6a_segs M (S + 40) 2 c16.

   
  Lemma ihc_chk_eq : Z.land wb 4 <> 0 -> hold = c16 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_E2) M s6a_rom) (mkst R' (zw ihc_T2) M s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 13; 14; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros W1 HE. subst hold. pre. unfold ihc_E2, ihc_T2.
    symexF s6a_segs (CFG [] [] [] [ihc_T2] []) 30%nat [true; false; true; false]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 33%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^16); (34%nat, 2^48); (35%nat, 256); (36%nat, 2^48)]
      NoRegions [FA; c16; S + 16; wb; S + 40] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x2be8))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EQ" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-EQ" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Check.

 
Section Stores.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as RZ48;
    pose proof (ia_shadow_of_range (ZP + 96) ltac:(lia)) as RZ96;
    rewrite shadow_of_div in R8, R16, R32, R48, RZ48, RZ96; unfold SHB in R8, R16, R32, R48, RZ48, RZ96.

   
  Lemma ihc_chk_bad : forall x hold wb c16, getr R 26 = zw x -> getr R 20 = zw hold ->
    getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) -> getr R 1 = zw (S + 8) ->
    0 <= x < 2 ^ 64 -> 0 <= hold < 2 ^ 64 -> 0 <= wb < 256 -> 0 <= c16 < 2 ^ 16 ->
    cell s6a_segs M (FA + 384) 8 (S + 16) -> cell s6a_segs M (S + 16) 1 wb ->
    cell s6a_segs M (FA + 392) 8 (S + 40) -> cell s6a_segs M (S + 40) 2 c16 ->
    cell s6a_segs M (FA + 224) 8 (ZP + 48) ->
    (forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None) ->
    Z.land wb 4 <> 0 -> hold <> c16 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_E2) M s6a_rom)
                 (mkst R' (zw itab_D)
                       (wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                       (zw (ZP + 48)) (Z_to_le_bytes 8 AddrAS.d_inflate____str__5))
                               (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof.
    intros x hold wb c16 H21 H26 H22 H7 Hx Hh Hwb Hc16 C400 CW C416 CK C224 WZ W1 HNE. pre. unfold ihc_E2, itab_D.
    symexF s6a_segs (CFG [] [] [] [itab_D] []) 40%nat [true; false; true; true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat); (26, EVar 39%nat);
       (30, EAdd (EVar 40%nat) (ELit 2147450880)); (1, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 256); (36%nat, 2^48); (37%nat, 2^16); (38%nat, 2^48);
       (39%nat, 2^64); (40%nat, 2^57); (41%nat, 2^48)]
      NoRegions [FA; hold; S + 16; wb; S + 40; c16; ZP + 48; x; (S + 8) / 2 ^ 3; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x2be8))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BAD" T end; fail]|].
    fr_done Hfr.
  Qed.

  

  Lemma ihc_tail0 : forall left, getr R 29 = zw left -> getr R 7 = zw (S + 56) -> 0 <= left < 2 ^ 64 ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> cell s6a_segs M (S + 56) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_T2) M s6a_rom) (mkst R' (zw AddrAS.f_crc32) M s6a_rom)
      /\ getr R' 1 = zw ihc_RC /\ getr R' 10 = zw 0 /\ getr R' 11 = zw 0 /\ getr R' 12 = zw 0 /\ getr R' 22 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros left H30 H31 Hl C504 C48. pre. unfold ihc_T2, ihc_RC.
    symexF s6a_segs (CFG [] [] [] [AddrAS.f_crc32] []) 30%nat [true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat); (7, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^48)]
      NoRegions [FA; left; (S + 56) / 2 ^ 3; S + 56] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x2c34))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption.
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-T0" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  

  Lemma ihc_tailh : forall left fl H, getr R 29 = zw left -> getr R 7 = zw (S + 56) -> getr R 12 = zw fl ->
    0 <= left < 2 ^ 64 -> 0 <= fl < 2 ^ 32 ->
    0 < H -> H mod 8 = 0 -> LayoutA.amem_rng H 80 -> shz0 s6a_segs M H 80 ->
    H + 80 <= FA \/ FA + 640 <= H -> H + 80 <= S \/ S + 7176 <= H ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> cell s6a_segs M (S + 56) 8 H ->
    (forall y : word, H + 68 <= bv_unsigned y < H + 76 -> M y <> None) ->
    rng RNG H 80 -> rng RNG (H / 2 ^ 3 + 2147450880) 10 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_T2) M s6a_rom)
                 (mkst R' (zw AddrAS.f_crc32)
                       (wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 (fl mod 2 ^ 10 / 2 ^ 9)))
                               (zw (H + 72)) (Z_to_le_bytes 4 1)) s6a_rom)
      /\ getr R' 1 = zw ihc_RC /\ getr R' 10 = zw 0 /\ getr R' 11 = zw 0 /\ getr R' 12 = zw 0 /\ getr R' 22 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros left fl H H30 H31 H12 Hl Hfl HH0 HHa AmH ZH DHF DHS C504 C48 WH RH RHs. pre. unfold ihc_T2, ihc_RC.
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - AmH; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmH; lia).
    pose proof (ia_shadow_of_range (H + 68) ltac:(lia)) as RH68.
    pose proof (ia_shadow_of_range (H + 72) ltac:(lia)) as RH72.
    rewrite shadow_of_div in RH68, RH72; unfold SHB in RH68, RH72.
    symexF s6a_segs (CFG [] [] [] [AddrAS.f_crc32] []) 40%nat [true; false; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat); (7, EVar 35%nat); (12, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 2^32); (37%nat, 2^48)]
      NoRegions [FA; left; (S + 56) / 2 ^ 3; S + 56; fl; H] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x2c34))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption.
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TH" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TH" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  

  Lemma ihc_after : forall ck x left f432, getr R 10 = zw ck -> getr R 23 = zw (ZP + 96) -> getr R 22 = zw left ->
    getr R 26 = zw x -> 0 <= ck < 2 ^ 64 -> 0 <= x < 2 ^ 64 -> 0 <= left < 2 ^ 64 -> 0 <= f432 < 2 ^ 64 ->
    cell s6a_segs M (FA + 392) 8 (S + 40) -> cell s6a_segs M (FA + 416) 8 f432 -> cell s6a_segs M (FA + 408) 8 (S + 8) ->
    cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 456) 8 (S + 28) -> cell s6a_segs M (FA + 464) 8 (S + 108) ->
    cell s6a_segs M (FA + 480) 8 (S + 56) ->
    (forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M y <> None) ->
    (forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_RC) M s6a_rom)
                 (mkst R' (zw itab_D)
                       (wbytes (wbytes (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 ck))
                                               (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                       (zw (ZP + 96)) (Z_to_le_bytes 8 ck))
                               (zw (S + 8)) (Z_to_le_bytes 4 16191)) s6a_rom)
      /\ getr R' 1 = zw (S + 8) /\ getr R' 10 = zw f432 /\ getr R' 31 = zw (S + 108) /\ getr R' 28 = zw (S + 28)
      /\ getr R' 29 = zw left /\ getr R' 7 = zw (S + 56) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 31; 28; 29; 7; 30]%bv = false -> getr R' q = getr R q).
  Proof.
    intros ck x left f432 H10 H27 H22 H21 Hck Hx Hl Hf C416 C432 C424 C448 C440 C472 C480 WS32 WZ96. pre.
    unfold ihc_RC, itab_D.
    symexF s6a_segs (CFG [] [] [] [itab_D] []) 40%nat [true; true; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 42%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat); (23, EVar 34%nat); (22, EVar 35%nat);
       (26, EVar 43%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^64);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^60); (43%nat, 2^64)]
      NoRegions [FA; ck; ZP + 96; left; S + 40; f432; S + 8; S + 28; S + 108; S + 56; (S + 8) / 2 ^ 3 + 2147450880; x]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x2ca8))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption.
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-AF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-AF" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Stores.
End FXG.
