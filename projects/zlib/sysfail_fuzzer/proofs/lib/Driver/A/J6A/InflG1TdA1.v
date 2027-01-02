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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA1.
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

Definition ity_A : Z := (addr! (AddrAS.f_inflate + 0xf7c)).
Definition itd_D : Z := (addr! (AddrAS.f_inflate + 0xf8c)).
Definition itd_J : Z := (addr! (AddrAS.f_inflate + 0x1020)).
Definition ityL_C : cfg := CFG [] [] [] [pca_leave] [].
Definition ityD_C : cfg := CFG [] [] [] [itd_D] [].
Definition itdJ_C : cfg := CFG [] [] [] [itd_J] [].
Definition itdP_C : cfg := CFG [] [] [] [ihd_D] [].
 
Definition itd_FXR : Z := (addr! (AddrAS.f_inflate + 0x1da4)).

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
   
  Hypothesis C72 : cell s6a_segs M (FA + 72) 8 S.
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

   
  Lemma ity_lv : 5 <= fl -> cell s6a_segs M (FA + 168) 8 (fl - 5) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ity_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 23 = zw ret /\ (forall q, reg_in q [11; 12; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H5 C168. pre. unfold ity_A, pca_leave.
    symexF s6a_segs ityL_C 20%nat [false; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2); (34%nat, 2^64); (35%nat, 2^48)]
      NoRegions [FA; fl - 5; ret; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0xf7c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TYLV" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TYLV" T end; fail]|].
    split; [rg HR (23%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G27" G end; fail])|].
    fr_done Hfr.
  Qed.

   
  Lemma ity_go : fl <= 4 -> cell s6a_segs M (FA + 168) 8 (fl + (2 ^ 64 - 5)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ity_A) M s6a_rom) (mkst R' (zw itd_D) M s6a_rom)
      /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H4 C168. pre. unfold ity_A, itd_D.
    symexF s6a_segs ityD_C 20%nat [true] [RVal (EVar 33%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64)]
      NoRegions [FA; fl + (2 ^ 64 - 5)] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0xf7c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TYGO" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TYGO" T end; fail]|].
    fr_done Hfr.
  Qed.

   
  Lemma itd_last : last <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom)
                 (mkst R' (zw ihd_D) (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x)) (zw (S + 8))
                                            (Z_to_le_bytes 4 16206)) s6a_rom)
      /\ getr R' 19 = zw (Z.land bits (-8)) /\ getr R' 20 = zw (Z.shiftr hold (Z.land bits 7))
      /\ (forall q, reg_in q [11; 12; 14; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros L0. pre. unfold itd_D, ihd_D.
    symexF s6a_segs itdP_C 30%nat [true; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 35%nat); (19, EVar 36%nat); (20, EVar 37%nat);
       (30, EVar 38%nat); (1, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48)]
      NoRegions [FA; S + 12; last; x; bits; hold; (S + 8) / 2 ^ 3 + 2147450880; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0xf8c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDLAST" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDLAST" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G19" G end; fail])|].
    split; [rg HR (20%bv : reg) ltac:(assert (Bm : 0 <= bits mod 2 ^ 3 < 2 ^ 3) by (apply Z.mod_pos_bound; lia);
                                       rewrite zalu_srl_small by lia; change 7 with (Z.ones 3);
                                       rewrite Z.land_ones, Z.shiftr_div_pow2 by lia; reflexivity)|].
    fr_done Hfr.
  Qed.

   
  Lemma itd_dry : last = 0 -> bits <= 2 -> have = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 23 = zw ret /\ (forall q, reg_in q [11; 12; 14; 15; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros L0 B2 V0. pre. unfold itd_D, pca_leave.
    symexF s6a_segs ityL_C 30%nat [true; true; false; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (19, EVar 38%nat); (27, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^48); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 3);
       (39%nat, 1)]
      NoRegions [FA; S + 12; last; S; ret; (ZP + 24) / 2 ^ 3 + 2147450880; bits; have] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0xf8c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDDRY" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDDRY" T end; fail]|].
    split; [rg HR (23%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G27D" G end; fail])|].
    fr_done Hfr.
  Qed.

   
  Lemma itd_skip : last = 0 -> 3 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom) (mkst R' (zw itd_J) M s6a_rom)
      /\ getr R' 11 = zw ((S + 12) / 2 ^ 3 + 2147450880) /\ getr R' 14 = zw (S + 12) /\ getr R' 15 = zw S
      /\ (forall q, reg_in q [11; 12; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof.
    intros L0 B3. pre. unfold itd_D, itd_J.
    symexF s6a_segs itdJ_C 30%nat [true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (19, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^48); (38%nat, 64)]
      NoRegions [FA; S + 12; last; S; 0; 0; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0xf8c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDSKIP" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDSKIP" T end; fail]|].
    split; [rg HR (11%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G11S" G end; fail])|].
    split; [rg HR (14%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G14S" G end; fail])|].
    split; [rg HR (15%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G15S" G end; fail])|].
    fr_done Hfr.
  Qed.

End W.
End FXG.
