(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Definition sto_H : Z := (addr! (AddrAUS.f_inflateBack + 0x4ec)).
Definition sto_R : Z := (addr! (AddrAUS.f_inflateBack + 0x504)).
Definition sto_P : Z := (addr! (AddrAUS.f_inflateBack + 0x518)).
Definition sto_E : Z := (addr! (AddrAUS.f_inflateBack + 0x7bc)).
Definition sto_N : Z := (addr! (AddrAUS.f_inflateBack + 0x2900)).
Definition isH_C : cfg := CFG [] [] [] [sto_H; sto_E] [].
Definition isP_C : cfg := CFG [] [] [] [sto_P] [].
Definition isI_C : cfg := CFG [] [] [] [AddrAUS.f_ib_in] [].
Definition isN_C : cfg := CFG [] [] [] [sto_N] [].
Lemma land24 : forall x, 0 <= x < 32 -> Z.land x 24 = x - Z.land x 7.
Proof.
  intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
  revert Hn. generalize (Z.to_nat x). intros n Hn.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.
Lemma sto_bb_small : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA hold bits Q : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw Q ->
  0 < FA < 2 ^ 59 -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 32 -> 0 <= Q < 2 ^ 63 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.STORED)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_H) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr hold (Z.land bits 7)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits - Z.land bits 7)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits - Z.land bits 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw Q
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 19; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA hold bits Q H9 H25 H21 H27 HFA Hh Hb HQ Rf.
  unfold pcb_arm, sto_H. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symexF s6a_segs isH_C 12%nat [false] (@nil (option expr))
    [(9, EVar 32%nat); (25, EVar 33%nat); (21, EVar 34%nat); (27, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 32); (35%nat, 2^63)] NoRegions [FA; hold; bits; Q] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x4d0))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBS" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  assert (L24 : Z.land bits 24 = bits - Z.land bits 7) by (apply land24; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BBS" T end; fail]|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_bb_big : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA hold bits Q : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw Q ->
  0 < FA < 2 ^ 59 -> 0 <= hold < 2 ^ 64 -> 32 <= bits < 64 -> 0 <= Q < 2 ^ 63 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.STORED)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr hold (Z.land bits 7)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits - Z.land bits 7)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw Q
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 19; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA hold bits Q H9 H25 H21 H27 HFA Hh Hb HQ Rf.
  unfold pcb_arm, sto_E. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symexF s6a_segs isH_C 12%nat [true] (@nil (option expr))
    [(9, EVar 32%nat); (25, EVar 33%nat); (21, EVar 34%nat); (27, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63)] NoRegions [FA; hold; bits; Q] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x4d0))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBB" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BBB" T end; fail]|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split.
  { symex_reg HR (21%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_hd_go : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (bits have : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have -> 0 <= bits < 64 -> 0 < have < 2 ^ 31 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_H) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_P) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [18]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R bits have H10 H24 Hb Hhv. unfold sto_H, sto_P. symex_pc_lit.
  symexF s6a_segs isP_C 10%nat [true] (@nil (option expr)) [(10, EVar 32%nat); (24, EVar 33%nat)]
    [(32%nat, 64); (33%nat, 2^31)] NoRegions [bits; have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x4ec))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-HDG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HDG" T end; fail]|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_hd_call : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP bits : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) ->
  0 < FA < 2 ^ 59 -> 0 <= bits < 64 -> 0 <= CP < 2 ^ 63 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 456) 8 CP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 448) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_in -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_H) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_in) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw CP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 18]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF CP bits H9 H10 H24 H17 HFA Hb HC HNF C456 C448 Rf. unfold sto_H, sto_R. symex_pc_lit.
  symexF s6a_segs isI_C 20%nat [false] [RVal (EVar 34%nat); RVal (ELit AddrAUS.f_ib_in)]
    [(9, EVar 32%nat); (10, EVar 33%nat); (24, ELit 0); (17, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^63); (35%nat, 2^48)]
    NoRegions [FA; bits; CP; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x4ec))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-HDC" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HDC" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_ret_go : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF n : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 < n < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_R) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_P) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF n H9 H10 HFA HNF Hn C472 Rf. unfold sto_R, sto_P. symex_pc_lit.
  symexF s6a_segs isP_C 10%nat [true] [RVal (EVar 34%nat)] [(9, EVar 32%nat); (10, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48)]
    NoRegions [FA; n; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x504))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RTG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RTG" T end; fail]|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_ret_null : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_R) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_N) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF H9 H10 HFA HNF C472 Rf. unfold sto_R, sto_N. symex_pc_lit.
  symexF s6a_segs isN_C 10%nat [false] [RVal (EVar 33%nat)] [(9, EVar 32%nat); (10, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48)]
    NoRegions [FA; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x504))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RTN" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RTN" T end; fail]|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_byte_h : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (NF x hold bits have b P L : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2 ->
  0 < NF < 2 ^ 47 -> 0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < have < 2 ^ 31 -> 0 <= b < 256 ->
  0 <= P -> 0 < L -> P + L <= 2 ^ 47 -> P <= x < P + L -> 0 < x ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng NF 64 -> (P + L <= NF + 32 \/ NF + 40 <= P) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M P L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (NF + 32) 8 x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M x 1 b ->
  (forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (NF + 32) 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_P) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_H) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits + 8)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (have - 1)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R NF x hold bits have b P L H17 HSB H25 H21 H18 H24 H28 HNF Hh Hb Hhv Hbb HP HL HPL Hx Hx0 AmP AmN DPN
    Zp Cnx Cb WN Rn Rp Rsh.
  unfold SHB in HSB. unfold sto_P, sto_H.
  pose proof (shadow_of_range x ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in Rx.
  destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  destruct (Z.eq_dec k 0) as [-> | Hk0].
  -
    symexF s6a_segs isH_C 30%nat [true; false; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(17, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
       (24, EVar 35%nat); (28, ELit 2)]
      [(32%nat, 2^48); (33%nat, 2^16); (34%nat, 17); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
      NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x518))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BH0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BH0" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G25" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF s6a_segs isH_C 30%nat [true; true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(17, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
       (24, EVar 35%nat); (28, ELit 2)]
      [(32%nat, 2^48); (33%nat, 2^16); (34%nat, 17); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
      NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x518))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BH1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BH1" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G25b" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
Qed.
Lemma sto_byte_e : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (NF x hold have b P L : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 24 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 24 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2 ->
  0 < NF < 2 ^ 47 -> 0 <= hold < 2 ^ 24 -> 0 < have < 2 ^ 31 -> 0 <= b < 256 ->
  0 <= P -> 0 < L -> P + L <= 2 ^ 47 -> P <= x < P + L -> 0 < x ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng NF 64 -> (P + L <= NF + 32 \/ NF + 40 <= P) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M P L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (NF + 32) 8 x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M x 1 b ->
  (forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (NF + 32) 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_P) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_E) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold + b * 2 ^ 24) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 32 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (have - 1)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R NF x hold have b P L H17 HSB H25 H21 H18 H24 H28 HNF Hh Hhv Hbb HP HL HPL Hx Hx0 AmP AmN DPN
    Zp Cnx Cb WN Rn Rp Rsh.
  unfold SHB in HSB. unfold sto_P, sto_E.
  pose proof (shadow_of_range x ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in Rx.
  destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
  destruct (Z.eq_dec k 0) as [-> | Hk0].
  - symexF s6a_segs isH_C 30%nat [true; false; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(17, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, ELit 24); (18, ELit 24);
       (24, EVar 35%nat); (28, ELit 2)]
      [(32%nat, 2^48); (33%nat, 2^24); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
      NoRegions [NF + 32; hold; 0; have; x; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x518))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BE0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BE0" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G25e" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF s6a_segs isH_C 30%nat [true; true; true; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(17, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, ELit 24); (18, ELit 24);
       (24, EVar 35%nat); (28, ELit 2)]
      [(32%nat, 2^48); (33%nat, 2^24); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
      NoRegions [NF + 32; hold; 0; have; x; b; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x518))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BE1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BE1" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                             | match goal with |- ?G => idtac "G25f" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
Qed.
End FXG.
