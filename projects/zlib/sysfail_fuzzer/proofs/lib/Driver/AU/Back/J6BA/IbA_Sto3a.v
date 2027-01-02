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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Sto1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Sto2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6aW.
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
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.
Definition sto_IR : Z := (addr! (AddrAUS.f_inflateBack + 0x810)).
Definition sto_O : Z := (addr! (AddrAUS.f_inflateBack + 0x820)).
Definition sto_OR : Z := (addr! (AddrAUS.f_inflateBack + 0x924)).
Definition sto_M : Z := (addr! (AddrAUS.f_inflateBack + 0x838)).
Definition sto_MR : Z := (addr! (AddrAUS.f_inflateBack + 0x850)).
Definition icO_C : cfg := CFG [] [] [] [sto_O] [].
Definition icI_C : cfg := CFG [] [] [] [AddrAUS.f_ib_in] [].
Definition icN_C : cfg := CFG [] [] [] [pcb_innull2] [].
Definition icM_C : cfg := CFG [] [] [] [sto_M] [].
Definition icU_C : cfg := CFG [] [] [] [AddrAUS.f_ib_out] [].
Definition icL_C : cfg := CFG [] [] [] [pcb_leave] [].
Definition icA_C : cfg := CFG [] [] [] [AddrAUS.f___asan_memcpy] [].
Definition icB_C : cfg := CFG [] [] [] [sto_C; sto_Z] [].
Lemma sto_c_go : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have -> 0 < have < 2 ^ 31 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Sto2a.sto_C) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_O) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R have H24 Hh. unfold sto_C, sto_O. symex_pc_lit.
  symexF s6a_segs icO_C 5%nat [true] (@nil (option expr)) [(24, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x7fc))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CG" T end; fail]|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity | match type of Hfr with ?T => idtac "FR-CG" T end; fail].
Qed.
Lemma sto_c_call : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) ->
  0 < FA < 2 ^ 59 -> 0 <= CP < 2 ^ 63 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 456) 8 CP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 448) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_in -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Sto2a.sto_C) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_in) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw CP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_IR
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF CP H9 H24 H17 HFA HC HNF C456 C448 Rf. unfold sto_C, sto_IR. symex_pc_lit.
  symexF s6a_segs icI_C 10%nat [false] [RVal (EVar 34%nat); RVal (ELit AddrAUS.f_ib_in)]
    [(9, EVar 32%nat); (24, ELit 0); (17, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x7fc))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CC" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CC" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_ir_go : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF n : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 < n < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_IR) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_O) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [17; 24]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF n H9 H10 HFA HNF Hn C472 Rf. unfold sto_IR, sto_O. symex_pc_lit.
  symexF s6a_segs icO_C 10%nat [true] [RVal (EVar 34%nat)] [(9, EVar 32%nat); (10, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48)] NoRegions [FA; n; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x810))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IRG" T end; fail]|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_ir_null : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_IR) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbIn6aW.pcb_innull2) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [17; 24]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF H10 H9 HFA HNF C472 Rf. unfold sto_IR, pcb_innull2. symex_pc_lit.
  symexF s6a_segs icN_C 10%nat [false] [RVal (EVar 33%nat)]
    [(10, ELit 0); (9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^48)] NoRegions [FA; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x810))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRN" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IRN" T end; fail]|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_o_go : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (len have left : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw left -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len ->
  0 < left < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 <= len < 2 ^ 32 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_O) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_M) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.min (Z.min len have) left) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 20]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R len have left H21 H24 H20 Hl Hh Hn. unfold sto_O, sto_M. symex_pc_lit.
  destruct (Z.ltb_spec len have) as [L1|L1].
  - destruct (Z.ltb_spec len left) as [L2|L2].
    + symexF s6a_segs icM_C 10%nat [false; true; true] (@nil (option expr))
        [(21, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x820))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG1" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]| fr_done Hfr].
    + symexF s6a_segs icM_C 10%nat [false; true; false] (@nil (option expr))
        [(21, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x820))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG2" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG2" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]| fr_done Hfr].
  - destruct (Z.ltb_spec have left) as [L2|L2].
    + symexF s6a_segs icM_C 10%nat [false; false; true] (@nil (option expr))
        [(21, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x820))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG3" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG3" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]| fr_done Hfr].
    + symexF s6a_segs icM_C 10%nat [false; false; false] (@nil (option expr))
        [(21, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x820))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG4" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG4" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]| fr_done Hfr].
Qed.
Lemma sto_o_out : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S OD W ws : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 -> 0 <= OD < 2 ^ 64 -> 0 <= W < 2 ^ 63 -> 0 < ws < 2 ^ 31 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA 504 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 312) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 88)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 88)) 1 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 336) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 72)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 72)) 1 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 288) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 76)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 76)) 1 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 320) 8 (S + 88) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 344) 8 (S + 72) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 296) 8 (S + 76) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 352) 8 OD -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 360) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 88) 8 W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 72) 4 ws ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_O) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 76)) (Z_to_le_bytes 4 ws)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OD /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_OR
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 19; 21]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA S OD W ws H9 H21 HFA HS HSa HC HW Hws DS AmS AmF C312 Sh88 C336 Sh72 C288 Sh76 C320
    C344 C296 C352 C360 CW Cws W76 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 88) ltac:(lia)) as R72. pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60.
  pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64. unfold SHB in R72, R60, R64.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 88) AmS AmS ltac:(lia)) as A72.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 72) AmS AmS ltac:(lia)) as A60.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 76) AmS AmS ltac:(lia)) as A64.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 76) AmS AmF ltac:(lia)) as F64.
  unfold sto_O, sto_OR. symex_pc_lit.
  symexF s6a_segs icU_C 40%nat [true; true; false; false]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
     RVal (EVar 41%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat);
     RVal (EVar 33%nat); RVal (ELit AddrAUS.f_ib_out)]
    [(9, EVar 32%nat); (21, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^63);
     (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60)]
    NoRegions [FA; OD; shadow_of (S + 88); shadow_of (S + 72); S + 88; W; shadow_of (S + 76); S + 72; ws; S + 76]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x820))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OO" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OO" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | rz]| fr_done Hfr].
Qed.
Lemma sto_or_ok : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF len have ws : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 < have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 < ws < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_OR) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_M) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.min (Z.min len have) ws) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 17; 20]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF len have ws H10 H9 H24 H20 H21 HFA HNF Hh Hn Hws C472 Rf. unfold sto_OR, sto_M. symex_pc_lit.
  destruct (Z.leb_spec have len) as [L1|L1].
  - destruct (Z.ltb_spec have ws) as [L2|L2].
    + symexF s6a_segs icM_C 14%nat [true; true; true] [RVal (EVar 36%nat)]
        [(10, ELit 0); (9, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31); (36%nat, 2^48)]
        NoRegions [FA; have; len; ws; NF + 32] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x924))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK1" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
    + symexF s6a_segs icM_C 14%nat [true; true; false] [RVal (EVar 36%nat)]
        [(10, ELit 0); (9, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31); (36%nat, 2^48)]
        NoRegions [FA; have; len; ws; NF + 32] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x924))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK2" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK2" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  - destruct (Z.ltb_spec len ws) as [L2|L2].
    + symexF s6a_segs icM_C 14%nat [true; false; true] [RVal (EVar 36%nat)]
        [(10, ELit 0); (9, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31); (36%nat, 2^48)]
        NoRegions [FA; have; len; ws; NF + 32] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x924))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK3" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK3" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
    + symexF s6a_segs icM_C 14%nat [true; false; false] [RVal (EVar 36%nat)]
        [(10, ELit 0); (9, EVar 32%nat); (24, EVar 33%nat); (20, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31); (36%nat, 2^48)]
        NoRegions [FA; have; len; ws; NF + 32] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x924))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK4" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK4" T end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [f_equal; lia | rz]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_or_stop : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF LF rc : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc -> rc <> 0 -> 0 <= rc < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw LF ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= LF < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) ->
  (forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sto_OR) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_leave) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 376)) (Z_to_le_bytes 8 LF)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 17; 18]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF LF rc H10 Hrc Hr H9 H21 HFA HNF Hl C472 WF Rf. unfold sto_OR, pcb_leave. symex_pc_lit.
  symexF s6a_segs icL_C 10%nat [false] [RVal (EVar 35%nat)] [(10, EVar 34%nat); (9, EVar 32%nat); (21, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^48)] NoRegions [FA; LF; rc; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x924))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORS" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORS" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
