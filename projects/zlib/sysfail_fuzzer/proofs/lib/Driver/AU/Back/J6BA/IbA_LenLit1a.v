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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenFast2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac bits_side :=
  lazymatch goal with
  | |- Z.land ?o 32 <> 0 => assumption
  | |- Z.land ?o 32 = 0 => assumption
  | |- Z.land ?o 64 <> 0 => assumption
  | |- _ => idtac
  end.
Lemma ll_eob : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S op : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw op ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 ->
  0 < op < 256 -> Z.land op 32 <> 0 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA 504 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) 1 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 64) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TYPE ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TYPE)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA S op H9 H11 HFA HS HSa Hop H32 DS AmS AmF C384 Sh8 C392 C64 W8 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  unfold ls_E, pcb_disp, TYPE in *. symex_pc_lit.
  symexF s6a_segs llD_C 30%nat [false; true; false]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 16191)]
    [(9, EVar 32%nat); (11, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^60); (35%nat, 2^60)]
    NoRegions [FA; op; shadow_of (S + 8); S + 8] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x1b10))) M s6a_rom) R' HR Hfr Hms.
  all: try bits_side.
  all: try sh_sep.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEB" G end.
  exists R'. split; [hms Hms | fr_done Hfr].
Qed.
Lemma ll_bad : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP op : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw op ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 ->
  0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 <> 0 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 504 <= ZP) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ZP 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA 504 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 208) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 48)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 48)) 1 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 200) 8 (ZP + 48) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) 1 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 280) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ZP 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_infback____str__9)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8))
                              (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA S ZP op H9 H11 HFA HS HSa HZ HZa Hop H32 H64 DS DZS DZF AmS AmZ AmF C208 ShZ C200 C384 Sh8 C392
    C280 WZ W8 Rf Rs Rsh Rz Rzsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ.
  unfold SHB in R8, RZ.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as A8Z.
  pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZ.
  unfold ls_E, pcb_disp, BAD in *. symex_pc_lit.
  symexF s6a_segs llD_C 40%nat [false; false; true; true; false]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0);
     RVal (EVar 37%nat); RVal (ELit 16209)]
    [(9, EVar 32%nat); (11, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^60)]
    NoRegions [FA; op; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); S + 8]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x1b10))) M s6a_rom) R' HR Hfr Hms.
  all: try bits_side.
  all: try sh_sep.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LBD" G end.
  exists R'. split; [hms Hms | fr_done Hfr].
Qed.
End FXG.
