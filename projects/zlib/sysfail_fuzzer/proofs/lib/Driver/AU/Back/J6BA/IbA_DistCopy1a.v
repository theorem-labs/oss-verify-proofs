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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenFast2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac side_step :=
  first [ match goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 ?x] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small x) by lia end
        | match goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 64 ?x] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side_step_in H :=
  first [ match type of H with context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 ?x] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small x) in H by lia end
        | match type of H with context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 64 ?x] => rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small x) in H by lia end
        | match type of H with context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) in H by lia end
        | match type of H with context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) in H by lia end
        | match type of H with context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) in H by lia | rewrite (proj2 (Z.ltb_ge a b)) in H by lia] end
        | rewrite Z.sub_0_l in H
        | rewrite Z.sub_0_r in H
        | rewrite Z.land_m1_l in H
        | rewrite Z.land_0_l in H ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.
Local Ltac ubn :=
  lazymatch goal with
  | |- Z.lxor _ _ <> 0 =>
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; repeat side_step;
      first [ ub_nullkeep | vm_compute; discriminate | vm_compute; lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; repeat side_step_in Hms;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in symex_reg HR r as Q; rewrite Q;
  first [ reflexivity | f_equal; repeat side_step; lia
        | match goal with |- ?G => idtac "REGV" r G end; fail ].
Definition dk_M : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x227c)).
Definition dk_H : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x2280)).
Definition dk_T : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x22e4)).
Definition dk_OR : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x22d8)).
Definition dk_L : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x239c)).
Definition dkH_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [dk_H] [].
Definition dkT_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [dk_T] [].
Definition dkU_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out] [].
Definition dkV_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_leave] [].
Definition dkL_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [dk_L] [].
Lemma dk_OR_ret : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_OR).
Proof. unfold dk_OR, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma dk_enter : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA PUT : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> 0 < FA < 2 ^ 59 -> 0 <= PUT < 2 ^ 63 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 328) 8 PUT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_M) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_H) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw PUT /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [19]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA PUT H9 HFA HP C328 Rf. unfold dk_M, dk_H. symex_pc_lit.
  symexF s6a_segs dkH_C 5%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^63)] NoRegions [FA; PUT] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x227c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKE" G end.
  exists R'. split; [hms Hms|]. split; [regv HR (19%bv : reg) | fr_done Hfr].
Qed.
Lemma dk_go : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA left : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> 0 < FA < 2 ^ 59 -> 0 < left < 2 ^ 31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 left -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_H) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_T) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw left /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA left H9 HFA Hl C376 Rf. unfold dk_H, dk_T. symex_pc_lit.
  symexF s6a_segs dkT_C 8%nat [true] [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^31)] NoRegions [FA; left] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x2280))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKG" G end.
  exists R'. split; [hms Hms|]. split; [regv HR (10%bv : reg) | fr_done Hfr].
Qed.
Lemma dk_room : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S W ws OD : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 0 <= OD < 2 ^ 63 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA 504 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 312) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 88)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 336) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 72)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 288) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 76)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 320) 8 (S + 88) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 344) 8 (S + 72) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 296) 8 (S + 76) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 352) 8 OD -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 360) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 88) 8 W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 72) 4 ws ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  (forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_H) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 76)) (Z_to_le_bytes 4 ws)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 376)) (Z_to_le_bytes 8 ws)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OD /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_OR
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw W
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 19]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA S W ws OD H9 HFA HS HSa HW Hws HOD DS AmS AmF ZS C376 C312 C336 C288 C320 C344 C296
    C352 C360 CW Cws W64 W376 Rf Rs Rsh.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 88) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh72.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 76) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh64.
  pose proof (shadow_of_range (S + 88) ltac:(lia)) as R72. pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60.
  pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64. unfold SHB in R72, R60, R64.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 88) AmS AmS ltac:(lia)) as A72.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 72) AmS AmS ltac:(lia)) as A60.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 76) AmS AmS ltac:(lia)) as A64.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 76) AmS AmF ltac:(lia)) as F64.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 88) AmS AmF ltac:(lia)) as F72.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 72) AmS AmF ltac:(lia)) as F60.
  unfold dk_H, dk_OR. symex_pc_lit.
  symexF s6a_segs dkU_C 40%nat [false; false; false; false]
    [RVal (ELit 0); RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat);
     RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat);
     RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit AddrAUS.f_ib_out)]
    [(9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^60);
     (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^63)]
    NoRegions [FA; shadow_of (S + 88); shadow_of (S + 72); S + 88; W; S + 76; shadow_of (S + 76); S + 72; ws; OD]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x2280))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_sep.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKR" G end.
  exists R'. split; [hms Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (1%bv : reg)|]. split; [regv HR (19%bv : reg) | fr_done Hfr].
Qed.
Lemma dk_or_stop : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF rc : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc -> rc <> 0 -> 0 <= rc < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_OR) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_leave) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-5) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 17; 18]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF rc H10 Hrc Hr H9 HFA HNF C472 Rf. unfold dk_OR, pcb_leave. symex_pc_lit.
  symexF s6a_segs dkV_C 10%nat [true] [RVal (EVar 34%nat)] [(10, EVar 32%nat); (9, EVar 33%nat)]
    [(32%nat, 2^64); (33%nat, 2^59); (34%nat, 2^48)] NoRegions [rc; FA; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x22d8))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKS" G end.
  exists R'. split; [hms Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (17%bv : reg) | fr_done Hfr].
Qed.
Lemma dk_or_go : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_OR) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_T) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [17; 28]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R FA NF H10 H9 HFA HNF C472 Rf. unfold dk_OR, dk_T. symex_pc_lit.
  symexF s6a_segs dkT_C 10%nat [false] [RVal (EVar 33%nat)] [(10, ELit 0); (9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^48)] NoRegions [FA; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x22d8))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKO" G end.
  exists R'. split; [hms Hms|].
  split; [regv HR (17%bv : reg)|]. split; [regv HR (28%bv : reg) | fr_done Hfr].
Qed.
Section Path.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S PUT ws off len left : Z).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA.
  Hypothesis H19 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw PUT.
  Hypothesis H18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 112).
  Hypothesis H20 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HP : 0 < PUT < 2 ^ 47.
  Hypothesis Hws : 0 < ws < 2 ^ 31.
  Hypothesis Hoff : 0 <= off <= ws.
  Hypothesis Hl : 0 < left < 2 ^ 31.
  Hypothesis Hlen : 0 < len < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA 504.
  Hypothesis ZS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C336 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 336) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 72)).
  Hypothesis C344 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 344) 8 (S + 72).
  Hypothesis C376 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 left.
  Hypothesis C272 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880).
  Hypothesis C408 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 408) 8 (S + 108).
  Hypothesis Cws : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 72) 4 ws.
  Hypothesis Coff : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 112) 4 off.
  Hypothesis Clen : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 108) 4 len.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis W376 : forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Definition dkp_mem (cp : Z) : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 (len - cp))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 376)) (Z_to_le_bytes 8 (left - cp)).
  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.shadow_of_range (S + 72) ltac:(lia)) as R60; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in R60;
    assert (B96 : 0 <= (S + 112) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.shadow_apart_or S 7176 FA 504 (S + 108) AmS AmF ltac:(lia)) as F92;
    unfold dkp_mem, dk_T, dk_L; symex_pc_lit.
  Local Tactic Notation "walk" constr(B) constr(K) ident(R') ident(HR) ident(Hfr) ident(Hms) :=
    symexF s6a_segs dkL_C 60%nat [false; false; B; false; false; false; K; false]
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39%nat);
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 40%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 41%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 42%nat); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 43%nat)]
      [(9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat); (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat); (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^60);
       (38%nat, 2^31); (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^31)]
      NoRegions [FA; PUT; S + 112; (S + 112) / 2 ^ 3 + 2147450880; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 72); S + 72; ws; off; left;
                 (S + 108) / 2 ^ 3 + 2147450880; S + 108; len]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x22e4))) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.
  Local Ltac tail :=
    try ubn; try sh_rd; try sh_sep; try side; try symexF_acc;
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  Lemma dk_pathA : ws - off < left ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_T) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_L) (dkp_mem (Z.min (left - (ws - off)) len)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw PUT /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ws - off) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.min (left - (ws - off)) len)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 13]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using All.
    intros Lt. pre.
    destruct (Z_lt_le_dec (left - (ws - off)) len) as [K | K];
      [rewrite (Z.min_l (left - (ws - off)) len) by lia; walk false true R' HR Hfr Hms
      | rewrite (Z.min_r (left - (ws - off)) len) by lia; walk false false R' HR Hfr Hms].
    all: tail.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKA" G end.
    all: exists R'; split; [first [hms Hms | rewrite ?Z.sub_diag; hms Hms]|];
         (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
         (split; [regv HR (13%bv : reg) | fr_done Hfr]).
  Qed.
  Lemma dk_pathB : left <= ws - off -> off < PUT ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_T) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw dk_L) (dkp_mem (Z.min left len)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw PUT /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (- off) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.min left len)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 13]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using All.
    intros Ge OP. pre.
    assert (Lx : 1 <= Z.lxor PUT off).
    { destruct (Z_lt_le_dec (Z.lxor PUT off) 1) as [L | G]; [| exact G].
      pose proof (lxor_lt1_eq PUT off ltac:(lia) ltac:(lia) L). lia. }
    destruct (Z_lt_le_dec left len) as [K | K];
      [rewrite (Z.min_l left len) by lia; walk true true R' HR Hfr Hms
      | rewrite (Z.min_r left len) by lia; walk true false R' HR Hfr Hms].
    all: tail.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKB" G end.
    all: exists R'; split; [first [hms Hms | rewrite ?Z.sub_diag; hms Hms]|];
         (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
         (split; [regv HR (13%bv : reg) | fr_done Hfr]).
  Qed.
End Path.
End FXG.
