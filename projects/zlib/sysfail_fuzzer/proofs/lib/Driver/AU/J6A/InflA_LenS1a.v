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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Lemma code_read_lo16 : forall (segs : list Segment) m (A : Z) v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell segs m A 4 v ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw A) 2 = Some bs /\ bytes_le_to_Z bs = v mod 65536.
Proof.
  intros segs m A v Hc. unfold cell in Hc.
  exists (firstn 2 (Z_to_le_bytes 4 v)). split.
  - exact (rdn_firstn segs m 4 (zw A) _ 2 Hc ltac:(lia)).
  - rewrite firstn_Z_to_le_bytes by lia. rewrite bytes_le_to_Z_of_Z.
    change (2 ^ (8 * Z.of_nat 2)) with 65536. reflexivity.
Qed.
Lemma ctab_read_lo16 : forall (segs : list Segment) m A n f i a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells segs m A 4 4 n f -> 0 <= i < n -> a = A + 4 * i ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) 2 = Some bs /\ bytes_le_to_Z bs = (f i) mod 65536.
Proof. intros segs m A n f i a Hc Hi ->. apply code_read_lo16. exact (Hc i Hi). Qed.

 
Lemma here_bits_lo16 : forall t cv, (Z.lor (cv * 2 ^ 16) (t mod 65536) / 2 ^ 8) mod 2 ^ 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits t.
Proof.
  intros t cv.
  assert (E : Z.lor (cv * 2 ^ 16) (t mod 65536) = cv * 2 ^ 16 + t mod 65536).
  { symmetry. apply Z.add_nocarry_lor. apply Z.bits_inj'. intros k Hk.
    rewrite Z.land_spec, Z.bits_0. change 65536 with (2 ^ 16).
    destruct (Z.ltb_spec k 16) as [L|G].
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. apply Bool.andb_false_r. }
  rewrite E, code_bits_eq. change (2 ^ 16) with 65536. change (2 ^ 8) with 256.
  Z.to_euclidean_division_equations. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac idx := rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP.IbA_LenSp.ls_idx0_probe, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP.IbA_LenSp.ls_idx0_probe' by lia; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx;
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _) 1 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits _ =>
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InflMem.ctab_read_bits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _) 1 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op _ =>
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InflMem.ctab_read_op OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_val _ =>
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 65536 =>
      apply (ctab_read_lo16 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | idx; f_equal; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; lia].
 
Local Ltac reg1 HR r a :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | destruct (Z.ltb_spec 0 a); [reflexivity | exfalso; lia]].
 
Local Ltac regb HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; rewrite here_bits_lo16; reflexivity.

 
Definition ials_S : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x37c0)).
Definition ials_H : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x38cc)).
Definition ials_B : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x3970)).
Definition ialsS_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [ials_S] [].
Definition ialsH_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [ials_H] [].
Definition ialsB_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [ials_B] [].

 
Lemma ials_slow : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Mb : word -> option byte) (Rb : bvmap 5 word) (FA have left bits : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA ->
  0 <= have < 2 ^ 31 -> 0 <= left < 2 ^ 31 -> 0 <= bits < 64 -> 0 < FA < 2 ^ 59 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (FA + 496) 8 left -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544 ->
  (have < 6 \/ left < 258 \/ 8 <= bits) ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst Rb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN)) Mb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ials_S) Mb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb q).
Proof.
  intros RNG Mb Rb FA have left bits H17 H5 H9 Hhv Hl Hb HFA C496 Rf Hsl.
  replace (pca_arm LEN) with (addr! (AddrAUS.f_inflate + 0x3624)) by (vm_compute; reflexivity).
  unfold ials_S. symex_pc_lit.
  destruct (Z_lt_le_dec have 6) as [L6|G6].
  -  
    symexF s6a_segs ialsS_C 10%nat [true] (@nil (option expr)) [(17, EVar 32%nat)]
      [(32%nat, 6)] NoRegions [have] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAUS.f_inflate + 0x3624))) Mb s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALSA" G end.
    exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
  - destruct (Z_lt_le_dec left 258) as [L2|G2].
    +  
      symexF s6a_segs ialsS_C 12%nat [false; true] [RVal (EVar 33%nat)]
        [(17, EVar 32%nat); (9, EVar 34%nat)]
        [(32%nat, 2^31); (33%nat, 258); (34%nat, 2^59)] NoRegions [have; left; FA] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAUS.f_inflate + 0x3624))) Mb s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALSB" G end.
      exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
    + assert (B8 : 8 <= bits) by lia.
       
      symexF s6a_segs ialsS_C 14%nat [false; false; true] [RVal (EVar 33%nat)]
        [(17, EVar 32%nat); (9, EVar 34%nat); (5, EVar 35%nat)]
        [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^59); (35%nat, 64)] NoRegions [have; left; FA; bits] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAUS.f_inflate + 0x3624))) Mb s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALSC" G end.
      exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Section Entry.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S A n hold bits lb nx have : Z) (tab : Z -> Z).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA.
  Hypothesis H23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold.
  Hypothesis H5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits.
  Hypothesis H17 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have.
  Hypothesis H25 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hlb : 1 <= lb <= 15.
  Hypothesis Hix : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb < n.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 544 <= A.
  Hypothesis DAB : A + 4 * n <= S + 7164 \/ S + 7168 <= A.
  Hypothesis AmF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA 544.
  Hypothesis AmS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176.
  Hypothesis AmA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis ZA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb A (4 * n).
   
  Hypothesis C216 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (FA + 216) 8 (S + 7164).
  Hypothesis C200 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (FA + 200) 8 (S + 120).
  Hypothesis C192 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (FA + 192) 8 (S + 136).
  Hypothesis C536 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 nx.
  Hypothesis C104 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (S + 120) 8 A.
  Hypothesis C120 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (S + 136) 4 lb.
  Hypothesis TAB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb A 4 4 n tab.
  Hypothesis WB : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None.
  Hypothesis W320 : forall x : word, FA + 320 <= bv_unsigned x < FA + 328 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateGarbBase.BITSv_bound hold lb ltac:(lia)) as Bi;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InflMem.code_bits_range (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb))) as Rcb;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.InflMem.code_val_range (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb))) as Rcv;
    pose proof (Z.mod_pos_bound (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb)) 65536 ltac:(lia)) as Rlo;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb S 7176 (S + 7164) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as ShBk;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb S 7176 (S + 120) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh104;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb S 7176 (S + 136) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh120;
    assert (BBk : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B104 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B120 : 0 <= (S + 136) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in H25;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbA_LenFast2a.lhd T) in H) in hide DSF; hide DAF; hide DAB;
    unfold ials_S; symex_pc_lit.

   
  Definition ials_mem : word -> option byte :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 320))
           (Z_to_le_bytes 8 ((S + 7164) / 2 ^ 3 + 2147450880)).

  


   
  Lemma ials_entry_hit : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb)) <= bits ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst Rb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ials_S) Mb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ials_B) ials_mem OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw A /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zaluw ALU_SLL (-1) lb) (-1))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw nx /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw nx
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (8 * have) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (have * 2 ^ 32)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_val (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb)) * 2 ^ 16) (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb) mod 65536))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_val (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb)) * 2 ^ 16) (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb) mod 65536) / 2 ^ 8)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 28; 29; 30; 31]%bv = false ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb q).
  Proof.
    intros Hcb. pre. unfold ials_B, ials_mem.
    symexF s6a_segs ialsB_C 80%nat [true; true; true; true; true; true; false; false; true]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 42%nat); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (23, EVar 33%nat); (5, EVar 34%nat); (17, EVar 35%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^31); (36%nat, 2^63);
       (37%nat, 2^60); (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 16); (42%nat, 65536); (43%nat, 65536)]
      NoRegions [FA; hold; bits; have; nx; S + 7164; S + 120; S + 136; A; lb;
                 code_val (tab (BITSv hold lb)); tab (BITSv hold lb) mod 65536]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAUS.f_inflate + 0x37c0))) Mb s6a_rom) R' HR Hfr Hms.
    all: try idx.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (idx; symexF_acc).
     
    all: try (rewrite here_bits_lo16; lia).
    all: try (lazymatch goal with |- Z.lxor (if 0 <? A then 1 else 0) _ <> 0 =>
                destruct (Z.ltb_spec 0 A); [| lia];
                destruct (Z.ltb_spec (BITSv hold lb * 2 ^ 2 + A) 1); [lia|]; cbn; discriminate end).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALEH" G end.
    exists R'.
    split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IALEH" T; fail end end|].
    split; [regv HR (16%bv : reg)|]. split; [regv HR (19%bv : reg)|].
    split; [regv HR (5%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (31%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    split; [regv HR (28%bv : reg)|]. split; [regv HR (11%bv : reg)|].
    split; [reg1 HR (17%bv : reg) A|]. split; [regv HR (7%bv : reg)|]. split; [regv HR (22%bv : reg)|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (20%bv : reg)|]. split; [regb HR (30%bv : reg)|].
    split; [regv HR (12%bv : reg)|]. split; [regv HR (29%bv : reg)|].
    fr_done Hfr.
  Qed.

   
  Lemma ials_entry_miss : bits < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.BITSv hold lb)) ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst Rb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ials_S) Mb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ials_H) ials_mem OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw A /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zaluw ALU_SLL (-1) lb) (-1))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw nx /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw nx
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (8 * have) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (have * 2 ^ 32)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 28; 29; 30; 31]%bv = false ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb q).
  Proof.
    intros Hcb. pre. unfold ials_H, ials_mem.
    symexF s6a_segs ialsH_C 80%nat [true; true; true; true; true; true; false; false; false]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 42%nat); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (23, EVar 33%nat); (5, EVar 34%nat); (17, EVar 35%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^31); (36%nat, 2^63);
       (37%nat, 2^60); (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 16); (42%nat, 65536); (43%nat, 65536)]
      NoRegions [FA; hold; bits; have; nx; S + 7164; S + 120; S + 136; A; lb;
                 code_val (tab (BITSv hold lb)); tab (BITSv hold lb) mod 65536]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAUS.f_inflate + 0x37c0))) Mb s6a_rom) R' HR Hfr Hms.
    all: try idx.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (idx; symexF_acc).
     
    all: try (rewrite here_bits_lo16; lia).
    all: try (lazymatch goal with |- Z.lxor (if 0 <? A then 1 else 0) _ <> 0 =>
                destruct (Z.ltb_spec 0 A); [| lia];
                destruct (Z.ltb_spec (BITSv hold lb * 2 ^ 2 + A) 1); [lia|]; cbn; discriminate end).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALEM" G end.
    exists R'.
    split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IALEM" T; fail end end|].
    split; [regv HR (16%bv : reg)|]. split; [regv HR (19%bv : reg)|].
    split; [regv HR (5%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (31%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    split; [regv HR (28%bv : reg)|]. split; [regv HR (11%bv : reg)|].
    split; [reg1 HR (17%bv : reg) A|]. split; [regv HR (7%bv : reg)|]. split; [regv HR (22%bv : reg)|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (20%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.
End FXG.
