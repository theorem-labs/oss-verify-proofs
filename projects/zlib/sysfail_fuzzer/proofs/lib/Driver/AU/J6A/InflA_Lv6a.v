(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflA_Lv6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/Infl6B.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.


Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.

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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].

Definition lv6_E : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x59fc)).
Definition lv6E_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [lv6_E] [].
Definition lv6S_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_S] [].

Section Lv6u.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FK have v : Z).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA.
  Hypothesis H10 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw v.
   
  Hypothesis H21 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hfk : 0 <= FK < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hv : 0 <= v < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_SLOTS <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis AmS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C408 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 408) 8 FK.
  Hypothesis C480 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 480) 8 (S + 8).
  Hypothesis C488 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 488) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD.
  Hypothesis C504 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)).
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis Rs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ia_lv6_fail : v <> 0 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw lv6_E) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD + 1))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
       
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-4) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H9 H10 H21 HFA HS Hfk Hhv Hv DSF AmF AmS ZS C408 C480 C488 C504 WS Rf Rs Rsh.
    intros V0.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold lv5_RU, lv6_E. symex_pc_lit.
    symexF_open s6a_segs lv6E_C 20%nat [false; false]
      [RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (21, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^31); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^48);
       (38%nat, 2^15)]
      NoRegions [FA; v; have; shadow_of (S + 8); FK; S + 8; BAD]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflate + 0x5968))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV6F" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6F" T end; fail]|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

  Lemma ia_lv6_ok : v = 0 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_S) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 17]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H9 H10 H21 HFA HS Hfk Hhv Hv DSF AmF AmS ZS C408 C480 C488 C504 WS Rf Rs Rsh.
    intros V0.
    unfold lv5_RU, lv5_S. symex_pc_lit.
    symexF s6a_segs lv6S_C 20%nat [true]
      [RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (21, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^31); (36%nat, 2^63)]
      NoRegions [FA; v; have; 0; FK]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflate + 0x5968))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV6O" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6O" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv6u.

 
Lemma sel_flush4A : forall f, 0 <= f <= 6 -> ((f + -4) mod 2 ^ 64 <? 1) = (f =? 4).
Proof using.
  intros f Hf. change (2 ^ 64) with 18446744073709551616.
  destruct (Z.eqb_spec f 4) as [->|NE]; [reflexivity|]. apply Z.ltb_ge. Z.to_euclidean_division_equations. lia.
Qed.
Lemma sel_inoutA : forall a b c d, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) = ((a =? b) && (c =? d)).
Proof using.
  intros a b c d Ha Hb Hc Hd.
  assert (X1 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  assert (X2 : 0 <= Z.lxor c d) by (apply Z.lxor_nonneg; lia).
  assert (X3 : 0 <= Z.lor (Z.lxor a b) (Z.lxor c d)) by (apply Z.lor_nonneg; lia).
  destruct (Z.eqb_spec a b) as [E1|E1]; destruct (Z.eqb_spec c d) as [E2|E2]; cbn [andb].
  - subst b d. rewrite !Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor c d <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
Qed.
Lemma ret01A : forall x, 0 <= x -> (x <? 1) = (x =? 0).
Proof using. intros x H. destruct (Z.eqb_spec x 0) as [->|NE]; [reflexivity | apply Z.ltb_ge; lia]. Qed.
Lemma sel01A : forall a b c : bool,
  (Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) <> 0) <-> ((b || a) && c = true).
Proof using. intros [|] [|] [|]; cbv; split; intros H; try reflexivity; try discriminate; exfalso; apply H; reflexivity. Qed.
Lemma sel01fA : forall a b c : bool,
  ((b || a) && c = false) -> Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) = 0.
Proof using. intros [|] [|] [|]; cbv; intros H; try reflexivity; discriminate. Qed.

Section Lv6r.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA inn have left out flush retu : Z).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA.
  

  Hypothesis H17 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw have.
  Hypothesis H19 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush.
  Hypothesis H26 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw retu.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Ho : 0 <= out < 2 ^ 31.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hin : 0 <= inn < 2 ^ 31.
  Hypothesis Hf : 0 <= flush <= 6.
  Hypothesis Hr : 0 <= retu < 2 ^ 64.
  Hypothesis C344 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 344) 8 inn.
  Hypothesis C424 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 424) 8 out.
  Hypothesis C496 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 496) 8 left.
  Hypothesis Rf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_SLOTS.

  Definition bufc : bool := (((inn =? have) && (out =? left)) || (flush =? 4)) && (retu =? 0).

  Lemma ia_lv6_buf : bufc = true ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_S) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw lv6_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-5) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H9 H17 H19 H26 HFA Hl Ho Hhv Hin Hf Hr C344 C424 C496 Rf.
    intros B. unfold bufc in B. unfold lv5_S, lv6_E. symex_pc_lit.
    symexF s6a_segs lv6E_C 20%nat [false]
      [RVal (EVar 34%nat); RVal (EVar 33%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (17, EVar 35%nat); (26, EVar 36%nat); (19, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^31);
       (38%nat, 2^31)]
      NoRegions [FA; out; left; have; retu; inn; flush]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflate + 0x59c4))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try (lazymatch goal with |- Z.land _ _ <> 0 =>
                rewrite sel_flush4A by lia; rewrite sel_inoutA by lia; rewrite ret01A by lia; apply sel01A; exact B
              end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV6B" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6B" T end; fail]|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

  Lemma ia_lv6_keep : bufc = false ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_S) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw lv6_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H9 H17 H19 H26 HFA Hl Ho Hhv Hin Hf Hr C344 C424 C496 Rf.
    intros B. unfold bufc in B. unfold lv5_S, lv6_E. symex_pc_lit.
    symexF s6a_segs lv6E_C 20%nat [true]
      [RVal (EVar 34%nat); RVal (EVar 33%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (17, EVar 35%nat); (26, EVar 36%nat); (19, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^31);
       (38%nat, 2^31)]
      NoRegions [FA; out; left; have; retu; inn; flush]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflate + 0x59c4))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try (lazymatch goal with |- Z.land _ _ = 0 =>
                rewrite sel_flush4A by lia; rewrite sel_inoutA by lia; rewrite ret01A by lia; apply sel01fA; exact B
              end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV6K" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6K" T end; fail]|].
    fr_done Hfr.
  Qed.
End Lv6r.
End FXG.
