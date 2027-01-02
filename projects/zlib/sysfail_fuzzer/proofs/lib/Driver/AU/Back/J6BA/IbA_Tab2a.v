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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
Local Ltac has_dn P :=
  lazymatch P with
  | _ \/ _ => idtac
  | ~ _ => idtac
  | ?A /\ ?B => first [ has_dn A | has_dn B ]
  end.
Local Ltac dhide := repeat match goal with H : ?P |- _ => has_dn P; change (id P) in H end.
Local Ltac dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac dstg tac :=
  first [ solve [ tac ]
        | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
        | solve [ dshow; tac ] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac acc_div_orig :=
  lazymatch goal with
  | |- acc_in ?RNG (_, ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  end.
Local Ltac acc_div_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + _), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          lazymatch X with context [P] => idtac end;
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia
            | first [ solve [ prune_rel_ug; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ] ]
      end
  end.
Local Ltac symexF_acc_div ::= first [ acc_div_fast | acc_div_orig ].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div; symexF_acc_div
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in ?RNG (_, ?n) =>
              match goal with
              | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in ?RNG (_, ?n) =>
              match goal with
              | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Definition tab_O : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x63c)).
Definition itO_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [tab_O] [].
Definition itD_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp] [].
Definition tab_msg_cnt : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_infback____str__3.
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
Local Ltac sfo_sc_o := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins_o := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb_o := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb_o := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_o := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_acc_o := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac dU1 tac :=
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ => idtac
  | |- acc_in _ _ => dstg ltac:(first [ solve [ symexF_acc ] | solve [ tac ] ])
  | |- _ => dstg ltac:(first [ solve [ symex_auto ]
                            | solve [ try (split; [lia|]); try (split; [lia|]); symex_auto ]
                            | solve [ intros; symex_cbn; solve [ auto | split; auto | lia ] ]
                            | solve [ tac ] ])
  end.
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
Section Cnt.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA.
  Hypothesis H24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB.
  Hypothesis H26 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold.
  Hypothesis H18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 14 <= bits < 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176.
  Variable FN : Z.
  Hypothesis AmF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis Zs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C232 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 232) 8 (S + 148).
  Hypothesis C192 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 192) 8 (S + 152).
  Hypothesis C416 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 416) 8 (S + 156).
  Hypothesis C400 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 400) 8 (S + 144).
  Hypothesis WF88 : forall x : word, FA + 88 <= bv_unsigned x < FA + 96 -> M x <> None.
  Hypothesis WF56 : forall x : word, FA + 56 <= bv_unsigned x < FA + 64 -> M x <> None.
  Hypothesis WS : forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 504.
  Hypothesis FpS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in H24;
    pose proof (Z.land_ones hold 5 ltac:(lia)) as L31; change (Z.ones 5) with 31 in L31;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.shadow_of_range (S + 144) ltac:(lia)) as R128; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.shadow_of_range (S + 148) ltac:(lia)) as R132;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.shadow_of_range (S + 152) ltac:(lia)) as R136; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.shadow_of_range (S + 156) ltac:(lia)) as R140;
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowSym.shadow_of_div in R128, R132, R136, R140; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in R128, R132, R136, R140;
    assert (N0 : 0 <= hold mod 2 ^ 14 / 2 ^ 10) by (apply Z.div_pos; [apply Z.mod_pos_bound|]; lia).
  Local Ltac swW1 := dU1 ltac:(try sh_rd; try sh_sep; try side).
  Lemma tab_cnt_ok : hold mod 2 ^ 5 <= 29 -> hold mod 2 ^ 10 / 2 ^ 5 < 30 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Tab1a.tab_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw tab_O)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 88)) (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880)))
                                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 56)) (Z_to_le_bytes 8 ((S + 152) / 2 ^ 3 + 2147450880)))
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 0)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold / 2 ^ 14) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits - 14)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 144) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_ORDER
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [6; 10; 11; 12; 13; 14; 15; 18; 20; 21; 25; 27]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H9 H24 H26 H18 HFA HFAa HS HSa Hh Hb DS AmS AmF HFN Zs C232 C192 C416 C400 WF88 WF56 WS FpF FpS FpSs.
    intros Hn Hd. pre. unfold tab_E, tab_O.
    dhide. symexF_open s6a_segs itO_C 60%nat [true; true; true; false; false; true; true; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 33%nat);
       RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 34%nat); (21, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48)]
      NoRegions [FA; S + 144; hold; bits; S + 148; S + 152; S + 156] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x56c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CNT" G end.
    dshow. exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CNT" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G25-CNT" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G20-CNT" G end; fail]|].
    split; [symex_reg HR (6%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G6-CNT" G end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G27-CNT" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G18-CNT" G end; fail]|].
    fr_done Hfr.
  Qed.
  Local Ltac swW2 := dU1 ltac:(try sh_rd; try sh_sep; try side).
  Local Ltac swW3 := dU1 ltac:(try sh_rd; try sh_sep; try side).
  Lemma tab_cnt_bad : forall ZP,
    29 < hold mod 2 ^ 5 \/ (hold mod 2 ^ 5 <= 29 /\ 30 <= hold mod 2 ^ 10 / 2 ^ 5) ->
    0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + FN <= ZP) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ZP 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 208) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 48)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 48)) 1 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 200) 8 (ZP + 48) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8)) 1 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 280) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ZP 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Tab1a.tab_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 88)) (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880)))
                                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + 56)) (Z_to_le_bytes 8 ((S + 152) / 2 ^ 3 + 2147450880)))
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_cnt))
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold / 2 ^ 14) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits - 14)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 15; 20; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H9 H24 H26 H18 HFA HFAa HS HSa Hh Hb DS AmS AmF HFN Zs C232 C192 C416 C400 WF88 WF56 WS FpF FpS FpSs.
    intros ZP Hbad HZ HZa DZS DZF AmZ C208 ShZ C200 C384 Sh8 C392 Cbad WZ W8 FpZ FpZs.
    pre. unfold tab_E, pcb_disp, tab_msg_cnt.
    unfold BAD in Cbad |- *.
    pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ. pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
    unfold SHB in RZ, R8.
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS.
    pose proof (LayoutA.shadow_apart_or ZP 112 FA FN (ZP + 48) AmZ AmF ltac:(lia)) as AZF.
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ.
    pose proof (LayoutA.shadow_apart_or S 7176 FA FN (S + 8) AmS AmF ltac:(lia)) as ASF.
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS.
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZZ.
    destruct Hbad as [Hn | (Hn & Hd)].
    - dhide. symexF_open s6a_segs itD_C 90%nat [true; true; true; true; true; true]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 33%nat);
       RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 16209)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^48)]
        NoRegions [FA; S + 144; hold; bits; S + 148; S + 152; S + 156; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8);
                   S + 8] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x56c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
      1: swW2.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BAD1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G25-BAD1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - dhide. symexF_open s6a_segs itD_C 90%nat [true; true; true; false; true; true; true]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 33%nat);
       RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 16209)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^48)]
        NoRegions [FA; S + 144; hold; bits; S + 148; S + 152; S + 156; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8);
                   S + 8] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x56c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3. 1: swW3.
      1: swW3. 1: swW3.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD2" G end.
      dshow. exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-BAD2" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G25-BAD2" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
End Cnt.
End FXG.
