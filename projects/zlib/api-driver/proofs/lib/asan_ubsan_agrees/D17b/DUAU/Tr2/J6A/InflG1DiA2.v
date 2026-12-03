













From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA1.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end. Local Ltac side_1 := lazymatch goal with | |- @ex _ _ => fail | |- _ => rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia end. Local Ltac side_2 := lazymatch goal with | |- @ex _ _ => fail | |- _ => rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia end. Local Ltac side_3 := lazymatch goal with | |- @ex _ _ => fail | |- _ => rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia end. Local Ltac side_4 := lazymatch goal with | |- @ex _ _ => fail | |- _ => rewrite ?Z.mod_small by lia end. Local Ltac side_5 := lazymatch goal with | |- @ex _ _ => fail | |- _ => first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia_hd) | lia_hd | sep_solve ] end.
Local Ltac side_5U := lazymatch goal with | |- @ex _ _ => fail | |- _ => first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd in *; lia) | side_5 ] end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.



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
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.

Local Ltac zbase e :=
  lazymatch e with
  | ?x + _ => zbase x
  | ?x - _ => zbase x
  | ?x / _ => zbase x
  | _ => e
  end.
Local Ltac clear_divs_except H :=
  repeat match goal with
         | H' : context [_ / 2 ^ 3] |- _ => tryif constr_eq H' H then fail else clear H'
         end.
Local Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?a, ?n) =>
      let ba := zbase a in
      match goal with
      | H : rng RNG ?lo ?len |- _ =>
          let bl := zbase lo in
          constr_eq ba bl;
          lazymatch a with
          | _ / 2 ^ 3 + _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia
                | clear_divs_except H; Z.div_mod_to_equations; lia]
          | _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia | clear_divs_except H; lia]
          end
      end
  end. Local Ltac acc_fast_sh := rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; acc_fast.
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
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.


Definition idc_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0xf68)).
Definition idc_RA : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0xfa4)).
Definition idcR_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_ret] [].
Definition idcT_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.ity_A] [].
Definition idcADL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_adler32] [].


Section ND.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S FK PUT left nx have hold bits tin inn : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.

  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Htin : 0 <= tin < 2 ^ 64.
  Hypothesis Hin : 0 <= inn < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 672 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C96 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 112) 8 (S + 24).
  Hypothesis C20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 24) 4 0.
  Hypothesis C368 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 24)).
  Hypothesis C280 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 312) 8 (ZP + 24).
  Hypothesis C448 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 464) 8 PUT.
  Hypothesis C312 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 280) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 32)).
  Hypothesis C496 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 496) 8 left.
  Hypothesis C336 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 304) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ZP).
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 536) 8 nx.
  Hypothesis C320 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 288) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 8)).
  Hypothesis C288 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 392) 8 (ZP + 8).
  Hypothesis C328 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 296) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)).
  Hypothesis C272 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 256) 8 (S + 96).
  Hypothesis C384 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 104)).
  Hypothesis C392 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (S + 104).
  Hypothesis CZ16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 16) 8 tin.
  Hypothesis Cin : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 344) 8 inn.
  Hypothesis C432 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 408) 8 FK.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 24) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 32) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 16) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh16;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176 (S + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh80;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 32) ltac:(lia)) as R32; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range ZP ltac:(lia)) as R0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 8) ltac:(lia)) as R8; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 96) ltac:(lia)) as R80;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 16) ltac:(lia)) as R16;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 104) ltac:(lia)) as R88;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 24) ltac:(lia)) as R20; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R20;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 16) ltac:(lia)) as R16d; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R16d;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, R32, R0, R8, R80, R88, R16, R20, R16d, H25;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(lia)) as A32Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as A0Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(lia)) as A8Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 16) AmZ AmZ ltac:(lia)) as A16Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 16) AmZ AmS ltac:(lia)) as A16S;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(lia)) as A80Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(lia)) as A88Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(lia)) as A88S;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 24) AmZ AmF ltac:(lia)) as K24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 32) AmZ AmF ltac:(lia)) as K32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 ZP AmZ AmF ltac:(lia)) as K0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 8) AmZ AmF ltac:(lia)) as K8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 16) AmZ AmF ltac:(lia)) as K16;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA 672 (S + 96) AmS AmF ltac:(lia)) as K80;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA 672 (S + 104) AmS AmF ltac:(lia)) as K88;
    pose proof AmS as AmS2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide A32Z; hide A0Z; hide A8Z; hide A16Z; hide A16S; hide A80Z; hide A88Z;
    hide A88S; hide K24; hide K32; hide K0; hide K8; hide K16; hide K80; hide K88;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_mem1, idc_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_ret.





  Lemma idc_nd :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idc_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_ret)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_mem1 M ZP S nx have PUT left hold bits) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 16))
                                (Z_to_le_bytes 8 (tin + (inn - have) mod 2 ^ 32)))
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 19; 20; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 24) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh24.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 32) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh32.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh8.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 16) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh16.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176 (S + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh80.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 24) ltac:(lia)) as R24.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 32) ltac:(lia)) as R32; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range ZP ltac:(lia)) as R0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 8) ltac:(lia)) as R8; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 96) ltac:(lia)) as R80.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 16) ltac:(lia)) as R16.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 104) ltac:(lia)) as R88.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 24) ltac:(lia)) as R20; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R20.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 16) ltac:(lia)) as R16d; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R16d.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, R32, R0, R8, R80, R88, R16, R20, R16d, H25.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(lia)) as A32Z.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as A0Z.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(lia)) as A8Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 16) AmZ AmZ ltac:(lia)) as A16Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 16) AmZ AmS ltac:(lia)) as A16S;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(lia)) as A80Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(lia)) as A88Z.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(lia)) as A88S;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 24) AmZ AmF ltac:(lia)) as K24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 32) AmZ AmF ltac:(lia)) as K32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 ZP AmZ AmF ltac:(lia)) as K0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 8) AmZ AmF ltac:(lia)) as K8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 16) AmZ AmF ltac:(lia)) as K16;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA 672 (S + 96) AmS AmF ltac:(lia)) as K80;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA 672 (S + 104) AmS AmF ltac:(lia)) as K88;
    pose proof AmS as AmS2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2.
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide A32Z; hide A0Z; hide A8Z; hide A16Z; hide A16S; hide A80Z; hide A88Z;
    hide A88S; hide K24; hide K32; hide K0; hide K8; hide K16; hide K80; hide K88;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_mem1, idc_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_ret.
    symexF_open s6a_segs idcR_C 100%nat [true; false; true; false; true; false; true; false; true]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0);
       RVal (EAdd (EVar 33%nat) (ELit 24)); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
       RVal (EVar 44%nat); RVal (ELit 0); RVal (EAdd (EVar 33%nat) (ELit 8)); RVal (EVar 45%nat); RVal (ELit 0);
       RVal (EVar 46%nat);
       RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 48%nat);
       RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EVar 51%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (5, EVar 34%nat); (17, EVar 35%nat); (23, EVar 36%nat);
       (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 2^60);
       (39%nat, 2^63); (40%nat, 2^60); (41%nat, 2^31); (42%nat, 2^60); (43%nat, 2^63); (44%nat, 2^60);
       (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60); (49%nat, 2^64); (50%nat, 2^31);
       (51%nat, 2^63)]
      NoRegions [FA; ZP; bits; have; hold; S + 24; shadow_of (ZP + 24); PUT; shadow_of (ZP + 32); left;
                 shadow_of ZP; nx; shadow_of (ZP + 8); shadow_of (S + 96); S + 96; shadow_of (S + 104); S + 104;
                 tin; inn; FK]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0xf68))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 38: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 37: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 36: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 35: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 34: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 33: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 32: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 31: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 30: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 29: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 28: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 27: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 26: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 25: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 24: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 23: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 22: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 21: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 20: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 19: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 18: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 17: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 16: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 15: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 14: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 13: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 12: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 11: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 10: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 9: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 8: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 7: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 6: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 5: sfo_sok_e. 24: sfo_sok_r. 23: sfo_sok_r. 22: sfo_sok_r. 21: sfo_sok_r. 20: sfo_sok_r. 19: sfo_sok_r. 18: sfo_sok_r. 17: sfo_sok_r. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 42: symex_auto. 41: symex_auto. 40: symex_auto. 39: symex_auto. 38: symex_auto. 37: symex_auto. 36: symex_auto. 35: symex_auto. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 49: symex_auto. 48: symex_auto. 47: symex_auto. 46: symex_auto. 45: symex_auto. 44: symex_auto. 43: symex_auto. 42: symex_auto. 41: symex_auto. 40: symex_auto. 39: symex_auto. 38: symex_auto. 37: symex_auto. 36: symex_auto. 35: symex_auto. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    all: try sh_rd. 15: try sh_sep. 14: try sh_sep. 13: try sh_sep. 12: try sh_sep. 11: try sh_sep. 10: try sh_sep. 9: try sh_sep. 8: try sh_sep. 7: try sh_sep. 6: try sh_sep. 5: try sh_sep. 4: try sh_sep. 3: try sh_sep. 2: try sh_sep. 1: try sh_sep. all: try sh1. 12: try side_1. 12: try side_2. 12: try side_3. 12: try side_4. 12: try side_5U. 11: try side_1. 11: try side_2. 11: try side_3. 11: try side_4. 11: try side_5U. 10: try side_1. 10: try side_2. 10: try side_3. 10: try side_4. 10: try side_5U. 9: try side_1. 9: try side_2. 9: try side_3. 9: try side_4. 9: try side_5U. 8: try side_1. 8: try side_2. 8: try side_3. 8: try side_4. 8: try side_5U. 7: try side_1. 7: try side_2. 7: try side_3. 7: try side_4. 7: try side_5U. 6: try side_1. 6: try side_2. 6: try side_3. 6: try side_4. 6: try side_5U. 5: try side_1. 5: try side_2. 5: try side_3. 5: try side_4. 5: try side_5U. 4: try side_1. 4: try side_2. 4: try side_3. 4: try side_4. 4: try side_5U. 3: try side_1. 3: try side_2. 3: try side_3. 3: try side_4. 3: try side_5U. 2: try side_1. 2: try side_2. 2: try side_3. 2: try side_4. 2: try side_5U. 1: try side_1. 1: try side_2. 1: try side_3. 1: try side_4. 1: try side_5U. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: try (lazymatch goal with |- _ \/ _ => unfold lhd in *; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDCND" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IDCND" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End ND.


Section HD.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S bits have : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C96 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 112) 8 (S + 24).
  Hypothesis C20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 24) 4 1.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.


  Lemma idc_hd :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idc_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_adler32) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idc_RA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 19; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 24) ltac:(lia)) as R20; rewrite shadow_of_div in R20; unfold SHB in R20.
    unfold idc_A, idc_RA.
    symexF s6a_segs idcADL_C 40%nat [true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 1)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (5, EVar 34%nat); (17, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 2^31)]
      NoRegions [FA; S + 24; bits; have] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0xf68))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDCHD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IDCHD" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End HD.


Section After.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FK bits have : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.

  Hypothesis H27 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 672 <= ZP.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 352) 8 (S + 40).
  Hypothesis C328 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 (ZP + 96).
  Hypothesis C432 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 408) 8 FK.
  Hypothesis C424 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 480) 8 (S + 8).
  Hypothesis C448 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 488) 8 16209.
  Hypothesis WS : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M y <> None.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.



  Lemma idc_after :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idc_RA) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.ity_A)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)) (Z_to_le_bytes 8 1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 96)) (Z_to_le_bytes 8 1))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16191)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 5; 10; 11; 12; 13; 15; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32.
    pose proof (ia_shadow_of_range (ZP + 96) ltac:(lia)) as R96.
    rewrite shadow_of_div in R8, R32, R96; unfold SHB in R8, R32, R96.
    unfold idc_RA, ity_A.


    symexF_open s6a_segs idcT_C 60%nat [true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat);
       RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, ELit 1); (19, EVar 38%nat); (20, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^63); (36%nat, 2^48); (37%nat, 2^60);
       (38%nat, 2^31); (39%nat, 64)]
      NoRegions [FA; S + 40; ZP + 96; FK; S + 8; (S + 8) / 2 ^ 3 + 2147450880; have; bits] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrAU.f_inflate + 0xfa4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 17: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 16: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 15: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 14: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 13: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 12: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 11: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 10: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 9: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 8: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 7: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 6: first [ acc_fast | acc_fast_sh | try symexF_acc ]. 5: sfo_sok_e. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    all: try sh_rd. all: try sh_sep. all: try sh1. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDCAF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IDCAF" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (17%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (5%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End After.
End FXG.
