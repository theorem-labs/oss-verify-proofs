













From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAStr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA1.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].

Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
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
Local Ltac store_fast :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    first
      [ match goal with
        | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; clear - Hx; lia
        end
      | match goal with
        | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
        | W : _ |- _ => apply W; lia
        end ] ].
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); first [ solve [ store_fast ] | symex_auto ].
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
                [exact H | reflexivity | first [ (clear - H; lia) | (clear_divs_except H; lia) ]
                | first [ (clear - H; Z.div_mod_to_equations; lia) | (clear_divs_except H; Z.div_mod_to_equations; lia) ]]
          | _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | first [ (clear - H; lia) | (clear_divs_except H; lia) ] | first [ (clear - H; lia) | (clear_divs_except H; lia) ]]
          end
      end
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

Section W.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S ZP x hold bits have retu fl CSP FK : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8).
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hhv : 0 <= have < 2 ^ 64.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis Hfl : 0 <= fl <= 6.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 544 <= ZP.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.

  Hypothesis C360 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 360) 8 S.
  Hypothesis C504 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 16209.
  Hypothesis C480 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 480) 8 (S + 8).
  Hypothesis C408 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 408) 8 FK.
  Hypothesis C368 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 368) 8 fl.
  Hypothesis C264 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 264) 8 retu.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 24)).
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis HC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + 16 <= CSP.
  Hypothesis HC2 : CSP <= 2 ^ 47.
  Hypothesis DCS : CSP <= S \/ S + 7176 <= CSP - 16.
  Hypothesis DCF : CSP <= FA \/ FA + 544 <= CSP - 16.
  Hypothesis HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb.
  Hypothesis OS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S.
  Hypothesis OF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= FA.
  Hypothesis WC : forall y : word, CSP - 8 <= bv_unsigned y < CSP -> Mb y <> None.
  Hypothesis WF : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis FpC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (CSP - 16) 16.
  Hypothesis FpI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb HSB) as (Hgot & Hvar);
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address) in Hgot;
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address) 8 2147450880) in Hvar;
    pose proof HC as HC'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in HC';

    assert (HS8 : S mod 2 ^ 3 = 0) by (clear - HSa; Z.div_mod_to_equations; lia);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 12) ltac:(lia)) as R12;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 120) ltac:(lia)) as R104;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 128) ltac:(lia)) as R112;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 136) ltac:(lia)) as R120;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 140) ltac:(lia)) as R124;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R24, R8, R12, R104, R112, R120, R124;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, R8, R12, R104, R112, R120, R124;
    pose proof AmS as AmS2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmF2;
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D12 : 0 <= (S + 12) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D120 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D128 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D136 : 0 <= (S + 136) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D140 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C504' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C504);
    assert (C416' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C416).

  Local Ltac g5 := first [reflexivity | (f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia)
                         | match goal with |- ?G => idtac "G5" G end; fail].
  Local Ltac g23 := first [reflexivity | (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small by lia; reflexivity)
                          | match goal with |- ?G => idtac "G23" G end; fail].
  Local Ltac gid := first [reflexivity | (f_equal; lia) | match goal with |- ?G => idtac "GID" G end; fail].


  Lemma itd_fxt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 12) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 12) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP ->
    3 <= bits -> hold mod 2 ^ 3 / 2 ^ 1 = 1 -> fl = 6 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.itd_J) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CSP - 8)) (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.itd_FXR))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 120)) (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_LENFIX)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 136)) (Z_to_le_bytes 4 9))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_DISTFIX)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 140)) (Z_to_le_bytes 4 5))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16199))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw retu
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 5; 10; 11; 12; 13; 14; 15; 17; 20; 22; 23; 26]%bv = false ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    pose proof HZa as HZa_pin; clear HZa_pin.
    intros H11 H10 H2 B3 Ht F6.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb HSB) as (Hgot & Hvar).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address) in Hgot.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address) 8 2147450880) in Hvar.
    pose proof HC as HC'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in HC'.

    assert (HS8 : S mod 2 ^ 3 = 0) by (clear - HSa; Z.div_mod_to_equations; lia_nd).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 24) ltac:(lia_nd)) as R24.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 8) ltac:(lia_nd)) as R8.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 12) ltac:(lia_nd)) as R12.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 120) ltac:(lia_nd)) as R104.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 128) ltac:(lia_nd)) as R112.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 136) ltac:(lia_nd)) as R120.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 140) ltac:(lia_nd)) as R124.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R24, R8, R12, R104, R112, R120, R124.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, R8, R12, R104, R112, R120, R124.
    pose proof AmS as AmS2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2.
    pose proof AmZ as AmZ2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmZ2.
    pose proof AmF as AmF2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmF2.
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia_nd | apply Z.div_lt_upper_bound; lia_nd]).
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia_nd | apply Z.div_lt_upper_bound; lia_nd]).
    assert (D12 : 0 <= (S + 12) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia_nd | apply Z.div_lt_upper_bound; lia_nd]).
    assert (D120 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia_nd | apply Z.div_lt_upper_bound; lia_nd]).
    assert (D128 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia_nd | apply Z.div_lt_upper_bound; lia_nd]).
    assert (D136 : 0 <= (S + 136) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia_nd | apply Z.div_lt_upper_bound; lia_nd]).
    assert (D140 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia_nd | apply Z.div_lt_upper_bound; lia_nd]).
    assert (C504' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C504).
    assert (C416' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C416).
    unfold itd_J, pca_leave, itd_FXR.


    symexF_open s6a_segs ityL_C 160%nat [true; false; true; false; false; false; false; false; false; true; false; true]
      [RVal (ELit 0); RVal (EVar 33%nat);
       RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880);
       RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 39%nat); RVal (EVar 42%nat);
       RVal (EVar 43%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (19, EVar 34%nat); (5, EVar 35%nat); (23, EVar 36%nat);
       (17, EVar 37%nat); (15, EVar 39%nat); (11, EVar 40%nat); (10, EVar 41%nat); (2, EVar 44%nat)]
      [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^63); (43%nat, 7); (44%nat, 2^48); (45%nat, 2^64);
       (46%nat, 2^60)]
      NoRegions [FA; S; x; bits; hold; have; (S + 8) / 2 ^ 3 + 2147450880; S + 8; (S + 12) / 2 ^ 3 + 2147450880;
                 S + 12; FK; fl; CSP; retu; (ZP + 24) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x10cc))) Mb s6a_rom) R' HR Hfr Hms.
    6: first [ abstract (sfo_acc_e) | sfo_acc_e ]. 31: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 30: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 29: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 28: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 27: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 26: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 25: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 24: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 23: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 22: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 21: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 20: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 19: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 18: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 17: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 16: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 15: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 14: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 13: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 12: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 11: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 10: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 9: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 8: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 7: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 6: first [ abstract (first [ acc_fast | try symexF_acc ]) | first [ acc_fast | try symexF_acc ] ]. 5: first [ abstract (sfo_sok_e) | sfo_sok_e ]. 25: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 24: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 23: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 22: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 21: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 20: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 19: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 18: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 17: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 16: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 15: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 14: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 13: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 12: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 11: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 10: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 9: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 8: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 7: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 6: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 5: first [ abstract (sfo_sok_r) | sfo_sok_r ]. 4: first [ abstract (sfo_fb) | sfo_fb ]. 3: first [ abstract (sfo_vb_e) | sfo_vb_e ]. 32: first [ abstract (symex_auto) | symex_auto ]. 31: first [ abstract (symex_auto) | symex_auto ]. 30: first [ abstract (symex_auto) | symex_auto ]. 29: first [ abstract (symex_auto) | symex_auto ]. 28: first [ abstract (symex_auto) | symex_auto ]. 27: first [ abstract (symex_auto) | symex_auto ]. 26: first [ abstract (symex_auto) | symex_auto ]. 25: first [ abstract (symex_auto) | symex_auto ]. 24: first [ abstract (symex_auto) | symex_auto ]. 23: first [ abstract (symex_auto) | symex_auto ]. 22: first [ abstract (symex_auto) | symex_auto ]. 21: first [ abstract (symex_auto) | symex_auto ]. 20: first [ abstract (symex_auto) | symex_auto ]. 19: first [ abstract (symex_auto) | symex_auto ]. 18: first [ abstract (symex_auto) | symex_auto ]. 17: first [ abstract (symex_auto) | symex_auto ]. 16: first [ abstract (symex_auto) | symex_auto ]. 15: first [ abstract (symex_auto) | symex_auto ]. 14: first [ abstract (symex_auto) | symex_auto ]. 13: first [ abstract (symex_auto) | symex_auto ]. 12: first [ abstract (symex_auto) | symex_auto ]. 11: first [ abstract (symex_auto) | symex_auto ]. 10: first [ abstract (symex_auto) | symex_auto ]. 9: first [ abstract (symex_auto) | symex_auto ]. 8: first [ abstract (symex_auto) | symex_auto ]. 7: first [ abstract (symex_auto) | symex_auto ]. 6: first [ abstract (symex_auto) | symex_auto ]. 5: first [ abstract (symex_auto) | symex_auto ]. 4: first [ abstract (symex_auto) | symex_auto ]. 3: first [ abstract (symex_auto) | symex_auto ]. 2: first [ abstract (sfo_pins) | sfo_pins ]. 1: first [ abstract (sfo_sc_e) | sfo_sc_e ]. 55: first [ abstract (symex_auto) | symex_auto ]. 54: first [ abstract (symex_auto) | symex_auto ]. 53: first [ abstract (symex_auto) | symex_auto ]. 52: first [ abstract (symex_auto) | symex_auto ]. 51: first [ abstract (symex_auto) | symex_auto ]. 50: first [ abstract (symex_auto) | symex_auto ]. 49: first [ abstract (symex_auto) | symex_auto ]. 48: first [ abstract (symex_auto) | symex_auto ]. 47: first [ abstract (symex_auto) | symex_auto ]. 46: first [ abstract (symex_auto) | symex_auto ]. 45: first [ abstract (symex_auto) | symex_auto ]. 44: first [ abstract (symex_auto) | symex_auto ]. 43: first [ abstract (symex_auto) | symex_auto ]. 42: first [ abstract (symex_auto) | symex_auto ]. 41: first [ abstract (symex_auto) | symex_auto ]. 40: first [ abstract (symex_auto) | symex_auto ]. 39: first [ abstract (symex_auto) | symex_auto ]. 38: first [ abstract (symex_auto) | symex_auto ]. 37: first [ abstract (symex_auto) | symex_auto ]. 36: first [ abstract (symex_auto) | symex_auto ]. 35: first [ abstract (symex_auto) | symex_auto ]. 34: first [ abstract (symex_auto) | symex_auto ]. 33: first [ abstract (symex_auto) | symex_auto ]. 32: first [ abstract (symex_auto) | symex_auto ]. 31: first [ abstract (symex_auto) | symex_auto ]. 30: first [ abstract (symex_auto) | symex_auto ]. 29: first [ abstract (symex_auto) | symex_auto ]. 28: first [ abstract (symex_auto) | symex_auto ]. 27: first [ abstract (symex_auto) | symex_auto ]. 26: first [ abstract (symex_auto) | symex_auto ]. 25: first [ abstract (symex_auto) | symex_auto ]. 24: first [ abstract (symex_auto) | symex_auto ]. 23: first [ abstract (symex_auto) | symex_auto ]. 22: first [ abstract (symex_auto) | symex_auto ]. 21: first [ abstract (symex_auto) | symex_auto ]. 20: first [ abstract (symex_auto) | symex_auto ]. 19: first [ abstract (symex_auto) | symex_auto ]. 18: first [ abstract (symex_auto) | symex_auto ]. 17: first [ abstract (symex_auto) | symex_auto ]. 16: first [ abstract (symex_auto) | symex_auto ]. 15: first [ abstract (symex_auto) | symex_auto ]. 14: first [ abstract (symex_auto) | symex_auto ]. 13: first [ abstract (symex_auto) | symex_auto ]. 12: first [ abstract (symex_auto) | symex_auto ]. 11: first [ abstract (symex_auto) | symex_auto ]. 10: first [ abstract (symex_auto) | symex_auto ]. 9: first [ abstract (symex_auto) | symex_auto ]. 8: first [ abstract (symex_auto) | symex_auto ]. 7: first [ abstract (symex_auto) | symex_auto ]. 6: first [ abstract (symex_auto) | symex_auto ]. 5: first [ abstract (symex_auto) | symex_auto ]. 4: first [ abstract (symex_auto) | symex_auto ]. 3: first [ abstract (symex_auto) | symex_auto ]. 2: first [ abstract (symex_auto) | symex_auto ]. 1: first [ abstract (symex_auto) | symex_auto ].
    8: try sh_rd. 7: try sh_rd. 6: try sh_rd. 5: try sh_rd. 4: try sh_rd. 3: try sh_rd. 2: try sh_rd. 1: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDFXT" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDFXT" T end; fail]|].
    split; [rg HR (5%bv : reg) ltac:(g5)|].
    split; [rg HR (23%bv : reg) ltac:(g23)|].
    split; [rg HR (17%bv : reg) ltac:(gid)|].
    split; [rg HR (26%bv : reg) ltac:(gid)|].
    split; [rg HR (1%bv : reg) ltac:(gid)|].
    split; [rg HR (15%bv : reg) ltac:(gid)|].
    split; [rg HR (2%bv : reg) ltac:(gid)|].
    fr_done Hfr.
  Qed.

End W.
End FXG.
