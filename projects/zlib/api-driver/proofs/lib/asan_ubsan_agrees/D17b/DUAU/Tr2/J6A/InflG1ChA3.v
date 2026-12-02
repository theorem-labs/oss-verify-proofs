











From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAStr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1ChA2.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
  end. Local Ltac sh_sep_f := lazymatch goal with | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 => let bx := zbase x in let bb := zbase b in first [ match goal with Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n |- _ => let ba := zbase a in constr_eq ba bx; constr_eq ba bb; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub a n a n x b c Ha Ha); lia end | match goal with Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n, Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?b' ?m' |- _ => let ba := zbase a in constr_eq ba bx; let bb' := zbase b' in constr_eq bb' bb; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub a n b' m' x b c Ha Hb); lia end | sh_sep ] | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b => let bx := zbase x in let bb := zbase b in first [ match goal with Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n |- _ => let ba := zbase a in constr_eq ba bx; constr_eq ba bb; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub' a n a n x b c Ha Ha); lia end | match goal with Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a ?n, Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?b' ?m' |- _ => let ba := zbase a in constr_eq ba bx; let bb' := zbase b' in constr_eq bb' bb; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub' a n b' m' x b c Ha Hb); lia end | sh_sep ] end.
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by (first [ apply Z.add_assoc | (symmetry; apply Z.add_assoc) | lia ]) end; sh_sep_f.
Local Ltac fin := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc;
                  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

Definition ickL2_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA1.ick_L] [].
Definition ickP_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_D] [].

Section Cmp.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP nx hold have bits fu K left : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.

  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28).
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8).
  Hypothesis Hnx26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nx.
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hhv : 0 <= have < 2 ^ 32.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hfu : 0 <= fu < 2 ^ 32.
  Hypothesis HK : 0 <= K < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 672 <= ZP.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis C24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 28) 4 fu.
  Hypothesis C352 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 352) 8 (S + 40).
  Hypothesis C32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 40) 8 K.
  Hypothesis C224 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C496 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 496) 8 left.
  Hypothesis C504 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 488) 8 16209.
  Hypothesis WF : forall y : word, FA + 424 <= bv_unsigned y < FA + 432 -> M y <> None.
  Hypothesis WF2 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R8, R24, R32, R48; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R8, R24, R32, R48;
    pose proof AmS as AmS2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmZ2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).


  Definition ck_memOK (M0 : word -> option byte) : word -> option byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 nx)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 424)) (Z_to_le_bytes 8 left))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16207).

  Definition ck_memBAD (M0 : word -> option byte) : word -> option byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAStr.d_inflate__str_17))
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16209))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 nx))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 424)) (Z_to_le_bytes 8 left).

  Local Ltac ok_post HR Hfr :=
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (5%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (17%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.
  Local Ltac bad_post HR Hfr :=
    split; [rg HR (17%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (5%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.


  Lemma ick_c0 :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA2.ick_Z) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA1.ick_L) (ck_memOK M) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    pre. unfold ick_Z, ick_L, ck_memOK.

    symexF_open s6a_segs ickL2_C 40%nat [true]
      [RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (15, EVar 34%nat); (26, EVar 35%nat);
       (20, EVar 36%nat); (25, EVar 37%nat); (23, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 64);
       (38%nat, 2^64); (39%nat, 2^32); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^31);
       (44%nat, 2^60)]
      NoRegions [FA; S + 28; S + 8; nx; have; bits; hold; fu; S + 40; ZP + 48; K; left;
                 (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x28f0))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 12: first [ acc_fast | try symexF_acc ]. 11: first [ acc_fast | try symexF_acc ]. 10: first [ acc_fast | try symexF_acc ]. 9: first [ acc_fast | try symexF_acc ]. 8: first [ acc_fast | try symexF_acc ]. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    3: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 2: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 1: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKC0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKC0" T end; fail]|].
    ok_post HR Hfr.
  Qed.


  Lemma ick_cf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 fu mod 2 ^ 64 <> 0 -> hold = K ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA2.ick_K) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA1.ick_L) (ck_memOK M) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 12; 13; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    intros Fn ->. pre. unfold ick_K, ick_L, ck_memOK.

    symexF_open s6a_segs ickL2_C 60%nat [true; true; true; false; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat);
       RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (15, EVar 34%nat); (26, EVar 35%nat);
       (20, EVar 36%nat); (25, EVar 37%nat); (23, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 64);
       (38%nat, 2^64); (39%nat, 2^32); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^31);
       (44%nat, 2^60)]
      NoRegions [FA; S + 28; S + 8; nx; have; bits; K; fu; S + 40; ZP + 48; K; left;
                 (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x2878))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 18: first [ acc_fast | try symexF_acc ]. 17: first [ acc_fast | try symexF_acc ]. 16: first [ acc_fast | try symexF_acc ]. 15: first [ acc_fast | try symexF_acc ]. 14: first [ acc_fast | try symexF_acc ]. 13: first [ acc_fast | try symexF_acc ]. 12: first [ acc_fast | try symexF_acc ]. 11: first [ acc_fast | try symexF_acc ]. 10: first [ acc_fast | try symexF_acc ]. 9: first [ acc_fast | try symexF_acc ]. 8: first [ acc_fast | try symexF_acc ]. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    5: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 4: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 3: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 2: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 1: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCF" T end; fail]|].
    ok_post HR Hfr.
  Qed.


  Lemma ick_cz : fu = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ZSWAP32 hold = K ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA2.ick_K) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA1.ick_L) (ck_memOK M) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 12; 13; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    intros Fz HzK. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.zswap_exec hold) in HzK. pre. unfold ick_K, ick_L, ck_memOK.
    symexF_open s6a_segs ickL2_C 80%nat [true; false; true; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat);
       RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (15, EVar 34%nat); (26, EVar 35%nat);
       (20, EVar 36%nat); (25, EVar 37%nat); (23, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 64);
       (38%nat, 2^64); (39%nat, 2^32); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^31);
       (44%nat, 2^60)]
      NoRegions [FA; S + 28; S + 8; nx; have; bits; hold; fu; S + 40; ZP + 48; K; left;
                 (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x2878))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 18: first [ acc_fast | try symexF_acc ]. 17: first [ acc_fast | try symexF_acc ]. 16: first [ acc_fast | try symexF_acc ]. 15: first [ acc_fast | try symexF_acc ]. 14: first [ acc_fast | try symexF_acc ]. 13: first [ acc_fast | try symexF_acc ]. 12: first [ acc_fast | try symexF_acc ]. 11: first [ acc_fast | try symexF_acc ]. 10: first [ acc_fast | try symexF_acc ]. 9: first [ acc_fast | try symexF_acc ]. 8: first [ acc_fast | try symexF_acc ]. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    5: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 4: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 3: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 2: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 1: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end).
    all: try (rewrite HzK; first [reflexivity | lia]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCZ" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCZ" T end; fail]|].
    ok_post HR Hfr.
  Qed.


  Lemma ick_cfb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 fu mod 2 ^ 64 <> 0 -> hold <> K ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA2.ick_K) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_D) (ck_memBAD M) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 12; 13; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    intros Fn HnK. pre. unfold ick_K, ihd_D, ck_memBAD.


    symexF_open s6a_segs ickP_C 60%nat [true; true; true; true; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat);
       RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (15, EVar 34%nat); (26, EVar 35%nat);
       (20, EVar 36%nat); (25, EVar 37%nat); (23, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 64);
       (38%nat, 2^64); (39%nat, 2^32); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^31);
       (44%nat, 2^60)]
      NoRegions [FA; S + 28; S + 8; nx; have; bits; hold; fu; S + 40; ZP + 48; K; left;
                 (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x2878))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 20: first [ acc_fast | try symexF_acc ]. 19: first [ acc_fast | try symexF_acc ]. 18: first [ acc_fast | try symexF_acc ]. 17: first [ acc_fast | try symexF_acc ]. 16: first [ acc_fast | try symexF_acc ]. 15: first [ acc_fast | try symexF_acc ]. 14: first [ acc_fast | try symexF_acc ]. 13: first [ acc_fast | try symexF_acc ]. 12: first [ acc_fast | try symexF_acc ]. 11: first [ acc_fast | try symexF_acc ]. 10: first [ acc_fast | try symexF_acc ]. 9: first [ acc_fast | try symexF_acc ]. 8: first [ acc_fast | try symexF_acc ]. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 17: sfo_sok_r. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    5: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 4: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 3: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 2: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 1: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCFB" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCFB" T end; fail]|].
    bad_post HR Hfr.
  Qed.


  Lemma ick_czb : fu = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ZSWAP32 hold <> K ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1ChA2.ick_K) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_D) (ck_memBAD M) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 12; 13; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    intros Fz HzK. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.zswap_exec hold) in HzK. pre. unfold ick_K, ihd_D, ck_memBAD.
    symexF_open s6a_segs ickP_C 80%nat [true; false; true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat);
       RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (15, EVar 34%nat); (26, EVar 35%nat);
       (20, EVar 36%nat); (25, EVar 37%nat); (23, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 64);
       (38%nat, 2^64); (39%nat, 2^32); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^31);
       (44%nat, 2^60)]
      NoRegions [FA; S + 28; S + 8; nx; have; bits; hold; fu; S + 40; ZP + 48; K; left;
                 (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x2878))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 20: first [ acc_fast | try symexF_acc ]. 19: first [ acc_fast | try symexF_acc ]. 18: first [ acc_fast | try symexF_acc ]. 17: first [ acc_fast | try symexF_acc ]. 16: first [ acc_fast | try symexF_acc ]. 15: first [ acc_fast | try symexF_acc ]. 14: first [ acc_fast | try symexF_acc ]. 13: first [ acc_fast | try symexF_acc ]. 12: first [ acc_fast | try symexF_acc ]. 11: first [ acc_fast | try symexF_acc ]. 10: first [ acc_fast | try symexF_acc ]. 9: first [ acc_fast | try symexF_acc ]. 8: first [ acc_fast | try symexF_acc ]. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 17: sfo_sok_r. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    5: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 4: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 3: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 2: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end). 1: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => fin end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCZB" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCZB" T end; fail]|].
    bad_post HR Hfr.
  Qed.
End Cmp.
End FXG.
