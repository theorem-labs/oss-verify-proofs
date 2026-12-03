From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* speed cut (open-assert split): symexF_open = E1.SymEx2F.symexF word for word with its six
   side-condition asserts left open as goals 1-6 (as the placed D17b.DUAU.Tr2.D6A.CompressBlk6a_2 has it); ob_sc ..
   ob_acc = symexF's six branch closers word for word, one sentence each, last goal first. Proof only. *)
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
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac ob_acc_pre :=
  unfold accs_ok;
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
              eapply (rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia
                | clear_divs_except H; Z.div_mod_to_equations; lia]
          | _ =>
              eapply (rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia | clear_divs_except H; lia]
          end
      end
  end.
Local Ltac ob_acc_one := first [ acc_fast | try symexF_acc ].
Local Ltac ob_rg_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_rg_one :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_vb_pre :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_vb_one := symex_auto.
Local Ltac ob_sc_pre :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := symex_cbn; symex_auto.
Local Ltac ob_acc_cnt tg := ob_acc_pre; idtac "CNT6" tg; ob_acc_one.
Local Ltac ob_rg_cnt tg := ob_rg_pre; idtac "CNT5" tg; ob_rg_one.
Local Ltac ob_vb_cnt tg := ob_vb_pre; idtac "CNT3" tg; ob_vb_one.
Local Ltac ob_sc_cnt tg := ob_sc_pre; idtac "CNT1" tg; ob_sc_one.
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
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition inm_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2d28)).
Definition inm_H : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x300c)).
Definition inm_J : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2fa8)).
Definition inm_RC : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2f88)).
Definition inm_V : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x5640)).
Definition inmH_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [inm_H] [].
Definition inmJ_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [inm_J] [].
Definition inmL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzNamA1.inm_L] [].
Definition inmV_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [inm_V] [].
Definition inmK_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32] [].

(** ~x as an unsigned word *)
Lemma inm_lnot : forall x, 0 <= x < 2 ^ 64 -> Z.lxor x (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - x.
Proof.
  intros x Hx. rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp.
  replace (- x - 1) with ((2 ^ 64 - 1 - x) + (-1) * 2 ^ 64) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Section Arm.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S ZP fb : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hfb : 0 <= fb < 256.
  Hypothesis DS : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.
  Hypothesis C448 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 448) 8 (S + 28).
  Hypothesis C25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 29) 1 fb.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 108) ltac:(lia)) as R92;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 24) ltac:(lia)) as RZ24;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R8, R24, R48, R92, RZ24; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R8, R24, R48, R92, RZ24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA 672 (S + 8) AmS AmF
                  ltac:(lia)) as SAF8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS
                  ltac:(lia)) as SAS8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 24) AmZ AmF
                  ltac:(lia)) as SAZ;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in SAF8, SAS8, SAZ;
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  Local Ltac prefl :=
    pre; assert (C25' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 28 + 1) 1 fb) by (replace (S + 28 + 1) with (S + 29) by lia; exact C25).

  (** FNAME clear, head NULL: s9 := next (frame 536), NAME's tail: length := 0, mode := COMMENT, next back, to COMMENT's
      code *)
  Lemma inm_skip0 : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) -> 0 <= x < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 16209 ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None) ->
    (forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None) -> Z.land fb 8 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_H) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16187))
                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros x H29 H15 Hx C528 C48 C536 C512 C520 C504 C488 WS8 WS92 W536 FL0. prefl. unfold inm_A, inm_H.
    symexF_open s6a_segs inmH_C 40%nat [true; false; true; true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 38%nat); RVal (ELit 0);
       RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 35%nat); (15, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^60);
       (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48)]
      NoRegions [FA; S + 28; fb; (S + 56) / 2 ^ 3; S + 56; S + 8; (S + 8) / 2 ^ 3 + 2147450880; x; (S + 108) / 2 ^ 3;
                 S + 108] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2d28))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 21: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: ob_rg_pre. 16: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: ob_fb. 3: ob_vb_pre. 22: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 21: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: ob_pins. 1: ob_sc_pre. 21: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 1: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SK0" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (13%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    split; [rg HR (25%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** FNAME clear, head H: head->name := NULL (head 8-aligned: UBSan's check), s9 := next, a5 := S + 8 (frame 480),
      NAME's tail, to COMMENT's code *)
  Lemma inm_skiph : forall H x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) -> 0 <= x < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) ->
    0 < H -> H mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng H 80 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb H 80 -> H + 80 <= FA \/ FA + 672 <= H -> H + 80 <= S \/ S + 7176 <= H ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 480) 8 (S + 8) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 16209 ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None) ->
    (forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None) ->
    (forall y : word, H + 40 <= bv_unsigned y < H + 48 -> Mb y <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG H 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (H / 2 ^ 3 + 2147450880) 10 -> Z.land fb 8 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_H) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + 40)) (Z_to_le_bytes 8 0))
                                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16187))
                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 15; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H x H29 H15 Hx C528 HH0 HHa AmH ZH DHF DHS C48 C536 C480 C512 C520 C504 C488 WS8 WS92 W536 WH RH RHs FL0.
    prefl. unfold inm_A, inm_H.
    assert (H47 : H + 80 <= 2 ^ 47)
      by (clear - AmH; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmH; lia).
    pose proof (ia_shadow_of_range (H + 40) ltac:(lia)) as RH40; rewrite shadow_of_div in RH40; unfold SHB in RH40.
    (* the two shadow bytes read after the store into head lie outside head's record *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 H 80 (S + 8) AmS AmH
                  ltac:(lia)) as SAH8.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 H 80 (S + 108) AmS AmH
                  ltac:(lia)) as SAH92.
    rewrite shadow_of_div in SAH8, SAH92.
    symexF_open s6a_segs inmH_C 45%nat [true; false; true; false; true; true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 42%nat);
       RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 37%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 35%nat); (15, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^60);
       (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47)]
      NoRegions [FA; S + 28; fb; (S + 56) / 2 ^ 3; S + 56; S + 8; (S + 8) / 2 ^ 3 + 2147450880; x; (S + 108) / 2 ^ 3;
                 S + 108; H] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2d28))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 24: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 23: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 22: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 21: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: ob_rg_pre. 19: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: ob_fb. 3: ob_vb_pre. 24: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 23: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 22: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 21: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: ob_pins. 1: ob_sc_pre. 28: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 27: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 26: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 25: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 24: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 23: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 22: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 21: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 1: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKH" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (13%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    split; [rg HR (25%bv : reg) ltac:(reflexivity)|]. split; [rg HR (15%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** FNAME set, have = 0: have (0) into the frame cell 232 first, then s10 := ret (frame 264), next_out's shadow (frame
      416), to pca_leave *)
  Lemma inm_dry : forall rt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> 0 <= rt < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 264) 8 rt ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) -> Z.land fb 8 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_V) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 0)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rt /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros rt H17 Hrt C264 C416 W232 FL1. prefl. unfold inm_A, inm_V.
    symexF_open s6a_segs inmV_C 30%nat [true; true; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (17, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^60)]
      NoRegions [FA; S + 28; fb; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2d28))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** FNAME set, have <> 0: have and bits into the frame cells 232 / 320, UBSan's `bnez` on next (frame 536), the loop's
      registers (s3 = s10 = 0, a4 = have, a1 = s9 = next, s4 = ~next), to the loop's head *)
  Lemma inm_entry : forall x have bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
    0 < x < 2 ^ 64 -> 0 < have < 2 ^ 31 -> 0 <= bits < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) ->
    (forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None) -> Z.land fb 8 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzNamA1.inm_L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 have))
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 bits)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - x)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 19; 20; 25; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros x have bits H17 H5 Hx Hh Hb C536 W232 W320 FL1. prefl. unfold inm_A, inm_L.
    pose proof (inm_lnot x ltac:(lia)) as NX.
    symexF_open s6a_segs inmL_C 35%nat [true; true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 36%nat); (5, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^64)]
      NoRegions [FA; S + 28; fb; x; have; bits] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2d28))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ENT" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (25%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (20%bv : reg) ltac:(first [reflexivity | apply zw_eqm; rewrite ?NX; rewrite ?Z.mod_small by lia; lia
                                             | match goal with |- ?G => idtac "G20" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|]. split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (14%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.mod_small by lia; lia])|].
    split; [rg HR (13%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    fr_done Hfr.
  Qed.

  (** from the loop's exit, FHCRC clear: flags' shadow again (a3), flags (frame 448), to the join *)
  Lemma inm_xnoh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) -> Z.land fb 2 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzNamA1.inm_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_J) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H13 FL0. prefl. unfold inm_X, inm_J.
    symexF_open s6a_segs inmJ_C 30%nat [true; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EAdd (EVar 35%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57)]
      NoRegions [FA; S + 28; fb; (S + 28) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2f18))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XNOH" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FHCRC set, wrap & 4 clear (S + 16 from frame 400 in a0): to the join *)
  Lemma inm_xnow : forall wb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) -> 0 <= wb < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 400) 8 (S + 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 16) 1 wb ->
    Z.land fb 2 <> 0 -> Z.land wb 4 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzNamA1.inm_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_J) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros wb H13 Hwb C400 CW FL1 W0. prefl. unfold inm_X, inm_J.
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16; rewrite shadow_of_div in R16; unfold SHB in R16.
    symexF_open s6a_segs inmJ_C 30%nat [true; false; true; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EAdd (EVar 35%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 256)]
      NoRegions [FA; S + 28; fb; (S + 28) / 2 ^ 3; S + 16; wb] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2f18))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XNOW" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FHCRC set, wrap & 4 set: t4 into the frame cell 16, &check (frame 352) in a3, its shadow address into the frame
      cell 8 (checked), `jal crc32` (ra = +0x2f88) with a0 = check, a1 = next0 (frame 536), a2 = copy (s10) *)
  Lemma inm_xcrc : forall t4v wb ck x cp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw t4v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp ->
    0 <= t4v < 2 ^ 64 -> 0 <= wb < 256 -> 0 <= ck < 2 ^ 64 -> 0 <= x < 2 ^ 64 -> 0 <= cp < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 400) 8 (S + 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 16) 1 wb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 352) 8 (S + 40) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 40) 8 ck -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x ->
    (forall y : word, FA + 16 <= bv_unsigned y < FA + 24 -> Mb y <> None) ->
    (forall y : word, FA + 8 <= bv_unsigned y < FA + 16 -> Mb y <> None) ->
    Z.land fb 2 <> 0 -> Z.land wb 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzNamA1.inm_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 16)) (Z_to_le_bytes 8 t4v))
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 8)) (Z_to_le_bytes 8 ((S + 40) / 2 ^ 3 + 2147450880))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_RC /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ck /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros t4v wb ck x cp H13 H29 H26 Ht4 Hwb Hck Hx Hcp C400 CW C352 CK C536 W16 W8 FL1 W1.
    prefl. unfold inm_X, inm_RC.
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16; rewrite shadow_of_div in R16; unfold SHB in R16.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32; rewrite shadow_of_div in R32; unfold SHB in R32.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA 672 (S + 40) AmS AmF
                  ltac:(lia)) as SAF40. rewrite shadow_of_div in SAF40.
    symexF_open s6a_segs inmK_C 40%nat [true; false; true; false; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EAdd (EVar 36%nat) (ELit 2147450880)); (29, EVar 37%nat);
       (26, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^64); (38%nat, 256);
       (39%nat, 2^48); (40%nat, 2^64); (41%nat, 2^64); (42%nat, 2^31)]
      NoRegions [FA; S + 28; fb; S + 16; (S + 28) / 2 ^ 3; t4v; wb; S + 40; ck; x; cp] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2f18))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 17: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: ob_rg_pre. 13: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: ob_fb. 3: ob_vb_pre. 24: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 23: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 22: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 21: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: ob_pins. 1: ob_sc_pre. 17: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 1: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XCRC" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** crc32's return with a0 = c1: &check's shadow address back from the frame cell 8 (checked), check := c1, ra := FK
      (frame 408), t4 := the frame cell 16; to the join *)
  Lemma inm_xret : forall c1 t4v FK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c1 -> 0 <= c1 < 2 ^ 64 -> 0 <= t4v < 2 ^ 64 ->
    0 <= FK < 2 ^ 63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 8) 8 ((S + 40) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 352) 8 (S + 40) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 408) 8 FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 16) 8 t4v ->
    (forall y : word, S + 40 <= bv_unsigned y < S + 48 -> Mb y <> None) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_RC) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_J) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)) (Z_to_le_bytes 8 c1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw t4v
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 11; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros c1 t4v FK H10 Hc1 Ht4 HFK C8 C352 C408 C16 WS40. pre. unfold inm_RC, inm_J.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32; rewrite shadow_of_div in R32; unfold SHB in R32.
    symexF_open s6a_segs inmJ_C 20%nat [true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^63); (37%nat, 2^64)]
      NoRegions [FA; c1; (S + 40) / 2 ^ 3 + 2147450880; S + 40; FK; t4v] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2f88))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XRET" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** the join, the byte (s6) 0: UBSan's `bgeu s4,s3`, have := have - copy (frame 232, subw), a5 := S + 8 (480),
      t0 := bits (320), NAME's tail (length := 0, mode := COMMENT, next (s9) back), to COMMENT's code *)
  Lemma inm_fin0 : forall n0 cp xn have bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - n0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw xn ->
    0 <= n0 -> n0 + cp < 2 ^ 64 -> 0 <= cp <= have -> have < 2 ^ 31 -> 0 <= bits < 2 ^ 64 -> 0 <= xn < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 232) 8 have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 480) 8 (S + 8) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 16209 ->
    (forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None) ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_J) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_H) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16187))
                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 xn)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - cp) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 15; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros n0 cp xn have bits H20 H19 H22 H26 Hs9 Hn0 Hnc Hcp Hh Hb Hxn C232 C320 C480 C512 C520 C504 C488 W536 WS8 WS92.
    pre. unfold inm_J, inm_H.
    symexF_open s6a_segs inmH_C 35%nat [true; true; true; true]
      [RVal (EVar 33%nat); RVal (EVar 37%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 35%nat); (19, EVar 36%nat); (22, ELit 0);
       (26, EVar 36%nat); (25, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^48);
       (38%nat, 2^60); (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48)]
      NoRegions [FA; have; bits; 2 ^ 64 - 1 - n0; cp; S + 8; (S + 8) / 2 ^ 3 + 2147450880; xn; (S + 108) / 2 ^ 3;
                 S + 108] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2fa8))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 17: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_acc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: ob_rg_pre. 12: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_rg_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: ob_fb. 3: ob_vb_pre. 22: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 21: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 20: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 19: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 18: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 17: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 16: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 15: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_vb_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: ob_pins. 1: ob_sc_pre. 15: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 14: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 13: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 12: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 11: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 10: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 9: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 8: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 7: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 6: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 5: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 4: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 3: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 2: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)). 1: (ob_sc_one; try assumption; try sh_rd; try sh_sep; try side; try symexF_acc; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FIN0" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|]. split; [rg HR (5%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** the join, the byte (s6) not 0: the same check, then the shared leave (+0x5ac0): have -= copy, next back into the
      cell 536, s10 := ret (264), t0 := bits, next_out's shadow (416), to pca_leave *)
  Lemma inm_finl : forall n0 cp xn have b bits rt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - n0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw xn ->
    0 <= n0 -> n0 + cp < 2 ^ 64 -> 0 < b < 256 -> 0 <= cp <= have -> have < 2 ^ 31 -> 0 <= bits < 2 ^ 64 ->
    0 <= xn < 2 ^ 64 -> 0 <= rt < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 232) 8 have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 264) 8 rt ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) ->
    (forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_J) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inm_V) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 xn)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - cp) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros n0 cp xn have b bits rt H20 H19 H22 H26 Hs9 Hn0 Hnc Hbb Hcp Hh Hb Hxn Hrt C232 C320 C264 C416 W536.
    pre. unfold inm_J, inm_V.
    symexF_open s6a_segs inmV_C 30%nat [true; false; true]
      [RVal (EVar 33%nat); RVal (EVar 40%nat); RVal (EVar 34%nat); RVal (EVar 41%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 35%nat); (19, EVar 36%nat); (22, EVar 37%nat);
       (26, EVar 36%nat); (25, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 256);
       (38%nat, 2^64); (39%nat, 1); (40%nat, 2^64); (41%nat, 2^60)]
      NoRegions [FA; have; bits; 2 ^ 64 - 1 - n0; cp; b; xn; 0; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2fa8))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FINL" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. split; [rg HR (5%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Arm.
End FXG.
