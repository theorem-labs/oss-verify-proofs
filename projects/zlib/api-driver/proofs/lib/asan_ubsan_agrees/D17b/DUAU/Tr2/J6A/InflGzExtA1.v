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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a.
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

(* the code points: the arm, NAME's code, the head-NULL join, pca_leave *)
Definition iex_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c)).
Definition iex_N : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2d28)).
Definition iex_P : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2c08)).
Definition iex_V : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x5640)).
Definition iexN_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [iex_N] [].
Definition iexP_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [iex_P] [].
Definition iexV_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [iex_V] [].

Section Arm.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S ZP fb x : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hfb : 0 <= fb < 256.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.
  Hypothesis C448 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 448) 8 (S + 28).
  Hypothesis C25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 29) 1 fb.
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x.
  Hypothesis C512 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3).
  Hypothesis C520 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108).
  Hypothesis W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 108) ltac:(lia)) as R92;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 24) ltac:(lia)) as RZ24;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R8, R24, R92, RZ24; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R8, R24, R92, RZ24;
    (* the mode cell's shadow byte, read after the store to S + 108, lies outside S's block *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS
                  ltac:(lia)) as SA8;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in SA8.
  Local Ltac prefl :=
    pre; assert (C25' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 28 + 1) 1 fb) by (replace (S + 28 + 1) with (S + 29) by lia; exact C25).

  (** FEXTRA clear: s4 := flags' shadow address, a1 := next (frame 536), the tail +0x2cec: length := 0 (its shadow
      address from frame 512), mode := NAME (frame 488 - 23, through a5 = S + 8 and frame 504's shadow address),
      next back into frame 536, on into NAME's code *)
  Lemma iex_skip : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 16209 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880) ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None) -> Z.land fb 4 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_N) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16186))
                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H15 C488 C504 WS8 WS92 FL0. prefl. unfold iex_A, iex_N.
    symexF_open s6a_segs iexN_C 40%nat [true; false; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0);
       RVal (EVar 37%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (15, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^45); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^60)]
      NoRegions [FA; S + 28; fb; x; (S + 108) / 2 ^ 3; S + 108; S + 8; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.

  (** FEXTRA set, length = 0: copy = 0 (s10), a1 := next, the tail (length := 0 again, mode := NAME, next back), to
      NAME's code *)
  Lemma iex_zero0 : forall have, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have ->
    0 <= have < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 16209 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880) ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None) -> Z.land fb 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_N) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 0))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16186))
                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 19; 20; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros have H15 H17 Hh C92 C488 C504 WS8 WS92 FL1. prefl. unfold iex_A, iex_N.
    destruct (Z.eq_dec have 0) as [Hh0 | Hh1].
    - symexF_open s6a_segs iexN_C 50%nat [true; true; true; false; true; true; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 16209)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (15, EVar 38%nat); (17, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^45); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 2^60); (40%nat, 2^31)]
        NoRegions [FA; S + 28; fb; x; (S + 108) / 2 ^ 3; S + 108; S + 8; (S + 8) / 2 ^ 3 + 2147450880; have]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 21: ob_sc_one. 20: ob_sc_one. 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z00" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      fr_done Hfr.
    - symexF_open s6a_segs iexN_C 50%nat [true; true; true; true; true; true; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 16209)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (15, EVar 38%nat); (17, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^45); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 2^60); (40%nat, 2^31)]
        NoRegions [FA; S + 28; fb; x; (S + 108) / 2 ^ 3; S + 108; S + 8; (S + 8) / 2 ^ 3 + 2147450880; have]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 21: ob_sc_one. 20: ob_sc_one. 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z01" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      fr_done Hfr.
  Qed.

  (** FEXTRA set, have = 0, length <> 0: copy = 0, a1 := next, next back into frame 536, s10 := ret (frame 264),
      next_out's shadow (frame 416), to pca_leave *)
  Lemma iex_zerol : forall len rt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> 0 < len < 2 ^ 32 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len -> 0 <= rt < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 264) 8 rt ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) -> Z.land fb 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_V) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rt
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 19; 20; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros len rt H17 Hl C92 Hrt C264 C416 FL1. prefl. unfold iex_A, iex_V.
    (* the shadow byte read after the store to the cell 536 lies outside the frame *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA 672 (ZP + 24) AmZ AmF
                  ltac:(lia)) as SA.
    rewrite shadow_of_div in SA.
    symexF_open s6a_segs iexV_C 50%nat [true; true; true; false; true; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (EVar 35%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (17, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^45); (37%nat, 2^48); (38%nat, 2^32);
       (39%nat, 2^64); (40%nat, 2^60)]
      NoRegions [FA; S + 28; fb; x; (S + 108) / 2 ^ 3; S + 108; len; rt; (ZP + 24) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    (* `lw` sign-extends length: a2 is szwrap 32 len, not 0, never below have = 0 *)
    all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZL" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** FEXTRA set, copy <> 0, head NULL: copy in s10, have and bits stored into the frame cells 232 / 320, &head's shadow
      (through t4), to the join +0x2c08 with s3 = length's shadow address, s4 = flags' shadow address *)
  Lemma iex_cpy : forall have len copy bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) ->
    (forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None) ->
    copy = (if have <? len then have else len) -> copy <> 0 -> Z.land fb 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iex_P) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 have))
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 bits)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 14; 19; 20; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros have len copy bits H17 H5 H29 Hh Hl Hb C92 C48 C528 W232 W320 Ec Hc FL1. prefl. unfold iex_A, iex_P.
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48; rewrite shadow_of_div in R48; unfold SHB in R48.
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    destruct (Z.ltb_spec len have) as [Lt | Ge].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      symexF_open s6a_segs iexP_C 50%nat [true; true; true; true; false; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CPY0" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia])|].
      split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). subst copy.
      symexF_open s6a_segs iexP_C 50%nat [true; true; true; false; false; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CPY1" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.
End Arm.
End FXG.
