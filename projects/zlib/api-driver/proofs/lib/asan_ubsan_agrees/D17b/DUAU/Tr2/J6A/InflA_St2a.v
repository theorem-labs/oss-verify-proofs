From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cp1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_St1a.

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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

Local Ltac obF_sc_A := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_sc_B := symex_cbn; symex_auto.
Local Ltac obF_acc_A := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_acc_B := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_vb_A := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_vb_B := try exact I; symex_auto.
Local Ltac obF_fb_A := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_fb_B := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok_A := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac obF_sok_B := try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_pins_A := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_pins_B := try exact I; symex_auto.

Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

Definition IA_MSG_SB : Z := AddrAU.d_inflate____str__7.
Definition istD_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp] [].
Definition istL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave] [].
Definition istU_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cp1a.icp_U] [].

Section Chk.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP nx hold bits have fl rt : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nx.
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 2 ^ 64.
  Hypothesis Hhv : 0 <= have < 2 ^ 64.
  Hypothesis Hfl : 0 <= fl < 2 ^ 63.
  Hypothesis Hrt : 0 <= rt < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 544 <= ZP.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.

  Hypothesis C224 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C368 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 368) 8 fl.
  Hypothesis C264 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 rt.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 24)).
  Hypothesis C480 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 480) 8 (S + 8).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 488) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD.
  Hypothesis C504 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 504) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)).
  Hypothesis C512 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3).
  Hypothesis C520 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 520) 8 (S + 108).
  Hypothesis W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis W108 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Definition st_bad_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_SB)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 nx).
  Definition st_ok_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD + -15)))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 nx).

  Definition st_okT_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes st_ok_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 nx).

  Local Ltac chk_open :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25;
    assert (B108 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C512' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C512);
    assert (C504' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C504);
    assert (C416' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C416);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 48) ltac:(lia)) as RZ48; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RZ48; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RZ48;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DSF; hide DZF; hide DZS.

  Local Ltac chk_tac :=
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  Lemma ist_bad : Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_St1a.ist_X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) st_bad_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 14; 15; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof.
    intros Hc. chk_open.
    unfold ist_X, pca_disp, st_bad_mem, IA_MSG_SB. symex_pc_lit.
    symexF_open s6a_segs istD_C 40%nat [true; true; true]
      [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EAdd (EVar 39%nat) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (7, EVar 34%nat); (13, EVar 35%nat);
       (12, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 2^57); (40%nat, 2^15)]
      NoRegions [FA; hold; bits; nx; have; ZP + 48; S + 8; (S + 8) / 2 ^ 3; BAD] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x11a0))) M s6a_rom) R' HR Hfr Hms.
    6: obF_acc_A.
    14: try obF_acc_B.
    13: try obF_acc_B.
    12: try obF_acc_B.
    11: try obF_acc_B.
    10: try obF_acc_B.
    9: try obF_acc_B.
    8: try obF_acc_B.
    7: try obF_acc_B.
    6: try obF_acc_B.
    5: obF_sok_A.
    13: try obF_sok_B.
    12: try obF_sok_B.
    11: try obF_sok_B.
    10: try obF_sok_B.
    9: try obF_sok_B.
    8: try obF_sok_B.
    7: try obF_sok_B.
    6: try obF_sok_B.
    5: try obF_sok_B.
    4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    3: obF_vb_A.
    21: try obF_vb_B.
    20: try obF_vb_B.
    19: try obF_vb_B.
    18: try obF_vb_B.
    17: try obF_vb_B.
    16: try obF_vb_B.
    15: try obF_vb_B.
    14: try obF_vb_B.
    13: try obF_vb_B.
    12: try obF_vb_B.
    11: try obF_vb_B.
    10: try obF_vb_B.
    9: try obF_vb_B.
    8: try obF_vb_B.
    7: try obF_vb_B.
    6: try obF_vb_B.
    5: try obF_vb_B.
    4: try obF_vb_B.
    3: try obF_vb_B.
    2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    1: obF_sc_A.
    11: try obF_sc_B.
    10: try obF_sc_B.
    9: try obF_sc_B.
    8: try obF_sc_B.
    7: try obF_sc_B.
    6: try obF_sc_B.
    5: try obF_sc_B.
    4: try obF_sc_B.
    3: try obF_sc_B.
    2: try obF_sc_B.
    1: try obF_sc_B.
    6: chk_tac.
    5: chk_tac.
    4: chk_tac.
    3: chk_tac.
    2: chk_tac.
    1: chk_tac.
    all: try exact Hc. all: try (rewrite Z.lxor_comm; exact Hc).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STBAD" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (5%bv : reg)|]. split; [regv HR (17%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    fr_done Hfr.
  Qed.

  Lemma ist_okT : Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> fl = 6 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_St1a.ist_X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) st_okT_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rt
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 14; 15; 17; 23; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof.
    intros Hc F6. chk_open.
    unfold ist_X, pca_leave, st_okT_mem, st_ok_mem. symex_pc_lit.
    symexF_open s6a_segs istL_C 50%nat [false; true; true; false; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EAdd (EVar 38%nat) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (13, EVar 34%nat); (12, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^57); (37%nat, 2^48);
       (38%nat, 2^57); (39%nat, 2^15); (40%nat, 2^48); (41%nat, 2^63); (42%nat, 2^64); (43%nat, 2^60)]
      NoRegions [FA; hold; nx; have; (S + 108) / 2 ^ 3; S + 108; (S + 8) / 2 ^ 3; BAD; S + 8; fl; rt;
                 (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x11a0))) M s6a_rom) R' HR Hfr Hms.
    6: obF_acc_A.
    20: try obF_acc_B.
    19: try obF_acc_B.
    18: try obF_acc_B.
    17: try obF_acc_B.
    16: try obF_acc_B.
    15: try obF_acc_B.
    14: try obF_acc_B.
    13: try obF_acc_B.
    12: try obF_acc_B.
    11: try obF_acc_B.
    10: try obF_acc_B.
    9: try obF_acc_B.
    8: try obF_acc_B.
    7: try obF_acc_B.
    6: try obF_acc_B.
    5: obF_sok_A.
    14: try obF_sok_B.
    13: try obF_sok_B.
    12: try obF_sok_B.
    11: try obF_sok_B.
    10: try obF_sok_B.
    9: try obF_sok_B.
    8: try obF_sok_B.
    7: try obF_sok_B.
    6: try obF_sok_B.
    5: try obF_sok_B.
    4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    3: obF_vb_A.
    27: try obF_vb_B.
    26: try obF_vb_B.
    25: try obF_vb_B.
    24: try obF_vb_B.
    23: try obF_vb_B.
    22: try obF_vb_B.
    21: try obF_vb_B.
    20: try obF_vb_B.
    19: try obF_vb_B.
    18: try obF_vb_B.
    17: try obF_vb_B.
    16: try obF_vb_B.
    15: try obF_vb_B.
    14: try obF_vb_B.
    13: try obF_vb_B.
    12: try obF_vb_B.
    11: try obF_vb_B.
    10: try obF_vb_B.
    9: try obF_vb_B.
    8: try obF_vb_B.
    7: try obF_vb_B.
    6: try obF_vb_B.
    5: try obF_vb_B.
    4: try obF_vb_B.
    3: try obF_vb_B.
    2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    1: obF_sc_A.
    22: try obF_sc_B.
    21: try obF_sc_B.
    20: try obF_sc_B.
    19: try obF_sc_B.
    18: try obF_sc_B.
    17: try obF_sc_B.
    16: try obF_sc_B.
    15: try obF_sc_B.
    14: try obF_sc_B.
    13: try obF_sc_B.
    12: try obF_sc_B.
    11: try obF_sc_B.
    10: try obF_sc_B.
    9: try obF_sc_B.
    8: try obF_sc_B.
    7: try obF_sc_B.
    6: try obF_sc_B.
    5: try obF_sc_B.
    4: try obF_sc_B.
    3: try obF_sc_B.
    2: try obF_sc_B.
    1: try obF_sc_B.
    11: chk_tac.
    10: chk_tac.
    9: chk_tac.
    8: chk_tac.
    7: chk_tac.
    6: chk_tac.
    5: chk_tac.
    4: chk_tac.
    3: chk_tac.
    2: chk_tac.
    1: chk_tac.
    all: try exact Hc. all: try (rewrite Z.lxor_comm; exact Hc).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STOKT" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (23%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (17%bv : reg)|].
    split; [regv HR (26%bv : reg)|].
    fr_done Hfr.
  Qed.

  Lemma ist_okC : Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> fl <> 6 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_St1a.ist_X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cp1a.icp_U) st_ok_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 14; 15; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof.
    intros Hc F6. chk_open.
    unfold ist_X, icp_U, st_ok_mem. symex_pc_lit.
    symexF_open s6a_segs istU_C 40%nat [false; true; true; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EAdd (EVar 38%nat) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EVar 33%nat); (13, EVar 34%nat); (12, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^57); (37%nat, 2^48);
       (38%nat, 2^57); (39%nat, 2^15); (40%nat, 2^48); (41%nat, 2^63)]
      NoRegions [FA; hold; nx; have; (S + 108) / 2 ^ 3; S + 108; (S + 8) / 2 ^ 3; BAD; S + 8; fl] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x11a0))) M s6a_rom) R' HR Hfr Hms.
    6: obF_acc_A.
    16: try obF_acc_B.
    15: try obF_acc_B.
    14: try obF_acc_B.
    13: try obF_acc_B.
    12: try obF_acc_B.
    11: try obF_acc_B.
    10: try obF_acc_B.
    9: try obF_acc_B.
    8: try obF_acc_B.
    7: try obF_acc_B.
    6: try obF_acc_B.
    5: obF_sok_A.
    13: try obF_sok_B.
    12: try obF_sok_B.
    11: try obF_sok_B.
    10: try obF_sok_B.
    9: try obF_sok_B.
    8: try obF_sok_B.
    7: try obF_sok_B.
    6: try obF_sok_B.
    5: try obF_sok_B.
    4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    3: obF_vb_A.
    23: try obF_vb_B.
    22: try obF_vb_B.
    21: try obF_vb_B.
    20: try obF_vb_B.
    19: try obF_vb_B.
    18: try obF_vb_B.
    17: try obF_vb_B.
    16: try obF_vb_B.
    15: try obF_vb_B.
    14: try obF_vb_B.
    13: try obF_vb_B.
    12: try obF_vb_B.
    11: try obF_vb_B.
    10: try obF_vb_B.
    9: try obF_vb_B.
    8: try obF_vb_B.
    7: try obF_vb_B.
    6: try obF_vb_B.
    5: try obF_vb_B.
    4: try obF_vb_B.
    3: try obF_vb_B.
    2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    1: obF_sc_A.
    15: try obF_sc_B.
    14: try obF_sc_B.
    13: try obF_sc_B.
    12: try obF_sc_B.
    11: try obF_sc_B.
    10: try obF_sc_B.
    9: try obF_sc_B.
    8: try obF_sc_B.
    7: try obF_sc_B.
    6: try obF_sc_B.
    5: try obF_sc_B.
    4: try obF_sc_B.
    3: try obF_sc_B.
    2: try obF_sc_B.
    1: try obF_sc_B.
    7: chk_tac.
    6: chk_tac.
    5: chk_tac.
    4: chk_tac.
    3: chk_tac.
    2: chk_tac.
    1: chk_tac.
    all: try exact Hc. all: try (rewrite Z.lxor_comm; exact Hc).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STOKC" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (23%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (17%bv : reg)|].
    split; [regv HR (15%bv : reg)|].
    fr_done Hfr.
  Qed.
End Chk.
End FXG.
