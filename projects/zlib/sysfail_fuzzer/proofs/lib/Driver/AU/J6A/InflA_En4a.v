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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_En3a.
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
 
Local Ltac rgv :=
  lazymatch goal with
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of] =>
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB; rewrite ?Z.shiftr_div_pow2 by lia; first [reflexivity | f_equal; lia]
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap] => f_equal; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; lia
  | |- _ => first [ reflexivity | f_equal; lia ]
  end.
Local Ltac slot :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_En1a.word_le_ZA;
  repeat (first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_En1a.cell_write_same_eqA;
                  [lia | first [ reflexivity | f_equal; lia
                               | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; first [reflexivity | f_equal; lia] ]
                   | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_write_other; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia
                                                                           | cbn; lia] ]).





Definition en_cslots (ZP S NF flush FK ao ai : Z) : list (Z * Z) :=
  [(24, ZP + 32); (280, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 32)); (288, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 8)); (496, ao); (296, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 96));
   (384, S + 104); (376, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 104)); (256, S + 96); (264, 0); (160, NF + 32); (400, S + 16);
   (240, ZP + 40); (272, S + 48); (448, S + 28); (352, S + 40); (328, ZP + 96); (224, ZP + 48); (520, S + 108);
   (152, S + 148); (144, S + 152); (120, S + 144); (432, S + 156); (88, S + 1384); (104, S + 160); (208, S + 128);
   (200, S + 120); (192, S + 136); (96, S + 808); (48, S + 680); (128, S + 140); (440, -16180); (168, S + 116);
   (184, S + 112); (136, S + 76); (56, S + 80); (64, S + 88); (248, S + 72); (112, S + 24); (176, flush - 5);
   (336, S + 12); (528, S + 56); (40, S + 68); (32, S + 32); (472, S + 168); (456, - (S + 168) - 1);
   (216, S + 7164); (80, S + 7160); (72, S + 7168); (344, ai); (424, ao); (408, FK); (480, S + 8)].



Definition en_craw (ZP S NF flush FK ao ai : Z) : list (Z * Z) :=
  [(24, ZP + 32); (280, (ZP + 32) / 2 ^ 3 + 2147450880); (288, (ZP + 8) / 2 ^ 3 + 2147450880); (496, ao);
   (296, (S + 96) / 2 ^ 3 + 2147450880);
   (384, S + 104); (376, (S + 104) / 2 ^ 3 + 2147450880); (256, S + 96); (264, 0); (160, NF + 32); (400, S + 16);
   (240, ZP + 40); (272, S + 48); (448, S + 28); (352, S + 40); (328, ZP + 96); (224, ZP + 48); (520, S + 108);
   (152, S + 148); (144, S + 152); (120, S + 144); (432, S + 156); (88, S + 1384); (104, S + 160); (208, S + 128);
   (200, S + 120); (192, S + 136); (96, S + 808); (48, S + 680); (128, S + 140); (440, -16180); (168, S + 116);
   (184, S + 112); (136, S + 76); (56, S + 80); (64, S + 88); (248, S + 72); (112, S + 24);
   (176, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 (flush + -5));
   (336, S + 12); (528, S + 56); (40, S + 68); (32, S + 32); (472, S + 168); (456, Z.lxor (S + 168) (-1));
   (216, S + 7164); (80, S + 7160); (72, S + 7168); (344, ai); (424, ao); (408, FK); (480, S + 8)].

Lemma en_craw_cslots : forall ZP S NF flush FK ao ai, 0 <= flush <= 6 ->
  en_craw ZP S NF flush FK ao ai = en_cslots ZP S NF flush FK ao ai.
Proof.
  intros ZP S NF flush FK ao ai Hf. unfold en_craw, en_cslots. rewrite !shadow_of_div.
  rewrite szwrap32_small by lia. replace (flush + -5) with (flush - 5) by lia.
  rewrite Z.lxor_m1_r. replace (Z.lnot (S + 168)) with (- (S + 168) - 1) by (unfold Z.lnot; lia).
  reflexivity.
Qed.



Fixpoint wst8 (M : word -> option byte) (FA : Z) (l : list (Z * Z)) : word -> option byte :=
  match l with
  | [] => M
  | (o, x) :: t => wst8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (FA + o)) (Z_to_le_bytes 8 x)) FA t
  end.
Definition ok8 (o : Z) (p : Z * Z) : bool :=
  ((fst p + 8 <=? o) || (o + 8 <=? fst p)) && (0 <=? fst p) && (fst p + 8 <=? 1024).
Fixpoint apart8 (l : list (Z * Z)) : bool :=
  match l with
  | [] => true
  | p :: t => (0 <=? fst p) && (fst p + 8 <=? 1024) && forallb (ok8 (fst p)) t && apart8 t
  end.
Definition inr8 (lo hi : Z) (p : Z * Z) : bool := (lo <=? fst p) && (fst p + 8 <=? hi).

Lemma wst8_keep : forall t M FA o x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + o) 8 x -> 0 <= FA -> FA + 1024 <= 2 ^ 64 -> 0 <= o ->
  o + 8 <= 1024 -> forallb (ok8 o) t = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (wst8 M FA t) (FA + o) 8 x.
Proof.
  induction t as [|[o' x'] t IH]; intros M FA o x Hc H0 H1 Ho1 Ho2 Hf; [exact Hc|].
  cbn [wst8 forallb] in *. apply andb_prop in Hf as [Hh Ht]. unfold ok8 in Hh. cbn [fst] in Hh.
  apply andb_prop in Hh as [Hh Hb]. apply andb_prop in Hh as [Ha Hl].
  apply Z.leb_le in Hb. apply Z.leb_le in Hl. apply orb_prop in Ha.
  apply IH; [| lia | lia | lia | lia | exact Ht].
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
  rewrite length_Z_to_le_bytes'. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
  destruct Ha as [Ha|Ha]; apply Z.leb_le in Ha; lia.
Qed.

Lemma wst8_cells : forall l M FA, 0 <= FA -> FA + 1024 <= 2 ^ 64 -> apart8 l = true ->
  Forall (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (wst8 M FA l) (FA + fst p) 8 (snd p)) l.
Proof.
  induction l as [|[o x] t IH]; intros M FA H0 H1 Ha; [constructor|].
  cbn [apart8 fst] in Ha. apply andb_prop in Ha as [Ha At]. apply andb_prop in Ha as [Ha Hf].
  apply andb_prop in Ha as [Ha Hb]. apply Z.leb_le in Ha. apply Z.leb_le in Hb.
  constructor.
  - cbn [wst8 fst snd]. apply wst8_keep; [| lia | lia | lia | lia | exact Hf].
    apply cell_write_same; [lia | cbn; lia].
  - exact (IH _ FA H0 H1 At).
Qed.

Lemma wst8_agree : forall l M M' FA lo hi, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(FA + lo, hi - lo)] M M' -> 0 <= FA + lo -> FA + hi <= 2 ^ 64 ->
  forallb (inr8 lo hi) l = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(FA + lo, hi - lo)] M (wst8 M' FA l).
Proof.
  induction l as [|[o x] t IH]; intros M M' FA lo hi Hag H0 H1 Hf; [exact Hag|].
  cbn [wst8 forallb] in *. apply andb_prop in Hf as [Hh Ht]. unfold inr8 in Hh. cbn [fst] in Hh.
  apply andb_prop in Hh as [Ha Hb]. apply Z.leb_le in Ha. apply Z.leb_le in Hb.
  apply IH; [| lia | lia | exact Ht].
  apply agree_out_wbytes; [exact Hag | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
  rewrite length_Z_to_le_bytes'. apply sub_franges_here; cbn; lia.
Qed.

Lemma wst8_grows : forall l M FA (x : word), M x <> None -> wst8 M FA l x <> None.
Proof.
  induction l as [|[o v] t IH]; intros M FA x Hx; [exact Hx|].
  cbn [wst8]. apply IH. apply wbytes_grows. exact Hx.
Qed.

Section En4.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S NF flush FK ao ai hold bits : Z).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  

  Hypothesis H9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA.
  Hypothesis H18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP.
  Hypothesis H25 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB.
  Hypothesis H23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw NF.
  Hypothesis H10 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK.
  Hypothesis H11 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S.
  Hypothesis H17 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ZP + 8).
  Hypothesis H7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8).
  Hypothesis HFA : 2 ^ 20 <= FA < 2 ^ 47.
  Hypothesis HZP : 0 < ZP /\ ZP + 112 <= 2 ^ 47.
  Hypothesis HS : 0 < S /\ S + 7176 <= 2 ^ 47.
  Hypothesis HNF : 0 <= NF < 2 ^ 47.
  Hypothesis Hfl : 0 <= flush <= 6.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hao : 0 <= ao < 2 ^ 31.
  Hypothesis Hai : 0 <= ai < 2 ^ 31.
  Hypothesis Hhold : 0 <= hold < 2 ^ 64.
  Hypothesis Hbits : 0 <= bits < 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 568 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 568 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA 568.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ZP 112.
  Hypothesis AmS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C32 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 32) 4 ao.
  Hypothesis C8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 8) 4 ai.
  Hypothesis C80 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 96) 8 hold.
  Hypothesis C88 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 104) 4 bits.
   
  Hypothesis C368 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 368) 8 flush.
  Hypothesis WF : forall x : word, FA <= bv_unsigned x < FA + 568 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FA 568.
  Hypothesis Rz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

   
  

  Lemma ia_en4 :
    exists R1 M1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_En3a.en_C) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.pca_disp) M1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ai /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 10; 11; 12; 13; 14; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(FA + 24, 512)] M M1 /\ (forall x, M x <> None -> M1 x <> None)
      /\ (forall o c, In (o, c) (en_cslots ZP S NF flush FK ao ai) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (FA + o) 8 c)
      /\ (forall o x, In o [304; 312; 360; 368; 392; 416; 464; 488; 504] ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + o) 8 x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (FA + o) 8 x).
  Proof using H9 H18 H25 H23 H10 H11 H17 H7 HFA HZP HS HNF Hfl HFK Hao Hai Hhold
              Hbits DZF DSF DZS AmF AmZ AmS ZZ ZS C32 C8 C80 C88 C368 WF Rf Rz Rs Rzsh Rsh.
    unfold SHB in H25.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DZF; hide DSF; hide DZS.
    unfold en_C, pca_disp. symex_pc_lit.
    

    symexF_open s6a_segs (CFG [] [] [] [(addr! (AddrAUS.f_inflate + 0x4c4))] []) 170%nat [true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (21, ELit 2147450880); (27, EVar 34%nat); (1, EVar 36%nat);
       (16, EVar 37%nat); (14, EAdd (EVar 33%nat) (ELit 8)); (15, EAdd (EVar 37%nat) (ELit 8))]
      [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^47); (35%nat, 7); (36%nat, 2^63);
       (37%nat, 2^47); (38%nat, 2^31); (39%nat, 2^31); (40%nat, 2^64); (41%nat, 64)]
      NoRegions [FA; ZP; NF; flush; FK; S; ao; ai; hold; bits]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflate + 0x2d4))) M s6a_rom) R1 HR Hfr Hms.
    6: sfo_acc_e. 67: try symexF_acc. 66: try symexF_acc. 65: try symexF_acc. 64: try symexF_acc. 63: try symexF_acc. 62: try symexF_acc. 61: try symexF_acc. 60: try symexF_acc. 59: try symexF_acc. 58: try symexF_acc. 57: try symexF_acc. 56: try symexF_acc. 55: try symexF_acc. 54: try symexF_acc. 53: try symexF_acc. 52: try symexF_acc. 51: try symexF_acc. 50: try symexF_acc. 49: try symexF_acc. 48: try symexF_acc. 47: try symexF_acc. 46: try symexF_acc. 45: try symexF_acc. 44: try symexF_acc. 43: try symexF_acc. 42: try symexF_acc. 41: try symexF_acc. 40: try symexF_acc. 39: try symexF_acc. 38: try symexF_acc. 37: try symexF_acc. 36: try symexF_acc. 35: try symexF_acc. 34: try symexF_acc. 33: try symexF_acc. 32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok_e. 63: sfo_sok_r. 62: sfo_sok_r. 61: sfo_sok_r. 60: sfo_sok_r. 59: sfo_sok_r. 58: sfo_sok_r. 57: sfo_sok_r. 56: sfo_sok_r. 55: sfo_sok_r. 54: sfo_sok_r. 53: sfo_sok_r. 52: sfo_sok_r. 51: sfo_sok_r. 50: sfo_sok_r. 49: sfo_sok_r. 48: sfo_sok_r. 47: sfo_sok_r. 46: sfo_sok_r. 45: sfo_sok_r. 44: sfo_sok_r. 43: sfo_sok_r. 42: sfo_sok_r. 41: sfo_sok_r. 40: sfo_sok_r. 39: sfo_sok_r. 38: sfo_sok_r. 37: sfo_sok_r. 36: sfo_sok_r. 35: sfo_sok_r. 34: sfo_sok_r. 33: sfo_sok_r. 32: sfo_sok_r. 31: sfo_sok_r. 30: sfo_sok_r. 29: sfo_sok_r. 28: sfo_sok_r. 27: sfo_sok_r. 26: sfo_sok_r. 25: sfo_sok_r. 24: sfo_sok_r. 23: sfo_sok_r. 22: sfo_sok_r. 21: sfo_sok_r. 20: sfo_sok_r. 19: sfo_sok_r. 18: sfo_sok_r. 17: sfo_sok_r. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    all: try sh_rd.
    3-11: try sh_sep.
    1-2: try sh_sep.
    5-7: try side.
    1-4: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-EN4" G end.
    exists R1, (wst8 M FA (en_craw ZP S NF flush FK ao ai)).
    split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EN4" T end; fail]|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (23%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (5%bv : reg) as A; rewrite A; rgv|].
    split; [fr_done Hfr|].
    clear HR Hfr Hinv Hms C32 C8 C80 C88 C368 ZZ ZS WF Rf Rz Rs Rzsh Rsh AmF AmZ AmS DZF DSF DZS
          H9 H18 H25 H23 H10 H11 H17 H7.
    split.
    { apply (wst8_agree _ M M FA 24 536); [apply agree_out_refl | lia | lia | vm_compute; reflexivity]. }
    split; [intros x Hx; apply wst8_grows; exact Hx|].
    split.
    { pose proof (wst8_cells (en_craw ZP S NF flush FK ao ai) M FA ltac:(lia) ltac:(lia)
                    ltac:(vm_compute; reflexivity)) as W.
      rewrite (en_craw_cslots ZP S NF flush FK ao ai Hfl) in W at 1.
      rewrite Forall_forall in W. intros o c Hin. exact (W (o, c) Hin). }
    intros o x Ho Hc. cbn [In] in Ho.
    repeat (destruct Ho as [Ho|Ho];
              [subst o; apply wst8_keep; [exact Hc | lia | lia | lia | lia | vm_compute; reflexivity]|]).
    contradiction.
  Qed.
End En4.
End FXG.
