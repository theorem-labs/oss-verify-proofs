(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate It6a_9 to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_itab_pure.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Rod6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_8.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 


Local Ltac acc_base x := lazymatch x with | ?v + _ => acc_base v | ?v - _ => acc_base v | ?v => v end.
Local Ltac acc_lit z := lazymatch z with | Zpos _ => idtac | Z0 => idtac end.


Local Ltac dlia :=
  repeat match goal with
         | |- context [?X / ?d] =>
             lazymatch d with 2 ^ _ => idtac | Zpos _ => idtac end;
             lazymatch X with context [_ / _] => fail | _ => idtac end;
             generalize (Z.div_mod X d ltac:(lia)) (Z.mod_pos_bound X d ltac:(lia));
             generalize (X mod d); generalize (X / d); intros
         end;
  lia.
Local Ltac acc_side := lazymatch goal with |- context [_ / _] => dlia | |- _ => lia end.
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        first [ match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in is_var b; lazymatch X with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in acc_lit b;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end ]
    | zw ?A =>
        first [ match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in is_var b; lazymatch A with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in acc_lit b;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end ]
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
Local Ltac obF_acc0 :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
 
Local Ltac ob_isZ T :=
  lazymatch T with
  | ?A /\ ?B => ob_isZ A; ob_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | rng _ _ _ => idtac
  end.
Local Ltac ob_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif ob_isZ T then fail else clear H
         end.
Local Ltac obF_acc := first [ solve [ ob_keep; obF_acc0 ] | obF_acc0 ].


Local Ltac obA1 :=
  first [ solve [ ob_keep; cbv beta iota; symex_cbn; symexF_acc ] | (cbv beta iota; symex_cbn; try symexF_acc) ].
Local Ltac obS1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.


Local Ltac obT := lazymatch goal with |- ?G => change (@id Prop G) end.
Local Ltac obGA := lazymatch goal with |- @id Prop ?G => change G; obA1 end.
Local Ltac obGS := lazymatch goal with |- @id Prop ?G => change G; lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end end.
Local Ltac obGC := lazymatch goal with |- @id Prop ?G => change G; symex_auto end.

 
Definition hd_op (ty : codetype) (wk : arr) (w : Z) : Z :=
  if w + 1 <? it_match ty then 0 else if it_match ty <=? w then it_extra ty wk (w - it_match ty) else 96.
Definition hd_val (ty : codetype) (wk : arr) (w : Z) : Z :=
  if w + 1 <? it_match ty then w else if it_match ty <=? w then it_base ty wk (w - it_match ty) else 0.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma sh2_byte : forall (M : word -> option byte) (P len x : Z),
  shz s6a_segs M P len -> 0 <= P -> 0 < len -> P + len <= 2 ^ 60 -> P <= x -> x + 2 <= P + len -> x mod 2 = 0 ->
  exists k, 0 <= k < 8 /\ (k = 0 \/ x mod 2 ^ 3 + 1 < k)
    /\ exists bs, rdn s6a_segs M (zw (x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof using.
  intros M P len x H HP Hl HT Hx1 Hx2 He.
  destruct (sh_byte s6a_segs M P len (x + 1) H HP Hl HT ltac:(lia)) as (k & Hk & Hok & Hrd).
  assert (E : (x + 1) / 2 ^ 3 = x / 2 ^ 3) by (change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
  rewrite E in Hrd. exists k. split; [exact Hk|]. split; [|exact Hrd].
  destruct Hok as [Hk0|(Hk1 & Hk2)]; [left; exact Hk0|right].
  change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
Qed.

Definition itC9 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAUS.f_inflate_table + 0x804)); (addr! (AddrAUS.f_inflate_table + 0x78c))] [].
Definition itC9x : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAUS.f_inflate_table + 0x804))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).
Local Notation NXT := (S + 1384 + 4 * nx).


Definition MSRj (Sx : Z) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.ItSt) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_len st - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_drop st) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_len st) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_drop st)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_huff st) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Sx + 1384 + 4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_next st).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
 
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
 
Local Ltac rgx HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal;
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?Z.mod_small by lia; first [lia | mlia].
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.
Local Ltac km_destr HK :=
  destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K27 & K14 & K15 & K13 & K8 & K18 & K26 & K3 & K4).
Local Ltac ms_destr HS := destruct HS as (S10 & S12 & S6 & S5 & S29 & S1).
Local Ltac mj_destr HS := destruct HS as (S12 & S6 & S5 & S29 & S1).
Local Ltac sv_destr Fs :=
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs)
    as (C16 & C24 & C32 & C40 & C48 & C56 & C72 & C80 & C88 & C96 & C104 & C112 & C120 & C144).
 
Local Ltac rgv HR q :=
  let A := fresh "A" in symex_reg HR q as A; rewrite A; first [reflexivity | f_equal; first [lia | brc | mlia]].
 
Local Ltac nz_xor :=
  lazymatch goal with
  | |- Z.lxor _ _ <> 0 => rewrite (proj2 (Z.ltb_ge _ _)) by lia; cbv; discriminate
  end.
 
Local Ltac lo_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = arr_get ?A ?j mod 2 ^ 8 =>
      match goal with
      | H : cells sg m ?P 2 2%nat ?n (arr_get A) |- _ =>
          replace a with (P + 2 * j) by lia; apply cell2_lo_byte; apply H; lia
      end
  end.
Local Ltac keep_all Hfr :=
  repeat split; match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity end; assumption.

 
Lemma ITM_shz : forall CB m cnt wk tb nxt bt' SV P len,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> amem_rng P len -> 0 <= P -> 0 < len ->
  shz s6a_segs M0 P len -> shz s6a_segs m P len.
Proof using B.
  intros CB m cnt wk tb nxt bt' SV P len H HP HP0 Hl H0.
  exact (shz_agree s6a_segs _ M0 m P len HP0 Hl (ITM_agree _ _ _ _ _ _ _ H) (ITW_apart B P len HP Hl) H0).
Qed.
Lemma ITM_shz0 : forall CB m cnt wk tb nxt bt' SV P len,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> amem_rng P len -> 0 < len ->
  shz0 s6a_segs M0 P len -> shz0 s6a_segs m P len.
Proof using B.
  intros CB m cnt wk tb nxt bt' SV P len H HP Hl H0.
  exact (shz0_agree s6a_segs _ M0 m P len (ITM_agree _ _ _ _ _ _ _ H) (ITW_apart B P len HP Hl) H0).
Qed.



Lemma blk_HD0 : forall st regs m,
  KM regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.MSR S st regs ->
  IM65 m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_tbl st) NXT bt (SVm st) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st < 288 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x74c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st) + 1 <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty) || negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st))
              then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x804)) : word)
              else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x78c)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KM R /\ MSRj S st R
   /\ ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st) + 1 <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty) || negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st)) = true ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hd_op ty (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st)) mod 2 ^ 8)
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hd_val ty (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st))))
   /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st) ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty))
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [7; 10; 11; 16]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  intros st regs m HK HSt HM Hsym.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof HM as HM'. destruct HM' as (_ & _ & Cw & Lw & Bw & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  sv_destr Fs.
  unfold hd_op, hd_val.
  set (w := arr_get (t_work st) (t_sym st)) in *.
  assert (Hw : 0 <= w < 65536) by (apply Bw; lia).
  assert (Hm : 0 <= it_match ty <= 257) by (destruct ty; cbn; lia).
  pose proof HS as (HS0 & HS1 & HS16).
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  destruct (Z.ltb_spec (w + 1) (it_match ty)) as [EA|EA]; [| destruct (Z.leb_spec (it_match ty) w) as [EB|EB]];
    cbn [orb negb].
  - symexF_open s6a_segs itC9 20%nat [false; false; false] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(10, EVar 32%nat); (9, EVar 33%nat); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^16); (35%nat, 2^9)] NoRegions
      [S + 808 + t_sym st * 2; s1; w; it_match ty] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x74c)) : word) m s6a_rom) R HR Hfr Hms.
     
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    8: obGA.
    7: obGA.
    6: obGA.
     
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
     
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try side. all: try sh_rd. all: try symex_read_auto. all: try cell_rd.
    all: try (lazymatch goal with |- ?x mod 2 ^ 1 = 0 =>
                replace x with (S + 2 * (404 + t_sym st)) by lia; apply (mod2_of_mod16_both _ _ HS16) end).
    all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HD0-LEFT-A" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [unfold MSRj; keep_all Hfr|].
    split; [intros _; split; [rgv HR (7%bv : reg) | rgv HR (10%bv : reg)]|]. split; [intros; lia|]. fr_weak Hfr.
  - symexF_open s6a_segs itC9 20%nat [false; false; true; true] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(10, EVar 32%nat); (9, EVar 33%nat); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^16); (35%nat, 2^9)] NoRegions
      [S + 808 + t_sym st * 2; s1; w; it_match ty] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x74c)) : word) m s6a_rom) R HR Hfr Hms.
     
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    8: obGA.
    7: obGA.
    6: obGA.
     
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
     
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try side. all: try sh_rd. all: try symex_read_auto. all: try cell_rd.
    all: try (lazymatch goal with |- ?x mod 2 ^ 1 = 0 =>
                replace x with (S + 2 * (404 + t_sym st)) by lia; apply (mod2_of_mod16_both _ _ HS16) end).
    all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HD0-LEFT-B" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [unfold MSRj; keep_all Hfr|].
    split; [intros Hc; discriminate|]. split; [intros _; split; [rgv HR (10%bv : reg) | rgv HR (16%bv : reg)]|]. fr_weak Hfr.
  - symexF_open s6a_segs itC9 20%nat [false; false; true; false] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
      [(10, EVar 32%nat); (9, EVar 33%nat); (20, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^16); (35%nat, 2^9)] NoRegions
      [S + 808 + t_sym st * 2; s1; w; it_match ty] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x74c)) : word) m s6a_rom) R HR Hfr Hms.
     
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    8: obGA.
    7: obGA.
    6: obGA.
     
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
     
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try side. all: try sh_rd. all: try symex_read_auto. all: try cell_rd.
    all: try (lazymatch goal with |- ?x mod 2 ^ 1 = 0 =>
                replace x with (S + 2 * (404 + t_sym st)) by lia; apply (mod2_of_mod16_both _ _ HS16) end).
    all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HD0-LEFT-C" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [unfold MSRj; keep_all Hfr|].
    split; [intros _; split; [rgv HR (7%bv : reg) | rgv HR (10%bv : reg)]|]. split; [intros; lia|]. fr_weak Hfr.
Qed.

 
Local Ltac hdx_side :=
  rewrite ?Z.div_mul by lia; try change (2 ^ 1) with 2;
  first [ side | sh_rd | lo_rd | symex_read_auto | cell_rd
        | match goal with H : exists bs, rdn _ _ _ 1 = Some bs /\ bytes_le_to_Z bs = ?k
                          |- exists bs, rdn _ _ _ 1 = Some bs /\ bytes_le_to_Z bs = ?k => exact H end
        | apply Z.mod_pos_bound; lia
        | nz_xor
        | idtac ].
Local Ltac hdx_post R HK' HR Hfr Hms :=
  exists R; split; [exact Hms|]; split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|];
  split; [unfold MSRj; keep_all Hfr|];
  split; [rgv HR (7%bv : reg)|]; split; [rgv HR (10%bv : reg)|]; fr_weak Hfr.



Lemma blk_HDX : forall st regs m,
  KM regs -> MSRj S st regs -> IM65 m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_tbl st) NXT bt (SVm st) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st < 288 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st) - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ItableModel.it_ext_len ty 288 ->
  (ty = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CODES -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st) < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.it_match ty) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Rod6a.rod6a_clear m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.LBASE_A 62 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.LEXT_A 62 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.DBASE_A 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.DEXT_A 64 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x78c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x804)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ KM R /\ MSRj S st R
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hd_op ty (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st)) mod 2 ^ 8)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hd_val ty (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st)))
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [7; 10; 11; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  intros st regs m HK HSt HM Hsym Hge Hext HcB H10 H16 Hrod Hlb Hle Hdb Hde.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof HM as HM'. destruct HM' as (_ & _ & Cw & Lw & Bw & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  sv_destr Fs.
  assert (EL1 : LBASE_A = AddrAUS.d_inflate_table__lbase) by reflexivity. assert (EL2 : LEXT_A = AddrAUS.d_inflate_table__lext) by reflexivity.
  assert (ED1 : DBASE_A = AddrAUS.d_inflate_table__dbase) by reflexivity. assert (ED2 : DEXT_A = AddrAUS.d_inflate_table__dext) by reflexivity.
  unfold hd_op, hd_val.
  set (w := arr_get (t_work st) (t_sym st)) in *.
  assert (Hw : 0 <= w < 65536) by (apply Bw; lia).
  rewrite (proj2 (Z.ltb_ge (w + 1) (it_match ty))) by lia. rewrite (proj2 (Z.leb_le (it_match ty) w)) by lia.
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. mj_destr HSt.
  destruct ty; cbn [it_match it_ext_len it_extra it_base BSA EXA tflA] in *.
  -  
    exfalso. specialize (HcB eq_refl). lia.
  -  
    pose proof (lext6a_cells m Hrod) as Cle. pose proof (lbase6a_cells m Hrod) as Clb.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.lext_range (w - 257) ltac:(lia)) as Bx1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.lbase_range (w - 257) ltac:(lia)) as Bx2.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.lext_range as Rle. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.lbase_range as Rlb.
    destruct (sh2_byte m LEXT_A 62 (LEXT_A + (w - 257) * 2) Hle ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(rewrite EL2; mlia)) as (k1 & Hk1 & Gk1 & Rk1).
    destruct (sh2_byte m LBASE_A 62 (LBASE_A + (w - 257) * 2) Hlb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(rewrite EL1; mlia)) as (k2 & Hk2 & Gk2 & Rk2).
    destruct (Z.eq_dec k1 0) as [Z1|Z1]; destruct (Z.eq_dec k2 0) as [Z2|Z2].
    + symexF_open s6a_segs itC9x 60%nat [false; false; false; false; false; false; false]
          [RVal (EVar 34%nat); RVal (ELit 1); RVal (EVar 35%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
           RVal (EVar 36%nat); RVal (EVar 37%nat)]
          [(9, EVar 32%nat); (20, ELit 2147450880); (10, EAdd (EVar 33%nat) (ELit 257)); (16, ELit 257)]
          [(32%nat, 2^63); (33%nat, 2^10); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^8); (37%nat, 2^16); (38%nat, 8);
           (39%nat, 8)]
          NoRegions [s1; w - 257; LEXT_A; LBASE_A; arr_get lext_a (w - 257) mod 2 ^ 8; arr_get lbase_a (w - 257); k1; k2]
          NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x78c)) : word) m s6a_rom) R HR Hfr Hms.
       
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      14: obGA.
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
       
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
       
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      14: obGC.
      13: obGC.
      12: obGC.
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
       
      7: (hdx_side; guards; try symexF_acc).
      6: (hdx_side; guards; try symexF_acc).
      5: (hdx_side; guards; try symexF_acc).
      4: (hdx_side; guards; try symexF_acc).
      3: (hdx_side; guards; try symexF_acc).
      2: (hdx_side; guards; try symexF_acc).
      1: (hdx_side; guards; try symexF_acc).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HDX-LEFT-L" G end.
      all: hdx_post R HK' HR Hfr Hms.
    + symexF_open s6a_segs itC9x 60%nat [false; false; false; false; false; false; true; true]
          [RVal (EVar 34%nat); RVal (ELit 1); RVal (EVar 35%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
           RVal (EVar 36%nat); RVal (EVar 37%nat)]
          [(9, EVar 32%nat); (20, ELit 2147450880); (10, EAdd (EVar 33%nat) (ELit 257)); (16, ELit 257)]
          [(32%nat, 2^63); (33%nat, 2^10); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^8); (37%nat, 2^16); (38%nat, 8);
           (39%nat, 8)]
          NoRegions [s1; w - 257; LEXT_A; LBASE_A; arr_get lext_a (w - 257) mod 2 ^ 8; arr_get lbase_a (w - 257); k1; k2]
          NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x78c)) : word) m s6a_rom) R HR Hfr Hms.
       
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      14: obGA.
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
       
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
       
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      15: obGC.
      14: obGC.
      13: obGC.
      12: obGC.
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
       
      8: (hdx_side; guards; try symexF_acc).
      7: (hdx_side; guards; try symexF_acc).
      6: (hdx_side; guards; try symexF_acc).
      5: (hdx_side; guards; try symexF_acc).
      4: (hdx_side; guards; try symexF_acc).
      3: (hdx_side; guards; try symexF_acc).
      2: (hdx_side; guards; try symexF_acc).
      1: (hdx_side; guards; try symexF_acc).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HDX-LEFT-L" G end.
      all: hdx_post R HK' HR Hfr Hms.
    + symexF_open s6a_segs itC9x 60%nat [false; false; false; false; false; true; true; false]
          [RVal (EVar 34%nat); RVal (ELit 1); RVal (EVar 35%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
           RVal (EVar 36%nat); RVal (EVar 37%nat)]
          [(9, EVar 32%nat); (20, ELit 2147450880); (10, EAdd (EVar 33%nat) (ELit 257)); (16, ELit 257)]
          [(32%nat, 2^63); (33%nat, 2^10); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^8); (37%nat, 2^16); (38%nat, 8);
           (39%nat, 8)]
          NoRegions [s1; w - 257; LEXT_A; LBASE_A; arr_get lext_a (w - 257) mod 2 ^ 8; arr_get lbase_a (w - 257); k1; k2]
          NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x78c)) : word) m s6a_rom) R HR Hfr Hms.
       
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      14: obGA.
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
       
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
       
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      15: obGC.
      14: obGC.
      13: obGC.
      12: obGC.
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
       
      8: (hdx_side; guards; try symexF_acc).
      7: (hdx_side; guards; try symexF_acc).
      6: (hdx_side; guards; try symexF_acc).
      5: (hdx_side; guards; try symexF_acc).
      4: (hdx_side; guards; try symexF_acc).
      3: (hdx_side; guards; try symexF_acc).
      2: (hdx_side; guards; try symexF_acc).
      1: (hdx_side; guards; try symexF_acc).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HDX-LEFT-L" G end.
      all: hdx_post R HK' HR Hfr Hms.
    + symexF_open s6a_segs itC9x 60%nat [false; false; false; false; false; true; true; true; true]
          [RVal (EVar 34%nat); RVal (ELit 1); RVal (EVar 35%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
           RVal (EVar 36%nat); RVal (EVar 37%nat)]
          [(9, EVar 32%nat); (20, ELit 2147450880); (10, EAdd (EVar 33%nat) (ELit 257)); (16, ELit 257)]
          [(32%nat, 2^63); (33%nat, 2^10); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^8); (37%nat, 2^16); (38%nat, 8);
           (39%nat, 8)]
          NoRegions [s1; w - 257; LEXT_A; LBASE_A; arr_get lext_a (w - 257) mod 2 ^ 8; arr_get lbase_a (w - 257); k1; k2]
          NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x78c)) : word) m s6a_rom) R HR Hfr Hms.
       
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      14: obGA.
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
       
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
       
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      16: obGC.
      15: obGC.
      14: obGC.
      13: obGC.
      12: obGC.
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
       
      9: (hdx_side; guards; try symexF_acc).
      8: (hdx_side; guards; try symexF_acc).
      7: (hdx_side; guards; try symexF_acc).
      6: (hdx_side; guards; try symexF_acc).
      5: (hdx_side; guards; try symexF_acc).
      4: (hdx_side; guards; try symexF_acc).
      3: (hdx_side; guards; try symexF_acc).
      2: (hdx_side; guards; try symexF_acc).
      1: (hdx_side; guards; try symexF_acc).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HDX-LEFT-L" G end.
      all: hdx_post R HK' HR Hfr Hms.
  -  
    pose proof (dext6a_cells m Hrod) as Cde. pose proof (dbase6a_cells m Hrod) as Cdb.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.dext_range (w - 0) ltac:(lia)) as Bx1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.dbase_range (w - 0) ltac:(lia)) as Bx2.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.dext_range as Rde. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.dbase_range as Rdb.
    symexF_open s6a_segs itC9x 60%nat [false; false; false; false; false; false; false]
      [RVal (EVar 34%nat); RVal (ELit 1); RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat);
       RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (20, ELit 2147450880); (10, EVar 33%nat); (16, ELit 0)]
      [(32%nat, 2^63); (33%nat, 2^10); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^8); (37%nat, 2^16)]
      NoRegions [s1; w - 0; DEXT_A; DBASE_A; arr_get dext_a (w - 0) mod 2 ^ 8; arr_get dbase_a (w - 0)]
      NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x78c)) : word) m s6a_rom) R HR Hfr Hms.
     
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    14: obGA.
    13: obGA.
    12: obGA.
    11: obGA.
    10: obGA.
    9: obGA.
    8: obGA.
    7: obGA.
    6: obGA.
     
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    9: obGS.
    8: obGS.
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
     
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    14: obGC.
    13: obGC.
    12: obGC.
    11: obGC.
    10: obGC.
    9: obGC.
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
     
    9: (hdx_side; guards; try symexF_acc).
    8: (hdx_side; guards; try symexF_acc).
    7: (hdx_side; guards; try symexF_acc).
    6: (hdx_side; guards; try symexF_acc).
    5: (hdx_side; guards; try symexF_acc).
    4: (hdx_side; guards; try symexF_acc).
    3: (hdx_side; guards; try symexF_acc).
    2: (hdx_side; guards; try symexF_acc).
    1: (hdx_side; guards; try symexF_acc).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "HDX-LEFT-D" G end.
    hdx_post R HK' HR Hfr Hms.
Qed.
End Walk.
End FXG.
