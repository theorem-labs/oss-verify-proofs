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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_10. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_11.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.


Local Ltac nrm_div := rewrite ?Z.div_mul by lia; try change (2 ^ 1) with 2.
Local Ltac obS_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; nrm_div;
  try symexF_acc.
Local Ltac obS_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  nrm_div;
  lazymatch goal with
  | |- context [_ / _] => try dlia
  | |- _ => try (split; [lia|]); try (split; [lia|]); symex_auto
  end.
Local Ltac obS_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div;
  first [ assumption | symex_read_auto | symex_auto ].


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
Local Ltac obK_acc := first [ solve [ ob_keep; obS_acc ] | obS_acc ].
Local Ltac obK_sok := first [ solve [ ob_keep; obS_sok ] | obS_sok ].


Local Ltac obS_sok1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  nrm_div;
  lazymatch goal with
  | |- context [_ / _] => try dlia
  | |- _ => try (split; [lia|]); try (split; [lia|]); symex_auto
  end.
Local Ltac obS1 := first [ solve [ ob_keep; obS_sok1 ] | obS_sok1 ].


Local Ltac obT := lazymatch goal with |- ?G => change (@id Prop G) end.
Local Ltac obGA := lazymatch goal with |- @id Prop ?G => change G;
  first [ solve [ ob_keep; cbv beta iota; symex_cbn; nrm_div; symexF_acc ] | (cbv beta iota; symex_cbn; nrm_div; try symexF_acc) ] end.
Local Ltac obGS := lazymatch goal with |- @id Prop ?G => change G; lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end end.
Local Ltac obGC := lazymatch goal with |- @id Prop ?G => change G;
  first [ assumption | solve [ ob_keep; symex_auto ] | symex_read_auto | symex_auto ] end.

 
Lemma huff_upd : forall c h, 0 <= c ->
  Z.land ((if c <? 1 then 1 else 0) + -1) (Z.land (c + -1) h + c) = (if negb (c =? 0) then Z.land h (c - 1) + c else 0).
Proof.
  intros c h Hc. destruct (Z.eqb_spec c 0) as [->|Hne]; cbn [negb].
  - reflexivity.
  - rewrite (proj2 (Z.ltb_ge c 1)) by lia. rewrite Z.add_0_l, Z.land_m1_l, (Z.land_comm (c + -1) h).
    replace (c + -1) with (c - 1) by lia. reflexivity.
Qed.
 
Lemma huff_upd_both : forall c h, 0 <= c < 2 ^ 15 -> 0 <= h < 2 ^ 16 ->
  Z.land ((if c <? 1 then 1 else 0) + -1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 (Z.land (c + -1) h + c)) = (if negb (c =? 0) then Z.land h (c - 1) + c else 0).
Proof.
  intros c h Hc Hh.
  assert (L : 0 <= Z.land (c + -1) h <= h).
  { destruct (Z.eq_dec c 0) as [->|Hne].
    - change (0 + -1) with (-1). rewrite Z.land_m1_l. lia.
    - split; [apply Z.land_nonneg; right; lia | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.land_le_r; lia]. }
  rewrite szwrap32_small by lia. apply huff_upd. lia.
Qed.
 
Lemma low_sx_eq : forall a low, 0 <= a < 2 ^ 31 -> (low = 4294967295 \/ 0 <= low < 2 ^ 32) -> a = low ->
  a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.lowv low mod 2 ^ 64) mod 2 ^ 64.
Proof.
  intros a low Ha Hl E. subst a. unfold lowv.
  destruct (Z.eqb_spec low 4294967295) as [E1|E1]; cbv iota; [exfalso; subst low; lia|].
  destruct Hl as [Hl|Hl]; [exfalso; exact (E1 Hl)|].
  rewrite (Z.mod_small low) by lia. rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma low_sx_ne : forall a low, 0 <= a < 2 ^ 31 -> (low = 4294967295 \/ 0 <= low < 2 ^ 32) -> a <> low ->
  a <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.lowv low mod 2 ^ 64) mod 2 ^ 64.
Proof.
  intros a low Ha Hl E. unfold lowv. destruct (Z.eqb_spec low 4294967295) as [E1|E1]; cbv iota.
  - change (szwrap 32 (-1 mod 2 ^ 64) mod 2 ^ 64) with (2 ^ 64 - 1). lia.
  - destruct Hl as [Hl|Hl]; [exfalso; exact (E1 Hl)|].
    rewrite (Z.mod_small low) by lia. destruct (Z.lt_ge_cases low (2 ^ 31)) as [Hs|Hb].
    + rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. exact E.
    + unfold szwrap. change (32 - 1) with 31.
      rewrite <- (Z.mod_unique_pos (low + 2 ^ 31) (2 ^ 32) 1 (low - 2 ^ 31)) by lia.
      rewrite <- (Z.mod_unique_pos (low - 2 ^ 31 - 2 ^ 31) (2 ^ 64) (-1) (low - 2 ^ 32 + 2 ^ 64)) by lia.
      lia.
Qed.
 
Lemma div_sym : forall s, (s * 2 ^ 32 + 4294967296) / 2 ^ 31 = (s + 1) * 2.
Proof.
  intros s. replace (s * 2 ^ 32 + 4294967296) with ((s + 1) * 2 * 2 ^ 31) by lia.
  apply Z.div_mul. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition itC12: cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAUS.f_inflate_table + 0x9cc)); (addr! (AddrAUS.f_inflate_table + 0xbf8))] [].
Definition itC12s : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAUS.f_inflate_table + 0x728)); (addr! (AddrAUS.f_inflate_table + 0x9e4))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).
 
Local Notation SVt st := ((64, 8%nat, (t_len st - t_drop st) * 256) :: SVm st).
Local Notation SVu st :=
  ((64, 8%nat, (t_len st - t_drop st) * 256)
     :: SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st + 1)).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B.
 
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
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | unfold szwrap; mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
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
Local Ltac ms_destr HS := destruct HS as (S6 & S5 & S29 & S1).
 
Local Ltac nz_xor :=
  lazymatch goal with
  | |- Z.lxor _ _ <> 0 =>
      rewrite ?(proj2 (Z.ltb_lt 0 _)) by lia; rewrite (proj2 (Z.ltb_ge _ 1)) by lia; cbv; discriminate
  end.
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.
 
Local Ltac lens_rd Clens i :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?mm (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
      eapply (u16_read_at sg mm (S + 168) 320 (arr_get lens) i a v Clens);
        [lia | apply Hblens; lia | try change (2 ^ 1) with 2; lia | reflexivity]
  end.

 
Lemma ITM_sym_store : forall CB m cnt wk tb nxt bt' x used low curr sym v a bs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItMemA.ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.SVM S F root ty used low curr sym) ->
  a = s1 + 104 -> bs = Z_to_le_bytes 8 v ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItMemA.ITMEM M0 S pb F s1 CB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) bs) cnt wk tb nxt bt' ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.SVM S F root ty used low curr v).
Proof using B.
  intros CB m cnt wk tb nxt bt' x used low curr sym v a bs H Ea Eb.
  exact (ITM_slot_rep B CB m cnt wk tb nxt bt' _ 104 v a bs H Ea Eb eq_refl eq_refl ltac:(lia) ltac:(lia)).
Qed.



Local Ltac sh_isZ T := lazymatch T with | amem_rng _ _ => idtac | _ => ob_isZ T end.
Local Ltac sh_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif sh_isZ T then fail else clear H
         end.
Local Ltac sh_sepk := first [ solve [ sh_keep; sh_sep ] | sh_sep ].
 
Local Ltac ct_sw2 Clens w' st HS16 :=
  try side; try sh_rd; try sh_sepk; try symex_read_auto; try lens_rd Clens (lo + w'); try cell_rd; try nz_xor;
  try (lazymatch goal with |- ?x mod 2 = 0 =>
         first [ replace x with (S + 2 * (404 + (t_sym st + 1))) by lia
               | replace x with (S + 2 * (84 + lo + w')) by lia ];
         apply (mod2_of_mod16_both _ _ HS16) end);
  guards; try symexF_acc.
 
Local Ltac ct_sw2a Clens w' st HS16 :=
  try side; try sh_rd; try sh_sepk; try symex_read_auto; try lens_rd Clens (lo + w'); try cell_rd; try nz_xor;
  try (lazymatch goal with |- ?x mod 2 = 0 =>
         first [ replace x with (S + 2 * (404 + (t_sym st + 1))) by lia
               | replace x with (S + 2 * (84 + lo + w')) by lia ];
         apply (mod2_of_mod16_both _ _ HS16) end).
Local Ltac ct_sw2b := guards; try symexF_acc.


Lemma blk_CT : forall st regs m tb,
  KM regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_10.MSRk S st regs -> IM65 m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) tb NXT bt (SVt st) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_incr2 st) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_incr2 st < 2 ^ 15 ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st < 288 -> 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_len st <= 15 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_huff st < 65536 -> 1 <= mx <= 15 ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_c st = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_len st <> mx ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st + 1 < 288 /\ 0 <= lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st + 1) < 320) ->
  exists R m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8f0)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_brk X st then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0xbf8)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x9cc)) : word)) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ IM65 m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_count st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_work st) tb NXT bt (SVu st)
   /\ KM R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_sym st + 1) * 2 ^ 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_huff st)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_drop st) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 1384 + 4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.t_next st)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_len X st)
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [6; 7; 10; 11; 12; 16; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hlo Hpb Hs1.
  fpi_facts FPI.
  intros st regs m tb HK HSt HM H11 Hi Hsym Hl Hh Hmx Hnext.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof (ib_amF _ _ _ _ _ _ _ _ B) as AmF.
  pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof (ITM_lens B _ _ _ _ _ _ _ HM) as Clens.
  pose proof HM as HM'. destruct HM' as (_ & _ & Cw & Lw & Bw & _ & _ & _ & Cc & Lc & Bc & _ & _ & Fs).
  unfold fcells in Fs. apply Forall_cons_iff in Fs as [C64 Fs].
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & _ & _ & _ & _ & C80 & _ & _ & C104 & C112 & _).
  assert (HSVin : SVin (SVt st)) by (apply SVin_b; reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_count, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_brk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_len, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_sym. fold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_c st) in *.
  cbn [x_max x_lens x_lens_ofs itm_ctx]. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.wrap32_small (t_sym st + 1)) by lia.
  set (c := arr_get (t_count st) (t_len st)) in *.
  assert (Hc : 0 <= c < 65536) by (apply Bc; lia).
  assert (Etc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_c st = wrap16 (c - 1)) by reflexivity.
  pose proof (wrap16_range (c - 1)) as Wc. change (2 ^ 16) with 65536 in Wc.
  pose proof HS as (HS0 & HS1 & HS16).
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_c st) 0) as [E0|E0]; [destruct (Z.eqb_spec (t_len st) mx) as [El|El] |];
    cbn [andb negb].
  all: match goal with
       | E : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_c _ = 0 |- _ => assert (C1 : c = 1) by (rewrite Etc, wrap16_mod in E; mlia)
       | E : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_c _ <> 0 |- _ => assert (C1 : c <> 1) by (intros Ec1; apply E; rewrite Etc, Ec1; reflexivity)
       end.
  -  
    try set (DFs := (F + 160 <= s1 \/ s1 + 256 <= F)) in HdFs; try set (DSs := (s1 + 256 <= S \/ S + 7176 <= s1)) in HdSs; try set (DSF := (F + 160 <= S \/ S + 7176 <= F)) in HdSF; try set (DPB := (pb = S + 136 \/ pb = S + 140)) in Hpb.
    symexF_open s6a_segs itC12 60%nat [false; false; false; false; true]
      [RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 40%nat)]
      [(6, EVar 32%nat); (24, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (29, EVar 36%nat);
       (15, EVar 37%nat); (9, EVar 44%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (40%nat, 2^16);
       (43%nat, 2^64); (44%nat, 2^63)]
      NoRegions [t_len st; F + 32; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_incr2 st; t_sym st; t_huff st; mx; 0; 0; c; 0; 0; 2 ^ 64 - 1 - (F + 32); s1]
      NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x8f0)) : word) m s6a_rom) R HR Hfr Hms.
     
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
     
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div; obT).
    9: obGC.
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try subst DFs. all: try subst DSs. all: try subst DSF. all: try subst DPB.
    all: try side. all: try sh_rd. all: try sh_sep. all: try symex_read_auto. all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-B" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply ITM_sym_store; [eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ] | lia | reflexivity].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (30%bv : reg)|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
            first [rewrite huff_upd by lia | rewrite huff_upd_both by lia]; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S1|]. split; [keep Hfr S6|].
    fr_weak Hfr.
  -  
    destruct (Hnext E0 El) as (Hs1' & Hli).
    set (w' := arr_get (t_work st) (t_sym st + 1)) in *.
    assert (Hw' : 0 <= w' < 65536) by (apply Bw; lia).
    assert (Hl' : 0 <= arr_get lens (lo + w') < 65536) by (apply Hblens; lia).
    try set (DFs := (F + 160 <= s1 \/ s1 + 256 <= F)) in HdFs; try set (DSs := (s1 + 256 <= S \/ S + 7176 <= s1)) in HdSs; try set (DSF := (F + 160 <= S \/ S + 7176 <= F)) in HdSF; try set (DPB := (pb = S + 136 \/ pb = S + 140)) in Hpb.
    symexF_open s6a_segs itC12 80%nat
      [false; false; false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 40%nat); RVal (EVar 45%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat)]
      [(6, EVar 32%nat); (24, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (29, EVar 36%nat);
       (15, EVar 37%nat); (21, EVar 38%nat); (22, EVar 39%nat); (9, EVar 44%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (38%nat, 2^63);
       (39%nat, 2^63); (40%nat, 2^16); (41%nat, 2^16); (42%nat, 2^16); (43%nat, 2^64); (44%nat, 2^63); (45%nat, 2^64)]
      NoRegions [t_len st; F + 32; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_incr2 st; t_sym st; t_huff st; mx; S + 808; S + 168 + 2 * lo; c; w';
                 arr_get lens (lo + w'); 2 ^ 64 - 1 - (F + 32); s1; 2 ^ 64 - 1 - (S + 808)] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x8f0)) : word) m s6a_rom) R HR Hfr Hms.
     
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    16: obGA.
    15: obGA.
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
    13: obGS.
    12: obGS.
    11: obGS.
    10: obGS.
    9: obGS.
    8: obGS.
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
     
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div; obT).
    31: obGC.
    30: obGC.
    29: obGC.
    28: obGC.
    27: obGC.
    26: obGC.
    25: obGC.
    24: obGC.
    23: obGC.
    22: obGC.
    21: obGC.
    20: obGC.
    19: obGC.
    18: obGC.
    17: obGC.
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
    all: try subst DFs. all: try subst DSs. all: try subst DSF. all: try subst DPB.
    all: rewrite ?div_sym. all: try change (2 ^ 1) with 2.
    

    19: ct_sw2 Clens w' st HS16.
    18: ct_sw2 Clens w' st HS16.
    17: ct_sw2 Clens w' st HS16.
    16: ct_sw2 Clens w' st HS16.
    15: ct_sw2 Clens w' st HS16.
    14: ct_sw2 Clens w' st HS16.
    13: ct_sw2 Clens w' st HS16.
    12: ct_sw2 Clens w' st HS16.
    11: ct_sw2 Clens w' st HS16.
    10: ct_sw2 Clens w' st HS16.
    9: ct_sw2 Clens w' st HS16.
    8: ct_sw2 Clens w' st HS16.
    7: ct_sw2 Clens w' st HS16.
    6: ct_sw2 Clens w' st HS16.
    5: ct_sw2 Clens w' st HS16.
    4: ct_sw2 Clens w' st HS16.
    3: ct_sw2 Clens w' st HS16.
    2: ct_sw2a Clens w' st HS16.
    2: ct_sw2b.
    1: ct_sw2 Clens w' st HS16.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-C" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply ITM_sym_store; [eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ] | lia | reflexivity].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (30%bv : reg)|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
            first [rewrite huff_upd by lia | rewrite huff_upd_both by lia]; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S1|]. split; [rg HR (6%bv : reg)|].
    fr_weak Hfr.
  -  
    try set (DFs := (F + 160 <= s1 \/ s1 + 256 <= F)) in HdFs; try set (DSs := (s1 + 256 <= S \/ S + 7176 <= s1)) in HdSs; try set (DSF := (F + 160 <= S \/ S + 7176 <= F)) in HdSF; try set (DPB := (pb = S + 136 \/ pb = S + 140)) in Hpb.
    symexF_open s6a_segs itC12 60%nat [false; false; false; true]
      [RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 40%nat)]
      [(6, EVar 32%nat); (24, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (29, EVar 36%nat);
       (15, EVar 37%nat); (9, EVar 44%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (40%nat, 2^16);
       (43%nat, 2^64); (44%nat, 2^63)]
      NoRegions [t_len st; F + 32; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.tr_incr2 st; t_sym st; t_huff st; mx; 0; 0; c; 0; 0; 2 ^ 64 - 1 - (F + 32); s1]
      NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x8f0)) : word) m s6a_rom) R HR Hfr Hms.
     
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
     
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div; obT).
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try subst DFs. all: try subst DSs. all: try subst DSF. all: try subst DPB.
    all: try side. all: try sh_rd. all: try sh_sep. all: try symex_read_auto. all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-A" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply ITM_sym_store; [eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ] | lia | reflexivity].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (30%bv : reg)|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
            first [rewrite huff_upd by lia | rewrite huff_upd_both by lia]; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S1|]. split; [keep Hfr S6|].
    fr_weak Hfr.
Qed.



Lemma blk_SBC : forall regs m h len low,
  KM regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw h -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (s1 + 88) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.lowv low) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (s1 + 32) 8 (2 ^ root - 1) ->
  0 <= h < 2 ^ 16 -> 0 <= len <= 15 -> 1 <= root <= 15 ->
  (low = 4294967295 \/ 0 <= low < 2 ^ 32) ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x9cc)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if (root <? len) && negb (Z.land h (2 ^ root - 1) =? low)
              then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x9e4)) : word)
              else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x728)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.It6a_7.lowv low)
   /\ (root < len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.land h (2 ^ root - 1)))
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [7; 10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using FPI Hs1.
  fpi_facts FPI.
  intros regs m h len low HK H29 H6 C88 C32 Hh Hl Hr Hlow.
  assert (P : 1 <= 2 ^ root <= 2 ^ 15) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (La : 0 <= Z.land h (2 ^ root - 1) <= 2 ^ root - 1)
    by (split; [apply Z.land_nonneg; left; lia | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.land_le_r; lia]).
  assert (Lv : 0 <= lowv low mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  pose proof HK as HK'. km_destr HK.
  destruct (Z.ltb_spec root len) as [Er|Er]; cbn [andb].
  - destruct (Z.eqb_spec (Z.land h (2 ^ root - 1)) low) as [Eq|Eq]; cbn [negb].
    + pose proof (low_sx_eq (Z.land h (2 ^ root - 1)) low ltac:(lia) Hlow Eq) as G.
      symexF s6a_segs itC12s 20%nat [false; true] [RVal (EVar 36%nat); RVal (EVar 35%nat)]
        [(14, EVar 32%nat); (6, EVar 33%nat); (29, EVar 34%nat); (9, EVar 37%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^16); (35%nat, 2^16); (36%nat, 2^64); (37%nat, 2^63)] NoRegions
        [root; len; h; 2 ^ root - 1; lowv low mod 2 ^ 64; s1] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x9cc)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: try symexF_acc.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SBC-LEFT-E" G end.
      exists R. split; [exact Hms|].
      split; [symex_reg HR (11%bv : reg) as A11; rewrite A11; apply zw_mod|].
      split; [intros _; rg HR (7%bv : reg) | fr_weak Hfr].
    + pose proof (low_sx_ne (Z.land h (2 ^ root - 1)) low ltac:(lia) Hlow Eq) as G.
      symexF s6a_segs itC12s 20%nat [false; false] [RVal (EVar 36%nat); RVal (EVar 35%nat)]
        [(14, EVar 32%nat); (6, EVar 33%nat); (29, EVar 34%nat); (9, EVar 37%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^16); (35%nat, 2^16); (36%nat, 2^64); (37%nat, 2^63)] NoRegions
        [root; len; h; 2 ^ root - 1; lowv low mod 2 ^ 64; s1] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x9cc)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: try symexF_acc.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SBC-LEFT-N" G end.
      exists R. split; [exact Hms|].
      split; [symex_reg HR (11%bv : reg) as A11; rewrite A11; apply zw_mod|].
      split; [intros _; rg HR (7%bv : reg) | fr_weak Hfr].
  - symexF s6a_segs itC12s 20%nat [true] [RVal (EVar 36%nat)]
      [(14, EVar 32%nat); (6, EVar 33%nat); (9, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 16); (36%nat, 2^64); (37%nat, 2^63)]
      NoRegions [root; len; 0; 0; lowv low mod 2 ^ 64; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x9cc)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SBC-LEFT-R" G end.
    exists R. split; [exact Hms|].
    split; [symex_reg HR (11%bv : reg) as A11; rewrite A11; apply zw_mod|].
    split; [intros; lia | fr_weak Hfr].
Qed.
End Walk.
End FXG.
