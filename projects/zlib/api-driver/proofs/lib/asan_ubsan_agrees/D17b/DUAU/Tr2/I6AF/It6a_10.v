From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_8.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma zaluw_m1u : forall op b, zaluw op 18446744073709551615 b = zaluw op (-1) b.
Proof using. intros op b. unfold zaluw. do 3 f_equal. all: try (apply zw_eqm; reflexivity). Qed.

Lemma land_low_high : forall a b n, 0 <= n -> 0 <= a < 2 ^ n -> Z.land a (b * 2 ^ n) = 0.
Proof using.
  intros a b n Hn Ha. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases i n) as [Hlt|Hge].
  - rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
  - rewrite <- (Z.mod_small a (2 ^ n)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma lor_low_high : forall a b n, 0 <= n -> 0 <= a < 2 ^ n -> Z.lor a (b * 2 ^ n) = a + b * 2 ^ n.
Proof using.
  intros a b n Hn Ha. pose proof (land_low_high a b n Hn Ha) as H.
  rewrite <- (Z.lxor_lor _ _ H). symmetry. apply Z.add_nocarry_lxor. exact H.
Qed.
Lemma pack_lor : forall op bits val, 0 <= op < 2 ^ 8 -> 0 <= bits < 2 ^ 8 -> 0 <= val < 2 ^ 16 ->
  Z.lor (val * 2 ^ 16) (Z.lor op (bits * 2 ^ 8)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_pack op bits val.
Proof using.
  intros op bits val Ho Hb Hv. unfold code_pack. rewrite !wrap8_mod, wrap16_mod.
  rewrite !Z.mod_small by lia.
  rewrite (lor_low_high op bits 8) by lia. rewrite Z.lor_comm.
  rewrite (lor_low_high (op + bits * 2 ^ 8) val 16) by lia. lia.
Qed.

Definition itC10a : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_inflate_table + 0x848))] [].
Definition itC10 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0x848)); (addr! (AddrAU.f_inflate_table + 0x8c8))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).

Local Notation SVt st := ((64, 8%nat, (t_len st - t_drop st) * 256) :: SVm st).
Local Notation NXT := (S + 1384 + 4 * nx).

Definition MSRk (Sx : Z) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.ItSt) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Sx + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st).
Local Notation HDv st := (Z.shiftr (t_huff st) (t_drop st)).
Local Notation INC st := (2 ^ (t_len st - t_drop st)).
Local Notation FIL st := (2 ^ t_curr st).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.

Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac zrw :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?zaluw_m1u; rewrite ?zaluw_srl_small by lia; rewrite ?zaluw_sll_m1 by lia;
  rewrite ?zaluw_sll_small by lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; apply zw_eqm; mlia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].

Local Ltac rgm HR q E := let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm; zrw; rewrite ?E;
  first [ lazymatch goal with |- ?x mod ?n = ?y mod ?n =>
            first [ replace x with y by ring; reflexivity
                  | replace x with (y + 1 * n) by ring; apply Z.mod_add; lia ] end
        | mlia ].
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
  | |- Z.lxor _ _ <> 0 => rewrite (proj2 (Z.ltb_ge _ _)) by lia; cbv; discriminate
  end.
Local Ltac keep_all Hfr :=
  repeat split; match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity end; assumption.
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

Lemma hd_bounds : forall st, 0 <= t_drop st -> 0 <= t_huff st < 65536 ->
  t_huff st / 2 ^ t_drop st = HDv st /\ 0 <= HDv st <= t_huff st.
Proof using HF HS HdFs HdSF HdSs Hs1.
  intros st Hd Hh. rewrite Z.shiftr_div_pow2 by lia. split; [reflexivity|].
  assert (1 <= 2 ^ t_drop st) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia].
Qed.

Lemma blk_RP0 : forall st regs m op val,
  KM regs -> MSRk S st regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) ->
  IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) NXT bt (SVm st) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw op -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw val -> 0 <= op < 2 ^ 8 -> 0 <= val < 2 ^ 16 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_curr st <= 15 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st < 65536 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st + HDv st + FIL st - INC st < 1444 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x804)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x848)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) NXT bt (SVt st)
   /\ KM R /\ MSRk S st R
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_pack op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) val)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - INC st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HDv st + FIL st - INC st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FIL st)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FIL st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [7; 10; 11; 12; 16; 17; 25; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  intros st regs m op val HK HSt H12 HM H7 H10 Hop Hval Hd Hl Hc Hh Hn Hj.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & C96 & _).
  assert (P1 : 1 <= INC st <= FIL st) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (P2 : FIL st <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  destruct (hd_bounds st ltac:(lia) Hh) as (Ehd & Hhd).
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  symexF s6a_segs itC10a 30%nat [false] [RVal (EVar 39%nat)]
    [(12, EVar 32%nat); (29, EVar 33%nat); (5, EVar 34%nat); (9, EVar 35%nat); (7, EVar 36%nat); (10, EVar 37%nat);
     (1, EVar 38%nat)]
    [(32%nat, 16); (33%nat, 2^16); (34%nat, 16); (35%nat, 2^63); (36%nat, 2^8); (37%nat, 2^16); (38%nat, 2^63);
     (39%nat, 16)] NoRegions
    [t_len st - t_drop st; t_huff st; t_drop st; s1; op; val; S + 1384 + 4 * t_next st; t_curr st] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x804)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: try sh_sep. all: try cell_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "RP0-LEFT" G end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply (ITM_slot_add B); [exact HM | lia | apply bytes8_eq; f_equal; lia | reflexivity | reflexivity | lia | lia]|].
  split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  split; [unfold MSRk; keep_all Hfr|].
  split; [symex_reg HR (30%bv : reg) as A30; rewrite A30; f_equal; apply pack_lor; lia|].
  split; [rgm HR (25%bv : reg) Ehd|]. split; [rgm HR (7%bv : reg) Ehd|]. split; [rgm HR (11%bv : reg) Ehd|].
  split; [rgm HR (17%bv : reg) Ehd|].
  split; [symex_reg HR (31%bv : reg) as A31; rewrite A31;
          replace (0 <? S + 1384 + 4 * t_next st) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity|].
  fr_weak Hfr.
Qed.

Local Ltac rpt_sw := try change (2 ^ 2) with 4; try side; try sh_rd; try sh_sep; try nz_xor; guards.
Lemma blk_RPT : forall st regs m tb e f SV,
  KM regs -> MSRk S st regs -> IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) tb NXT bt SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.svin_b SV = true ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw e -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - INC st) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HDv st + f - INC st) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 ->
  0 <= e < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st <= 15 ->
  1 <= INC st -> INC st <= f <= 2 ^ 15 -> (f - INC st = 0 \/ INC st <= f - INC st) ->
  0 <= HDv st < 65536 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st + HDv st + f - INC st < 1444 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x848)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if f - INC st =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x8c8)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x848)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set tb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st + (HDv st + (f - INC st))) e) NXT bt SV
   /\ KM R /\ MSRk S st R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw e /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - INC st)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HDv st + (f - INC st) - INC st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (f - INC st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [7; 10; 11; 12; 16; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  intros st regs m tb e f SV HK HSt HM HSVb H30 H25 H7 H11 H31 He Hd Hl Hi Hf Hf2 Hhd Hn Hj.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'.
  assert (HSVin : SVin SV) by (apply SVin_b; exact HSVb).
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  destruct (Z.eqb_spec (f - INC st) 0) as [E0|E0].
  2: symexF_open s6a_segs itC10 40%nat [false; false; false; false; true] [RVal (ELit 0); RVal (ELit 0)]
      [(7, EVar 32%nat); (25, ESub (ELit 0) (EVar 33%nat)); (11, EVar 34%nat); (30, EVar 35%nat); (31, ELit 1);
       (1, EVar 36%nat); (20, ELit 2147450880)]
      [(32%nat, 2^16); (33%nat, 2^16); (34%nat, 2^16); (35%nat, 2^32); (36%nat, 2^63)] NoRegions
      [HDv st + f - INC st; INC st; f; e; S + 1384 + 4 * t_next st] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x848)) : word) m s6a_rom) R HR Hfr Hms.
  7: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
  10: obGA.
  9: obGA.
  8: obGA.
  7: obGA.
  6: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
  10: obGS.
  9: obGS.
  8: obGS.
  7: obGS.
  6: obGS.
  5: obF_fb.
  4: obF_vb.
  3: obF_pins.
  2: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
  8: obGC.
  7: obGC.
  6: obGC.
  5: obGC.
  4: obGC.
  3: obGC.
  2: obGC.
  1: symexF_open s6a_segs itC10 40%nat [false; false; false; false; false] [RVal (ELit 0); RVal (ELit 0)]
      [(7, EVar 32%nat); (25, ESub (ELit 0) (EVar 33%nat)); (11, EVar 34%nat); (30, EVar 35%nat); (31, ELit 1);
       (1, EVar 36%nat); (20, ELit 2147450880)]
      [(32%nat, 2^16); (33%nat, 2^16); (34%nat, 2^16); (35%nat, 2^32); (36%nat, 2^63)] NoRegions
      [HDv st + f - INC st; INC st; f; e; S + 1384 + 4 * t_next st] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x848)) : word) m s6a_rom) R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
  7: obGC.
  6: obGC.
  5: obGC.
  4: obGC.
  3: obGC.
  2: obGC.
  1: obGC.
  16: rpt_sw.
  15: rpt_sw.
  14: rpt_sw.
  13: rpt_sw.
  12: rpt_sw.
  11: rpt_sw.
  10: rpt_sw.
  9: rpt_sw.
  8: rpt_sw.
  7: rpt_sw.
  6: rpt_sw.
  5: rpt_sw.
  4: rpt_sw.
  3: rpt_sw.
  2: rpt_sw.
  1: rpt_sw.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "RPT-LEFT" G end.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply (ITM_tb_store2 B); [exact HM | exact HSVin | lia | try change (2 ^ 2) with 4; lia | exact He
                                         | reflexivity | reflexivity]|].
  all: split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  all: split; [unfold MSRk; keep_all Hfr|]. all: split; [keep Hfr H30|]. all: split; [keep Hfr H25|].
  all: split; [rgm HR (7%bv : reg) H7|].
  all: split; [rgm HR (11%bv : reg) H7|].
  all: split; [keep Hfr H31|].
  all: fr_weak Hfr.
Qed.

Lemma rp_loop : forall k st regs m tb e f n SV,
  f = (Z.of_nat k + 1) * INC st -> Z.of_nat k + 1 <= n ->
  KM regs -> MSRk S st regs -> IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) tb NXT bt SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.svin_b SV = true ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw e -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - INC st) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HDv st + f - INC st) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 ->
  0 <= e < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st <= 15 ->
  1 <= INC st -> f <= 2 ^ 15 ->
  0 <= HDv st < 65536 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st + HDv st + f - INC st < 1444 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x848)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x8c8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st)
          (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.loopZ n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.fill_body e (INC st) (HDv st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st)) (f, tb)))
          NXT bt SV
   /\ KM R /\ MSRk S st R
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [7; 10; 11; 12; 16; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  induction k as [|k IH]; intros st regs m tb e f n SV Ef Hn HK HSt HM HSVb H30 H25 H7 H11 H31 He Hd Hl Hi Hf
    Hhd Hnx Hj.
  - destruct (blk_RPT st regs m tb e f SV HK HSt HM HSVb H30 H25 H7 H11 H31 He Hd Hl Hi ltac:(lia)
                ltac:(left; lia) Hhd Hnx Hj)
      as (R & m' & Hms & HM' & HK' & HS' & A30 & A25 & A7 & A11 & A31 & Hfr).
    replace (f - INC st =? 0) with true in Hms by (symmetry; apply Z.eqb_eq; lia).
    exists R, m'. split; [exact Hms|].
    split.
    { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.fill_last by first [lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by lia; lia]. cbn [snd].
      replace (t_next st + (HDv st + 0)) with (t_next st + (HDv st + (f - INC st))) by lia. exact HM'. }
    split; [exact HK'|]. split; [exact HS'|]. exact Hfr.
  - destruct (blk_RPT st regs m tb e f SV HK HSt HM HSVb H30 H25 H7 H11 H31 He Hd Hl Hi ltac:(lia)
                ltac:(right; lia) Hhd Hnx Hj)
      as (R1 & m1 & Hms1 & HM1 & HK1 & HS1 & A30 & A25 & A7 & A11 & A31 & Hfr1).
    replace (f - INC st =? 0) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH st R1 m1 _ e (f - INC st) (n - 1) SV ltac:(lia) ltac:(lia) HK1 HS1 HM1 HSVb A30 A25 A7 A11 A31
                He Hd Hl Hi ltac:(lia) Hhd Hnx ltac:(lia))
      as (R2 & m2 & Hms2 & HM2 & HK2 & HS2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split.
    { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.fill_more by first [lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by lia; lia].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by lia. exact HM2. }
    split; [exact HK2|]. split; [exact HS2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End Walk.
End FXG.
