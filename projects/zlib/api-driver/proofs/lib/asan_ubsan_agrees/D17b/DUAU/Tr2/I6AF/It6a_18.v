(* inflate_table, the fill of the last entries and the write-back: an invalid-code entry (op 64) for a huff left over, then the table pointer advanced by used entries and bits = root; both walks run open, one obligation per sentence. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_10.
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

Lemma bytes4_eq : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> Z_to_le_bytes 4 a = Z_to_le_bytes 4 b.
Proof.
  intros a b H. cbn [Z_to_le_bytes]. rewrite !Z.shiftr_div_pow2 by lia.
  f_equal; [|f_equal; [|f_equal; [|f_equal]]]; apply bv8_mod; Z.to_euclidean_division_equations; lia.
Qed.

Lemma fe_pack : forall b, 0 <= b < 2 ^ 8 -> Z.lor (b * 256) 64 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_pack 64 b 0.
Proof.
  intros b Hb. rewrite <- (pack_lor 64 b 0) by lia. change (0 * 2 ^ 16) with 0. rewrite Z.lor_0_l.
  change 256 with (2 ^ 8). apply Z.lor_comm.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC18a: cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_inflate_table + 0xc58))] [].
Definition itC18b : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_inflate_table + 0xcc0))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).

Local Notation SVt st := ((64, 8%nat, (t_len st - t_drop st) * 256) :: SVm st).
Local Notation NXT := (S + 1384 + 4 * nx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.

Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac zrw :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?zaluw_srl_small by lia; rewrite ?zaluw_sll_small by lia.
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
      repeat match goal with
             | |- context [0 <? ?x] => replace (0 <? x) with true by (symmetry; apply Z.ltb_lt; first [lia | mlia])
             | |- context [?y <? 1] => replace (y <? 1) with false by (symmetry; apply Z.ltb_ge; first [lia | mlia])
             end; cbv; discriminate
  end.

Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

Lemma ITM_nxt_store : forall CB m cnt wk tb nxt bt' SV v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> SVin SV -> a = S + 160 -> bs = Z_to_le_bytes 8 v ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb v bt' SV.
Proof using HF HS HdFs HdSF HdSs Hpb Hs1.
  intros CB m cnt wk tb nxt bt' SV v a bs H HSV -> ->.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 8 v) = 8%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_same; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; rewrite ?Hlen; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; rewrite ?Hlen; lia.
Qed.

Lemma ITM_bt_store : forall CB m cnt wk tb nxt bt' SV v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> SVin SV -> a = pb -> bs = Z_to_le_bytes 4 v ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt v SV.
Proof using HF HS HdFs HdSF HdSs Hpb Hs1.
  intros CB m cnt wk tb nxt bt' SV v a bs H HSV -> ->.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 4 v) = 4%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW.
    apply sub_franges_later. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_other; [exact Cn | ..]; rewrite ?Hlen; lia|].
  split; [apply cell_write_same; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; rewrite ?Hlen; lia.
Qed.

Local Ltac fe_sw := try change (2 ^ 2) with 4; try side; try sh_rd; try sh_sep; try cell_rd; guards.
Lemma blk_FE : forall st regs m,
  KM regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_10.MSRk S st regs ->
  IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) NXT bt (SVt st) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st <= 15 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st < 65536 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st <> 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st < 1444) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_used st < 65536 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xbf8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xc58)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st)
          (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_pack 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) 0)
           else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) NXT bt (SVt st)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  intros st regs m HK HSt HM Hd Hl Hh Hn Hj Hu.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'.
  assert (HSVin : SVin (SVt st)) by (apply SVin_b; reflexivity).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  unfold fcells in Fs. apply Forall_cons_iff in Fs as [C64 Fs]. cbv beta iota zeta in C64.
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  destruct (Z.eqb_spec (t_huff st) 0) as [E0|E0]; cbn [negb].
  - symexF s6a_segs itC18a 10%nat [true] NoReads [(29, EVar 32%nat)]
      [(32%nat, 2^16)] NoRegions [t_huff st] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xbf8)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FE-LEFT-0" G end.
    exists R, m. split; [exact Hms|]. split; [exact HM | fr_weak Hfr].
  - specialize (Hj E0).
    symexF_open s6a_segs itC18a 40%nat [false; false; false; false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat)]
      [(29, EVar 32%nat); (1, EVar 33%nat); (20, ELit 2147450880); (9, EVar 34%nat)]
      [(32%nat, 2^16); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^12)] NoRegions
      [t_huff st; S + 1384 + 4 * t_next st; s1; (t_len st - t_drop st) * 256] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xbf8)) : word) m s6a_rom) R HR Hfr Hms.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    10: obGA.
    9: obGA.
    8: obGA.
    7: obGA.
    6: obGA.
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    10: obGS.
    9: obGS.
    8: obGS.
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    9: obGC.
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    5: fe_sw.
    4: fe_sw.
    3: fe_sw.
    2: fe_sw.
    1: fe_sw.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FE-LEFT-1" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply (ITM_tb_store2 B); [exact HM | exact HSVin | lia | try change (2 ^ 2) with 4; first [lia | mlia]
                                       | apply code_pack_rng | rewrite fe_pack by lia; reflexivity
                                       | rewrite fe_pack by lia; reflexivity]|].
    fr_weak Hfr.
Qed.

Local Ltac wb_sw := try change (2 ^ 2) with 4; try side; try sh_rd; try sh_sep; try sh_sep1; try cell_rd; try nz_xor; guards.
Lemma blk_WB : forall regs m cnt wk tb used low curr sym,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw s1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880) ->
  IM65 m cnt wk tb NXT bt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr sym) -> 0 <= used < 65536 -> 1 <= root <= 15 -> 0 <= nx < 1444 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xc58)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xcc0)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' cnt wk tb (S + 1384 + 4 * (nx + used)) root (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr sym)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hpb Hs1.
  fpi_facts FPI.
  intros regs m cnt wk tb used low curr sym H9 H19 H20 H14 H13 HM Hu Hr Hnx.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'.
  assert (HSVin : SVin (SVM S F root ty used low curr sym)) by (apply SVin_b; reflexivity).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs) as (_ & C24 & _ & C40 & _ & _ & _ & _ & _ & _ & _ & _ & C120 & _).
  assert (Htsh : 0 <= (S + 160) / 2 ^ 3 + 2147450880 < 2 ^ 64) by mlia.
  assert (Hpbs : 0 <= pb / 2 ^ 3 + 2147450880 < 2 ^ 63) by mlia.
  symexF_open s6a_segs itC18b 40%nat [false; false; false; false; false]
    [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (19, EVar 33%nat); (20, ELit 2147450880); (14, EVar 34%nat); (13, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
     (39%nat, 2^16)] NoRegions
    [s1; pb; root; pb / 2 ^ 3 + 2147450880; (S + 160) / 2 ^ 3 + 2147450880; S + 160; S + 1384 + 4 * nx; used]
    NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xc58)) : word) m s6a_rom) R HR Hfr Hms.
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
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  6: wb_sw.
  5: wb_sw.
  4: wb_sw.
  3: wb_sw.
  2: wb_sw.
  1: wb_sw.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WB-LEFT" G end.
  exists R; eexists; split; [exact Hms|].
  split.
  { eapply ITM_bt_store; [ | exact HSVin | lia | first [reflexivity | apply bytes4_eq; mlia]].
    eapply ITM_nxt_store; [exact HM | exact HSVin | lia | apply bytes8_eq; mlia]. }
  split; [rg HR (10%bv : reg) | fr_weak Hfr].
Qed.
End Walk.
End FXG.
