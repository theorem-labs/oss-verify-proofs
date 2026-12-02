(* inflate_table, the offsets table: offs[1] = 0 and offs[i + 1] = offs[i] + count[i] stored as u16 for i = 1 .. 14; the offsets walk runs open, one obligation per sentence. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1.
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

Lemma itm_offs_k_keep : forall cnt k i, 1 <= k -> 1 <= i <= k ->
  arr_get (itm_offs_k cnt (k + 1)) i = arr_get (itm_offs_k cnt k) i.
Proof.
  intros cnt k i Hk Hi. rewrite itm_offs_k_step by lia. cbv zeta. rewrite arr_get_set.
  destruct (Z.eqb_spec (k + 1) i); [lia | reflexivity].
Qed.
Lemma itm_offs_at : forall cnt k i, 1 <= i <= k -> arr_get (itm_offs_k cnt k) i = arr_get (itm_offs_k cnt i) i.
Proof.
  intros cnt k i Hi. remember (Z.to_nat (k - i)) as n eqn:Hn. revert k Hi Hn.
  induction n as [|n IH]; intros k Hi Hn.
  - replace k with i by lia. reflexivity.
  - replace k with ((k - 1) + 1) by lia. rewrite itm_offs_k_keep by lia. apply IH; lia.
Qed.
Lemma itm_offs_succ : forall cnt i, 1 <= i <= 14 ->
  arr_get (itm_offs_k cnt (i + 1)) (i + 1) = (arr_get (itm_offs_k cnt i) i + arr_get cnt i) mod 65536.
Proof.
  intros cnt i Hi. rewrite itm_offs_k_step by lia. cbv zeta.
  rewrite arr_get_set_same; [rewrite wrap16_mod; reflexivity|]. rewrite itm_offs_k_len. lia.
Qed.

Lemma mod_chain : forall x y c s, x = (y + c) mod 65536 -> y mod 65536 = s mod 65536 -> x mod 65536 = (c + s) mod 65536.
Proof.
  intros x y c s Hx Hy. rewrite Hx, Z.mod_mod by lia.
  rewrite Z.add_mod, Hy, <- Z.add_mod by lia. f_equal. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC5 : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_inflate_table + 0x504))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B.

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
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
Local Ltac arr_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get ?A ?j =>
      match goal with
      | H : cells sg m ?P 2 2%nat ?n (arr_get A) |- _ =>
          eapply (u16_read_at sg m P n (arr_get A) j a (arr_get A j) H); [lia | | lia | reflexivity];
          match goal with Hb : forall i, 0 <= i < _ -> 0 <= arr_get A i < _ |- _ => pose proof (Hb j ltac:(lia)); lia end
      end
  end.

Lemma ITM_ofs_store : forall m cnt wk tb nxt bt SV a v,
  IM m cnt wk tb nxt bt SV -> SVin SV -> F + 98 <= a -> a + 2 <= F + 128 ->
  IM (wbytes m (zw a) (Z_to_le_bytes 2 v)) cnt wk tb nxt bt SV.
Proof using HF HS.
  intros m cnt wk tb nxt bt SV a v H HSV Ha1 Ha2.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  pose proof (ib_pb _ _ _ _ _ _ _ _ B) as Hpb. pose proof (ib_dSF _ _ _ _ _ _ _ _ B) as HdSF.
  pose proof (ib_dFs _ _ _ _ _ _ _ _ B) as HdFs. pose proof (ib_s1 _ _ _ _ _ _ _ _ B) as Hs1.
  assert (Hlen : length (Z_to_le_bytes 2 v) = 2%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW.
    do 5 apply sub_franges_later. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_other; [exact Cn | ..]; rewrite ?Hlen; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; rewrite ?Hlen; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; rewrite ?Hlen; lia.
Qed.

Lemma cell_ws : forall m a a' (w : nat) v v', a' = a -> v' mod 2 ^ (8 * Z.of_nat w) = v mod 2 ^ (8 * Z.of_nat w) ->
  0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes m (zw a) (Z_to_le_bytes w v)) a' w v'.
Proof using F S.
  intros m a a' w v v' -> Hv Ha Haw. apply (cell_mod s6a_segs _ _ w v); [apply cell_write_same; lia | exact Hv].
Qed.

Local Ltac flia := clear - HF; lia.
Local Ltac cell_chain :=
  repeat lazymatch goal with
  | |- cell _ (wbytes _ _ _) _ _ _ =>
      first [ apply cell_ws; [flia | idtac | flia | flia]
            | apply cell_write_other;
              [ | flia | flia | flia | rewrite length_Z_to_le_bytes; flia | rewrite length_Z_to_le_bytes; flia] ]
  end.

Local Ltac ofs_sw := try side; try arr_rd; try symex_read_auto; try (match goal with Hb : forall i, 0 <= i < 16 -> 0 <= arr_get ?A i < _ |- context [arr_get ?A ?j] => pose proof (Hb j ltac:(lia)); lia end); try (lazymatch goal with |- _ <> _ => change ((-2) mod 2 ^ 64) with (2 ^ 64 - 2); lia end); guards.
Lemma blk_OFS : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> SVin SV ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x450)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrAU.f_inflate_table + 0x504)) : word) m' s6a_rom)
   /\ KC R /\ getr R 16 = zw (F + 96) /\ IM m' cnt wk tb nxt bt SV /\ OFSM F m' (itm_offs cnt)
   /\ (forall r, reg_in r [10; 11; 16]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM HSV.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  symexF_open s6a_segs itC5 60%nat [false]
    [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
     RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat);
     RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
    [(27, EVar 32%nat); (24, EVar 33%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15)] NoRegions
    [F; F + 32; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6; arr_get cnt 7;
     arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13; arr_get cnt 14] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x450)) : word) m s6a_rom) R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
  34: obGA.
  33: obGA.
  32: obGA.
  31: obGA.
  30: obGA.
  29: obGA.
  28: obGA.
  27: obGA.
  26: obGA.
  25: obGA.
  24: obGA.
  23: obGA.
  22: obGA.
  21: obGA.
  20: obGA.
  19: obGA.
  18: obGA.
  17: obGA.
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
  21: obGS.
  20: obGS.
  19: obGS.
  18: obGS.
  17: obGS.
  16: obGS.
  15: obGS.
  14: obGS.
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
  43: ofs_sw.
  42: ofs_sw.
  41: ofs_sw.
  40: ofs_sw.
  39: ofs_sw.
  38: ofs_sw.
  37: ofs_sw.
  36: ofs_sw.
  35: ofs_sw.
  34: ofs_sw.
  33: ofs_sw.
  32: ofs_sw.
  31: ofs_sw.
  30: ofs_sw.
  29: ofs_sw.
  28: ofs_sw.
  27: ofs_sw.
  26: ofs_sw.
  25: ofs_sw.
  24: ofs_sw.
  23: ofs_sw.
  22: ofs_sw.
  21: ofs_sw.
  20: ofs_sw.
  19: ofs_sw.
  18: ofs_sw.
  17: ofs_sw.
  16: ofs_sw.
  15: ofs_sw.
  14: ofs_sw.
  13: ofs_sw.
  12: ofs_sw.
  11: ofs_sw.
  10: ofs_sw.
  9: ofs_sw.
  8: ofs_sw.
  7: ofs_sw.
  6: ofs_sw.
  5: ofs_sw.
  4: ofs_sw.
  3: ofs_sw.
  2: ofs_sw.
  1: ofs_sw.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "OFS-LEFT" G end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|]. split; [symex_reg HR (16%bv : reg) as A16; rewrite A16; f_equal; lia|].
  split; [repeat lazymatch goal with |- ITMEM _ _ _ _ _ _ (wbytes _ _ _) _ _ _ _ _ _ => apply ITM_ofs_store; [ | exact HSV | lia | lia] end; exact HM|].
  split.
  { split; [|intros i Hi; rewrite itm_offs_eq; apply itm_offs_k_range].
    pose proof (fun j => Bc j) as Bc'.
    assert (O1 : arr_get (itm_offs cnt) 1 = 0).
    { rewrite itm_offs_eq. unfold MAXBITS. rewrite (itm_offs_at cnt 15 1) by lia.
      rewrite itm_offs_k_1, arr_get_set_same; [reflexivity|]. rewrite arr_len_make. lia. }
    assert (OS : forall i j, 1 <= i <= 14 -> j = i + 1 ->
                 arr_get (itm_offs cnt) j = (arr_get (itm_offs cnt) i + arr_get cnt i) mod 65536).
    { intros i j Hi ->. rewrite itm_offs_eq. unfold MAXBITS.
      rewrite (itm_offs_at cnt 15 (i + 1)), (itm_offs_at cnt 15 i) by lia. apply itm_offs_succ. lia. }
    pose proof (OS 1 2 ltac:(lia) eq_refl) as O2. pose proof (OS 2 3 ltac:(lia) eq_refl) as O3.
    pose proof (OS 3 4 ltac:(lia) eq_refl) as O4. pose proof (OS 4 5 ltac:(lia) eq_refl) as O5.
    pose proof (OS 5 6 ltac:(lia) eq_refl) as O6. pose proof (OS 6 7 ltac:(lia) eq_refl) as O7.
    pose proof (OS 7 8 ltac:(lia) eq_refl) as O8. pose proof (OS 8 9 ltac:(lia) eq_refl) as O9.
    pose proof (OS 9 10 ltac:(lia) eq_refl) as O10. pose proof (OS 10 11 ltac:(lia) eq_refl) as O11.
    pose proof (OS 11 12 ltac:(lia) eq_refl) as O12. pose proof (OS 12 13 ltac:(lia) eq_refl) as O13.
    pose proof (OS 13 14 ltac:(lia) eq_refl) as O14. pose proof (OS 14 15 ltac:(lia) eq_refl) as O15. clear OS.

    assert (E1 : arr_get (itm_offs cnt) 1 mod 65536 = 0 mod 65536) by (rewrite O1; reflexivity).
    assert (E2 : arr_get (itm_offs cnt) 2 mod 65536 = arr_get cnt 1 mod 65536) by (rewrite O2, O1, Z.mod_mod by lia; reflexivity).
    pose proof (mod_chain _ _ _ _ O3 E2) as E3. pose proof (mod_chain _ _ _ _ O4 E3) as E4.
    pose proof (mod_chain _ _ _ _ O5 E4) as E5. pose proof (mod_chain _ _ _ _ O6 E5) as E6.
    pose proof (mod_chain _ _ _ _ O7 E6) as E7. pose proof (mod_chain _ _ _ _ O8 E7) as E8.
    pose proof (mod_chain _ _ _ _ O9 E8) as E9. pose proof (mod_chain _ _ _ _ O10 E9) as E10.
    pose proof (mod_chain _ _ _ _ O11 E10) as E11. pose proof (mod_chain _ _ _ _ O12 E11) as E12.
    pose proof (mod_chain _ _ _ _ O13 E12) as E13. pose proof (mod_chain _ _ _ _ O14 E13) as E14.
    pose proof (mod_chain _ _ _ _ O15 E14) as E15.
    clear O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14 O15.
    intros i Hi.
    assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11
                     \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15) by lia.
    destruct Hcases as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]].
    15: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E15).
    14: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E14).
    13: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E13).
    12: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E12).
    11: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E11).
    10: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E10).
    9: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E9).
    8: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E8).
    7: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E7).
    6: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E6).
    5: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E5).
    4: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E4).
    3: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E3).
    2: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E2).
    1: (cell_chain; change (8 * Z.of_nat 2) with 16; change (2 ^ 16) with 65536; exact E1). }
  fr_weak Hfr.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
