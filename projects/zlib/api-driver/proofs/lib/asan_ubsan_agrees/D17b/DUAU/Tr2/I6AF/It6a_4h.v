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

Fixpoint ovl (cnt : arr) (k : nat) : Z :=
  match k with O => 1 | S k' => 2 * ovl cnt k' - arr_get cnt (Z.of_nat (S k')) end.
Fixpoint ovfail (cnt : arr) (k : nat) : bool :=
  match k with O => false | S k' => ovfail cnt k' || (ovl cnt (S k') <? 0) end.

Lemma ovl_S : forall cnt k, ovl cnt (S k) = 2 * ovl cnt k - arr_get cnt (Z.of_nat (S k)).
Proof. intros cnt k. reflexivity. Qed.

Lemma ovfail_mono : forall cnt k j, ovfail cnt k = true -> (k <= j)%nat -> ovfail cnt j = true.
Proof.
  intros cnt k j H Hkj. induction Hkj as [|j Hkj IH]; [exact H|]. cbn [ovfail]. rewrite IH. reflexivity.
Qed.

Lemma ovl_left_rec_gen : forall cnt n k, (k + S n = 16)%nat -> ovfail cnt k = false ->
  left_rec cnt (S n) (Z.of_nat k + 1) (ovl cnt k) = if ovfail cnt 15 then None else Some (ovl cnt 15).
Proof.
  intros cnt n. induction n as [|n IH]; intros k Hk Hf.
  - assert (k = 15%nat) by lia. subst k. rewrite Hf. cbn [left_rec]. unfold MAXBITS. reflexivity.
  - rewrite left_rec_S. unfold MAXBITS.
    replace (Z.of_nat k + 1 <=? 15) with true by (symmetry; apply Z.leb_le; lia).
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    assert (Eo : ovl cnt k * 2 - arr_get cnt (Z.of_nat k + 1) = ovl cnt (S k)).
    { cbn [ovl]. rewrite Nat2Z.inj_succ, <- Z.add_1_r. lia. }
    rewrite Eo. destruct (Z.ltb_spec (ovl cnt (S k)) 0) as [Hn|Hp].
    + replace (ovfail cnt 15) with true; [reflexivity|].
      symmetry. apply (ovfail_mono cnt (S k)); [cbn [ovfail]; rewrite Hf; cbn [orb]; apply Z.ltb_lt; exact Hn | lia].
    + replace (Z.of_nat k + 1 + 1) with (Z.of_nat (S k) + 1) by lia.
      apply IH; [lia|]. cbn [ovfail]. rewrite Hf. cbn [orb]. apply Z.ltb_ge. exact Hp.
Qed.

Lemma ovl_left_rec : forall cnt, left_rec cnt 16 1 1 = if ovfail cnt 15 then None else Some (ovl cnt 15).
Proof. intros cnt. exact (ovl_left_rec_gen cnt 15 0 eq_refl eq_refl). Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC4 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0xcc0)); (addr! (AddrAU.f_inflate_table + 0x450))] [].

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

Local Ltac sh_ub :=
  lazymatch goal with
  | |- _ mod 2 ^ 32 / 2 ^ 30 = 0 => rewrite Z.mod_small by lia; apply Z.div_small; lia
  end.

Local Ltac ov_open dirs rds m regs cnt R HR Hfr Hms :=
  symexF_open s6a_segs itC4 80%nat dirs rds
    [(24, EVar 32%nat); (11, ELit 0); (23, EVar 48%nat)]
    [(32%nat, 2^63); (33%nat, 2^15); (34%nat, 2^15); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15); (48%nat, 4)] NoRegions
    [F + 32; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6; arr_get cnt 7;
     arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13; arr_get cnt 14;
     arr_get cnt 15; cty] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom) R HR Hfr Hms.
Local Ltac ov_post m regs cnt Bc HK' R HR Hfr Hms :=
  try side; try arr_rd; try symex_read_auto;
  try (match goal with |- context [arr_get cnt ?j] => pose proof (Bc j ltac:(lia)); lia end);
  try sh_ub;
  guards;
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ =>
      exists R; split; [exact Hms|]; split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      split; [intros Hc; first [discriminate Hc |
                let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]]|];
      fr_weak Hfr
  | |- ?G => idtac "OV-LEFT" G
  end.

Lemma blk_OV_d_q1 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> 0 <= ovl cnt 12 -> 0 <= ovl cnt 13 -> 0 <= ovl cnt 14 ->
  ovl cnt 15 < 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 XB.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 15) 0) as [N15|P15]; [cbn [orb negb] | exfalso; lia].
  clear XB.
  1: ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] m regs cnt R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
  5: obGS.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  31: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  30: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  29: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  28: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  27: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  26: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  25: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  24: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  23: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  22: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_OV_d_q2 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> 0 <= ovl cnt 12 -> 0 <= ovl cnt 13 -> 0 <= ovl cnt 14 ->
  ovl cnt 15 = 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 XB.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 15) 0) as [N15|P15]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.eqb_spec (ovl cnt 15) 0) as [E15|E15]; [cbn [orb negb] | exfalso; lia].
  clear XB.
  - ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] m regs cnt R HR Hfr Hms.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    32: obGC.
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
    32: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    31: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    30: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    29: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    28: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    27: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    26: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    25: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    24: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    23: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    22: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_OV_d_q3 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> 0 <= ovl cnt 12 -> 0 <= ovl cnt 13 -> 0 <= ovl cnt 14 ->
  0 < ovl cnt 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 XB.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 15) 0) as [N15|P15]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.eqb_spec (ovl cnt 15) 0) as [E15|E15]; [exfalso; lia | cbn [orb negb]].
  clear XB.
  - ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] m regs cnt R HR Hfr Hms.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    33: obGC.
    32: obGC.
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
    33: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    32: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    31: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    30: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    29: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    28: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    27: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    26: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    25: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    24: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    23: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    22: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
    1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_OV_d : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> 0 <= ovl cnt 12 -> 0 <= ovl cnt 13 -> 0 <= ovl cnt 14 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14.
  destruct (Z_lt_le_dec (ovl cnt 15) 0) as [N15|P15].
  { exact (blk_OV_d_q1 m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 N15). }
  destruct (Z.eq_dec (ovl cnt 15) 0) as [E15|E15].
  { exact (blk_OV_d_q2 m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 E15). }
  exact (blk_OV_d_q3 m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 ltac:(lia)).
Qed.
Lemma blk_OV_c : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> 0 <= ovl cnt 12 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 13) 0) as [N13|P13]; cbn [orb negb].
  1: ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat);
      RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
      RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat)]
      m regs cnt R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
  5: obGS.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  27: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  26: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  25: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  24: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  23: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  22: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  destruct (Z.ltb_spec (ovl cnt 14) 0) as [N14|P14]; cbn [orb negb].
  1: ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat)] m regs cnt R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
  5: obGS.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  29: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  28: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  27: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  26: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  25: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  24: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  23: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  22: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  exact (blk_OV_d m cnt wk tb nxt bt SV regs HK' HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14).
Qed.
Lemma blk_OV_b_q9 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 ->
  ovl cnt 9 < 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 XB.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 9) 0) as [N9|P9]; [cbn [orb negb] | exfalso; lia].
  clear XB.
  1: ov_open [false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat);
      RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
      RVal (EVar 41%nat)] m regs cnt R HR Hfr Hms.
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
  5: obGS.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_OV_b_q10 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 ->
  0 <= ovl cnt 9 -> ovl cnt 10 < 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 XB9 XB.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 9) 0) as [N9|P9]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.ltb_spec (ovl cnt 10) 0) as [N10|P10]; [cbn [orb negb] | exfalso; lia].
  clear XB9 XB.
  1: ov_open [false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat);
      RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
      RVal (EVar 41%nat); RVal (EVar 42%nat)] m regs cnt R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
  5: obGS.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_OV_b_q11 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 ->
  0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> ovl cnt 11 < 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 XB9 XB10 XB.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 9) 0) as [N9|P9]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.ltb_spec (ovl cnt 10) 0) as [N10|P10]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.ltb_spec (ovl cnt 11) 0) as [N11|P11]; [cbn [orb negb] | exfalso; lia].
  clear XB9 XB10 XB.
  1: ov_open [false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat);
      RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
      RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)] m regs cnt R HR Hfr Hms.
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
  5: obGS.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  23: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  22: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_OV_b_q12 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 ->
  0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> ovl cnt 12 < 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 XB9 XB10 XB11 XB.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (ovl_S cnt 0).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (ovl_S cnt 1).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (ovl_S cnt 2).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (ovl_S cnt 3).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (ovl_S cnt 4).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (ovl_S cnt 5).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (ovl_S cnt 6).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (ovl_S cnt 7).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (ovl_S cnt 8).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (ovl_S cnt 9).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (ovl_S cnt 10).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (ovl_S cnt 11).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (ovl_S cnt 12).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (ovl_S cnt 13).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (ovl_S cnt 14).
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 9) 0) as [N9|P9]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.ltb_spec (ovl cnt 10) 0) as [N10|P10]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.ltb_spec (ovl cnt 11) 0) as [N11|P11]; [exfalso; lia | cbn [orb negb]].
  destruct (Z.ltb_spec (ovl cnt 12) 0) as [N12|P12]; [cbn [orb negb] | exfalso; lia].
  clear XB9 XB10 XB11 XB.
  1: ov_open [false; false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat);
      RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
      RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
      m regs cnt R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
  5: obGS.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
  25: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  24: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  23: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  22: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  21: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  20: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  19: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  18: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  17: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  16: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  15: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  14: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  13: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  12: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  11: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  10: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  9: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  8: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  7: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  6: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  5: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  4: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  3: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  2: ov_post m regs cnt Bc HK' R HR Hfr Hms.
  1: ov_post m regs cnt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_OV_b : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8.
  destruct (Z_lt_le_dec (ovl cnt 9) 0) as [N9|P9].
  { exact (blk_OV_b_q9 m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 N9). }
  destruct (Z_lt_le_dec (ovl cnt 10) 0) as [N10|P10].
  { exact (blk_OV_b_q10 m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 N10). }
  destruct (Z_lt_le_dec (ovl cnt 11) 0) as [N11|P11].
  { exact (blk_OV_b_q11 m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 N11). }
  destruct (Z_lt_le_dec (ovl cnt 12) 0) as [N12|P12].
  { exact (blk_OV_b_q12 m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 N12). }
  rewrite (proj2 (Z.ltb_ge _ _) P9), (proj2 (Z.ltb_ge _ _) P10), (proj2 (Z.ltb_ge _ _) P11), (proj2 (Z.ltb_ge _ _) P12).
  cbn [orb negb].
  exact (blk_OV_c m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12).
Qed.
End Walk.
End FXG.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
