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

Local Ltac obGAf := lazymatch goal with |- @id Prop ?G => change G; cbv beta iota; symex_cbn; try symexF_acc end.
Local Ltac obGS := lazymatch goal with |- @id Prop ?G => change G; lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end end.
Local Ltac obGC := lazymatch goal with |- @id Prop ?G => change G; symex_auto end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma mod4_of_mod16_both : forall s k, s mod 16 = 0 -> (s + 4 * k) mod 2 ^ 2 = 0.
Proof using.
  intros s k Hs. change (2 ^ 2) with 4.
  apply Z.mod_divide in Hs; [| lia]. destruct Hs as [q Hq]. subst s.
  replace (q * 16 + 4 * k) with ((q * 4 + k) * 4) by lia. apply Z_mod_mult.
Qed.

Definition itC2 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0x304)); (addr! (AddrAU.f_inflate_table + 0xe14))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.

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

Local Ltac pb_al :=
  lazymatch goal with
  | |- _ mod _ = 0 =>
      let Hp := fresh "Hp" in pose proof Hpb as Hp;
      let H16 := fresh "H16" in pose proof HS as (_ & _ & H16);
      destruct Hp as [Hp | Hp]; rewrite Hp;
      [ replace (S + 136) with (S + 4 * 34) by lia | replace (S + 140) with (S + 4 * 35) by lia ];
      apply (mod4_of_mod16_both _ _ H16)
  end.

Local Ltac mx_open dirs rds m regs cnt bt R HR Hfr Hms :=
  symexF_open s6a_segs itC2 60%nat dirs rds
    [(19, EVar 32%nat); (24, EVar 33%nat); (20, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15); (48%nat, 2^15); (49%nat, 2^15)] NoRegions
    [pb; F + 32; bt; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6;
     arr_get cnt 7; arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13;
     arr_get cnt 14; arr_get cnt 15] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x208)) : word) m s6a_rom) R HR Hfr Hms.
Local Ltac mx_post m regs cnt bt Bc HK' R HR Hfr Hms :=
  try side; try sh_rd; try arr_rd; try symex_read_auto;
  try (match goal with |- context [arr_get cnt ?j] => pose proof (Bc j ltac:(lia)); lia end);
  try pb_al;
  guards;
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ =>
      exists R; split; [exact Hms|]; split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]|];
      split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]|];
      split; [intros Hc; first [lia | let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]]|];
      fr_weak Hfr
  | |- ?G => idtac "MX-LEFT" G
  end.

Lemma blk_MX_hi_q15 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 11 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 15 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 15 \/ M = 14 \/ M = 13 \/ M = 12 \/ M = 11) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 15) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat)] m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      8: obGA.
      7: obGA.
      6: obGAf.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_hi_q14 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 11 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 14 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 15 \/ M = 14 \/ M = 13 \/ M = 12 \/ M = 11) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 14) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat)]
        m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_hi_q13 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 11 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 13 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 15 \/ M = 14 \/ M = 13 \/ M = 12 \/ M = 11) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 13) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat);
        RVal (EVar 47%nat)] m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_hi_q12 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 11 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 12 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 15 \/ M = 14 \/ M = 13 \/ M = 12 \/ M = 11) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 12) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat);
        RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat)] m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_hi_q11 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 11 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 11 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 15 \/ M = 14 \/ M = 13 \/ M = 12 \/ M = 11) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 11) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat);
        RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat)] m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_hi : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 11 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng.
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  cbv zeta in HM0.
  assert (Hcases : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 15 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 14 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 13 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 12 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 11) by lia.
  destruct Hcases as [E|[E|[E|[E|E]]]].
  - exact (blk_MX_hi_q15 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_hi_q14 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_hi_q13 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_hi_q12 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_hi_q11 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
Qed.
Lemma blk_MX_mid_q10 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 10 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 10 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 10 \/ M = 9 \/ M = 8 \/ M = 7 \/ M = 6) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 10) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat);
        RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat); RVal (EVar 44%nat)]
        m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_mid_q9 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 10 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 9 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 10 \/ M = 9 \/ M = 8 \/ M = 7 \/ M = 6) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 9) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat);
        RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat);
        RVal (EVar 44%nat); RVal (EVar 43%nat)] m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      14: obGA.
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_mid_q8 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 10 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 8 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 10 \/ M = 9 \/ M = 8 \/ M = 7 \/ M = 6) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 8) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat);
        RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat);
        RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat)] m regs cnt bt R HR Hfr Hms.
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_mid_q7 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 10 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 7 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 10 \/ M = 9 \/ M = 8 \/ M = 7 \/ M = 6) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 7) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat);
        RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat);
        RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)] m regs cnt bt R HR Hfr Hms.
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_mid_q6 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 10 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 6 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 10 \/ M = 9 \/ M = 8 \/ M = 7 \/ M = 6) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 6) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat)] m regs cnt bt R HR Hfr Hms.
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_mid : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 10 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng.
  assert (Hcases : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 10 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 9 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 8 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 7 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 6) by lia.
  destruct Hcases as [E|[E|[E|[E|E]]]].
  - exact (blk_MX_mid_q10 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_mid_q9 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_mid_q8 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_mid_q7 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_mid_q6 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
Qed.
Lemma blk_MX_lo_q5 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 5 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 5 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 5 \/ M = 4 \/ M = 3 \/ M = 2 \/ M <= 1) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 5) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat); RVal (EVar 39%nat)] m regs cnt bt R HR Hfr Hms.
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_lo_q4 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 5 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 4 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 5 \/ M = 4 \/ M = 3 \/ M = 2 \/ M <= 1) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 4) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat)] m regs cnt bt R HR Hfr Hms.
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_lo_q3 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 5 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 3 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 5 \/ M = 4 \/ M = 3 \/ M = 2 \/ M <= 1) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 3) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)] m regs cnt bt R HR Hfr Hms.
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_lo_q2 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 5 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 2 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 5 \/ M = 4 \/ M = 3 \/ M = 2 \/ M <= 1) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M = 2) by lia.
  clear Hcases XB.
    - rewrite E in *; mx_open [false; false; false; true; true; true; true; true; true; true; true; true; true; true; true; true; false]
        [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat);
         RVal (EVar 46%nat); RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat);
         RVal (EVar 41%nat); RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (EVar 37%nat);
         RVal (EVar 36%nat)] m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_lo_qle1 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 5 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 1 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng XB.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 5 \/ M = 4 \/ M = 3 \/ M = 2 \/ M <= 1) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  assert (E : M <= 1) by lia.
  clear Hcases XB.
    - replace (2 <=? M) with false by (symmetry; apply Z.leb_gt; lia);
      mx_open [false; false; false; true; true; true; true; true; true; true; true; true; true; true; true; true; true]
        [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat);
         RVal (EVar 46%nat); RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat);
         RVal (EVar 41%nat); RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (EVar 37%nat);
         RVal (EVar 36%nat)] m regs cnt bt R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
      6: obGAf.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      7: obGS.
      6: obGS.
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
      all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_lo : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 5 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xe14)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hpb Hs1.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng.
  assert (Hcases : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 5 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 4 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 3 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 = 2 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_max_rec cnt 16 15 <= 1) by lia.
  destruct Hcases as [E|[E|[E|[E|E]]]].
  - exact (blk_MX_lo_q5 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_lo_q4 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_lo_q3 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_lo_q2 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
  - exact (blk_MX_lo_qle1 m cnt wk tb nxt bt SV regs HK HM Hbt Hrng E).
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
