(*                      SPEED edition for           (helper of                         ), proof only, statements SAME,
   over                    (its pins and its #[local] zify line kept): the twin family method of It6a_4 (open runs, one
   goal per sentence, the It6a_24 twin          blocks word for word, the run Ltac as open + post). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             It6a_19 re-walked onto the both image (ASan + UBSan).
   The both check is It6a_4's code (+ 0x348 .. + 0x450 / + 0xcc0) entered with a1 = 1: count in s8, type in s7; one
   branch more after the first (the checked shift `left << 1`: `srlw a7,a6,0x1e; bnez a7`, closed from 0 <= left <=
   1 here); the tail `bltu a6,a7` / `beq a6,a7` / `snez a6,s7; and a1,a6,a1; beqz a1`. *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's over-subscription check on the max = 1 path (           
   +0xc14 joins +0x310 / +0x314 with a1 = 1): count[2 .. 15] are 0, so left is 2 - count[1] doubled; count[1] > 2 is
   over-subscribed (-1), count[1] = 2 complete (+0x418), count[1] = 1 incomplete, which inflate_table accepts for LENS
   and DISTS (a1 = 1, s8 <> 0: +0x418) and refuses for CODES (-1): ItableModel.itm_reject at max = 1. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_4.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               (helper for            ;     , text-local): symexF's access goals by the RIGHT footprint fact first,
   through E1/SymEx2F's documented hook symexF_acc_hook0 (#[local] ::=, importers keep the engine's own fail): an access
   whose address holds a fact's variable base (s1, F, S) uses that fact; else the image fact (a literal base); shadow
   bytes the same way among the shadow facts. A lia over a WRONG fact is unprovable, and unprovable xlia runs were the
   cost (one access 28 s in a      ). When the hook fails, symexF_acc's own search runs as before. *)
Local Ltac acc_base x := lazymatch x with | ?v + _ => acc_base v | ?v - _ => acc_base v | ?v => v end.
Local Ltac acc_lit z := lazymatch z with | Zpos _ => idtac | Z0 => idtac end.
(* a division by a literal in the GOAL only (innermost first): its quotient and remainder become fresh variables with
   x = d * q + r and 0 <= r < d, then lia. This text turns lia's own division handling off (its line 26), and
   Z.div_mod_to_equations rewrites every division of the whole context; a lia that fails first was wasted time. *)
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
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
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
(* the access goals after one context cut (Z arithmetic and rng facts only), the plain closer as the fallback *)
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
(*      (           ): one goal per sentence for the access / stack-region assertions (                   ): the
   per-goal parts of obF_acc and obF_sok *)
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

(** left at max = 1: 2 - count[1], doubled per length *)
Lemma ovl_max1 : forall cnt, (forall l, 2 <= l <= 15 -> arr_get cnt l = 0) ->
  forall k, (1 <= k <= 15)%nat -> ovl cnt k = 2 ^ (Z.of_nat k - 1) * (2 - arr_get cnt 1).
Proof.
  intros cnt Hz k Hk. induction k as [|k IH]; [lia|].
  destruct k as [|k]; [cbn [ovl]; change (Z.of_nat 1) with 1; rewrite Z.sub_diag, Z.pow_0_r; lia|].
  change (ovl cnt (S (S k))) with (2 * ovl cnt (S k) - arr_get cnt (Z.of_nat (S (S k)))).
  rewrite IH by lia. rewrite (Hz (Z.of_nat (S (S k)))) by lia.
  replace (Z.of_nat (S (S k)) - 1) with (Z.succ (Z.of_nat (S k) - 1)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.

Lemma ovfail_max1 : forall cnt, (forall l, 2 <= l <= 15 -> arr_get cnt l = 0) ->
  forall k, (1 <= k <= 15)%nat -> ovfail cnt k = (2 <? arr_get cnt 1).
Proof.
  intros cnt Hz k Hk. induction k as [|k IH]; [lia|].
  cbn [ovfail]. rewrite (ovl_max1 cnt Hz (S k)) by lia.
  assert (P : 1 <= 2 ^ (Z.of_nat (S k) - 1)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  destruct k as [|k].
  - cbn [ovfail orb]. destruct (Z.ltb_spec 2 (arr_get cnt 1)); [apply Z.ltb_lt | apply Z.ltb_ge]; nia.
  - rewrite IH by lia. destruct (Z.ltb_spec 2 (arr_get cnt 1)); cbn [orb]; [reflexivity|]. apply Z.ltb_ge. nia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC19 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0xcc0)); (addr! (AddrAU.f_inflate_table + 0x450))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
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
(* the both check of `left << 1` after len 1: (2 - count[1]) >> 30 = 0 *)
Local Ltac sh_ub :=
  lazymatch goal with
  | |- _ mod 2 ^ 32 / 2 ^ 30 = 0 => rewrite Z.mod_small by lia; apply Z.div_small; lia
  end.
Local Ltac ov1_open dirs rds m regs cnt R HR Hfr Hms :=
  symexF_open s6a_segs itC19 80%nat dirs rds
    [(24, EVar 32%nat); (11, ELit 1); (23, EVar 48%nat)]
    [(32%nat, 2^63); (33%nat, 2^15); (34%nat, 2^15); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15); (48%nat, 4)] NoRegions
    [F + 32; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6; arr_get cnt 7;
     arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13; arr_get cnt 14;
     arr_get cnt 15; cty] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom) R HR Hfr Hms.
Local Ltac ov1_post m regs cnt HK' R HR Hfr Hms :=
  try side; try arr_rd; try symex_read_auto; try sh_ub;
  try (match goal with |- context [0 <? cty] => destruct (Z.ltb_spec 0 cty); lia end); guards;
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ =>
      exists R; split; [exact Hms|]; split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      split; [intros Hc; first [discriminate Hc |
                let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]]|];
      fr_weak Hfr
  | |- ?G => idtac "OV1-LEFT" G
  end.

(** OV1 (both), + 0x348 with a1 = 1 and max = 1 *)
Lemma blk_OV1 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 1 ->
  1 <= arr_get cnt 1 -> (forall l, 2 <= l <= 15 -> arr_get cnt l = 0) ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x348)) : word) m s6a_rom)
              (mkst R (if ovfail cnt 15 || (negb (ovl cnt 15 =? 0) && (cty =? 0))
                       then ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
                       else ((waddr! (AddrAU.f_inflate_table + 0x450)) : word)) m s6a_rom)
   /\ KC R /\ (ovfail cnt 15 || (negb (ovl cnt 15 =? 0) && (cty =? 0)) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using FPI HF HS.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 Hc1 Hz.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  rewrite (ovfail_max1 cnt Hz 15) by lia. rewrite (ovl_max1 cnt Hz 15) by lia. change (Z.of_nat 15 - 1) with 14.
  pose proof (Bc 1 ltac:(lia)) as B1.
  pose proof (Hz 2 ltac:(lia)). pose proof (Hz 3 ltac:(lia)). pose proof (Hz 4 ltac:(lia)). pose proof (Hz 5 ltac:(lia)).
  pose proof (Hz 6 ltac:(lia)). pose proof (Hz 7 ltac:(lia)). pose proof (Hz 8 ltac:(lia)). pose proof (Hz 9 ltac:(lia)).
  pose proof (Hz 10 ltac:(lia)). pose proof (Hz 11 ltac:(lia)). pose proof (Hz 12 ltac:(lia)). pose proof (Hz 13 ltac:(lia)).
  pose proof (Hz 14 ltac:(lia)). pose proof (Hz 15 ltac:(lia)).
  destruct (Z.ltb_spec 2 (arr_get cnt 1)) as [Ef|Ef]; cbn [orb].
  - ov1_open [true] [RVal (EVar 33%nat)] m regs cnt R HR Hfr Hms.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    6: obGA.
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    2: obGC.
    1: obGC.
    2: ov1_post m regs cnt HK' R HR Hfr Hms.
    1: ov1_post m regs cnt HK' R HR Hfr Hms.
  - assert (E1 : arr_get cnt 1 = 1 \/ arr_get cnt 1 = 2) by lia. destruct E1 as [E1|E1]; rewrite E1.
    + change (2 ^ 14 * (2 - 1) =? 0) with false. cbn [negb andb].
      destruct (Z.eqb_spec cty 0) as [Ec|Ec]; cbn [orb].
      * ov1_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                 false; false; true]
          [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
           RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
           RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
          m regs cnt R HR Hfr Hms.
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
        33: ov1_post m regs cnt HK' R HR Hfr Hms.
        32: ov1_post m regs cnt HK' R HR Hfr Hms.
        31: ov1_post m regs cnt HK' R HR Hfr Hms.
        30: ov1_post m regs cnt HK' R HR Hfr Hms.
        29: ov1_post m regs cnt HK' R HR Hfr Hms.
        28: ov1_post m regs cnt HK' R HR Hfr Hms.
        27: ov1_post m regs cnt HK' R HR Hfr Hms.
        26: ov1_post m regs cnt HK' R HR Hfr Hms.
        25: ov1_post m regs cnt HK' R HR Hfr Hms.
        24: ov1_post m regs cnt HK' R HR Hfr Hms.
        23: ov1_post m regs cnt HK' R HR Hfr Hms.
        22: ov1_post m regs cnt HK' R HR Hfr Hms.
        21: ov1_post m regs cnt HK' R HR Hfr Hms.
        20: ov1_post m regs cnt HK' R HR Hfr Hms.
        19: ov1_post m regs cnt HK' R HR Hfr Hms.
        18: ov1_post m regs cnt HK' R HR Hfr Hms.
        17: ov1_post m regs cnt HK' R HR Hfr Hms.
        16: ov1_post m regs cnt HK' R HR Hfr Hms.
        15: ov1_post m regs cnt HK' R HR Hfr Hms.
        14: ov1_post m regs cnt HK' R HR Hfr Hms.
        13: ov1_post m regs cnt HK' R HR Hfr Hms.
        12: ov1_post m regs cnt HK' R HR Hfr Hms.
        11: ov1_post m regs cnt HK' R HR Hfr Hms.
        10: ov1_post m regs cnt HK' R HR Hfr Hms.
        9: ov1_post m regs cnt HK' R HR Hfr Hms.
        8: ov1_post m regs cnt HK' R HR Hfr Hms.
        7: ov1_post m regs cnt HK' R HR Hfr Hms.
        6: ov1_post m regs cnt HK' R HR Hfr Hms.
        5: ov1_post m regs cnt HK' R HR Hfr Hms.
        4: ov1_post m regs cnt HK' R HR Hfr Hms.
        3: ov1_post m regs cnt HK' R HR Hfr Hms.
        2: ov1_post m regs cnt HK' R HR Hfr Hms.
        1: ov1_post m regs cnt HK' R HR Hfr Hms.
      * ov1_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                 false; false; false]
          [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
           RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
           RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
          m regs cnt R HR Hfr Hms.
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
        33: ov1_post m regs cnt HK' R HR Hfr Hms.
        32: ov1_post m regs cnt HK' R HR Hfr Hms.
        31: ov1_post m regs cnt HK' R HR Hfr Hms.
        30: ov1_post m regs cnt HK' R HR Hfr Hms.
        29: ov1_post m regs cnt HK' R HR Hfr Hms.
        28: ov1_post m regs cnt HK' R HR Hfr Hms.
        27: ov1_post m regs cnt HK' R HR Hfr Hms.
        26: ov1_post m regs cnt HK' R HR Hfr Hms.
        25: ov1_post m regs cnt HK' R HR Hfr Hms.
        24: ov1_post m regs cnt HK' R HR Hfr Hms.
        23: ov1_post m regs cnt HK' R HR Hfr Hms.
        22: ov1_post m regs cnt HK' R HR Hfr Hms.
        21: ov1_post m regs cnt HK' R HR Hfr Hms.
        20: ov1_post m regs cnt HK' R HR Hfr Hms.
        19: ov1_post m regs cnt HK' R HR Hfr Hms.
        18: ov1_post m regs cnt HK' R HR Hfr Hms.
        17: ov1_post m regs cnt HK' R HR Hfr Hms.
        16: ov1_post m regs cnt HK' R HR Hfr Hms.
        15: ov1_post m regs cnt HK' R HR Hfr Hms.
        14: ov1_post m regs cnt HK' R HR Hfr Hms.
        13: ov1_post m regs cnt HK' R HR Hfr Hms.
        12: ov1_post m regs cnt HK' R HR Hfr Hms.
        11: ov1_post m regs cnt HK' R HR Hfr Hms.
        10: ov1_post m regs cnt HK' R HR Hfr Hms.
        9: ov1_post m regs cnt HK' R HR Hfr Hms.
        8: ov1_post m regs cnt HK' R HR Hfr Hms.
        7: ov1_post m regs cnt HK' R HR Hfr Hms.
        6: ov1_post m regs cnt HK' R HR Hfr Hms.
        5: ov1_post m regs cnt HK' R HR Hfr Hms.
        4: ov1_post m regs cnt HK' R HR Hfr Hms.
        3: ov1_post m regs cnt HK' R HR Hfr Hms.
        2: ov1_post m regs cnt HK' R HR Hfr Hms.
        1: ov1_post m regs cnt HK' R HR Hfr Hms.
    + change (2 ^ 14 * (2 - 2) =? 0) with true. cbn [negb andb orb].
      ov1_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
               true]
        [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
         RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)]
        m regs cnt R HR Hfr Hms.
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
      32: ov1_post m regs cnt HK' R HR Hfr Hms.
      31: ov1_post m regs cnt HK' R HR Hfr Hms.
      30: ov1_post m regs cnt HK' R HR Hfr Hms.
      29: ov1_post m regs cnt HK' R HR Hfr Hms.
      28: ov1_post m regs cnt HK' R HR Hfr Hms.
      27: ov1_post m regs cnt HK' R HR Hfr Hms.
      26: ov1_post m regs cnt HK' R HR Hfr Hms.
      25: ov1_post m regs cnt HK' R HR Hfr Hms.
      24: ov1_post m regs cnt HK' R HR Hfr Hms.
      23: ov1_post m regs cnt HK' R HR Hfr Hms.
      22: ov1_post m regs cnt HK' R HR Hfr Hms.
      21: ov1_post m regs cnt HK' R HR Hfr Hms.
      20: ov1_post m regs cnt HK' R HR Hfr Hms.
      19: ov1_post m regs cnt HK' R HR Hfr Hms.
      18: ov1_post m regs cnt HK' R HR Hfr Hms.
      17: ov1_post m regs cnt HK' R HR Hfr Hms.
      16: ov1_post m regs cnt HK' R HR Hfr Hms.
      15: ov1_post m regs cnt HK' R HR Hfr Hms.
      14: ov1_post m regs cnt HK' R HR Hfr Hms.
      13: ov1_post m regs cnt HK' R HR Hfr Hms.
      12: ov1_post m regs cnt HK' R HR Hfr Hms.
      11: ov1_post m regs cnt HK' R HR Hfr Hms.
      10: ov1_post m regs cnt HK' R HR Hfr Hms.
      9: ov1_post m regs cnt HK' R HR Hfr Hms.
      8: ov1_post m regs cnt HK' R HR Hfr Hms.
      7: ov1_post m regs cnt HK' R HR Hfr Hms.
      6: ov1_post m regs cnt HK' R HR Hfr Hms.
      5: ov1_post m regs cnt HK' R HR Hfr Hms.
      4: ov1_post m regs cnt HK' R HR Hfr Hms.
      3: ov1_post m regs cnt HK' R HR Hfr Hms.
      2: ov1_post m regs cnt HK' R HR Hfr Hms.
      1: ov1_post m regs cnt HK' R HR Hfr Hms.
Qed.
End Walk.
End FXG.
