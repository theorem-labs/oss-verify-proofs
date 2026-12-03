(* inflate_table, the length count: one symbol's count incremented per trip, and the loop over the symbols; the two count walks run open, one obligation per sentence. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA.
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

Lemma zw_not_both : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor x (-1)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - x).
Proof using.
  intros x. rewrite Z.lxor_m1_r. unfold Z.lnot. apply zw_eqm.
  replace (Z.pred (- x)) with (2 ^ 64 - 1 - x + (-1) * 2 ^ 64) by lia. apply Z_mod_plus_full.
Qed.

Lemma mod2_of_mod16_both : forall s k, s mod 16 = 0 -> (s + 2 * k) mod 2 ^ 1 = 0.
Proof using.
  intros s k Hs. change (2 ^ 1) with 2.
  apply Z.mod_divide in Hs; [| lia]. destruct Hs as [q Hq]. subst s.
  replace (q * 16 + 2 * k) with ((q * 8 + k) * 2) by lia. apply Z_mod_mult.
Qed.

Definition IT_CL0 : Z := (addr! (AddrAU.f_inflate_table + 0x15c)).
Definition IT_CLH : Z := (addr! (AddrAU.f_inflate_table + 0x188)).
Definition IT_CLX : Z := (addr! (AddrAU.f_inflate_table + 0x208)).
Definition itC1 : cfg := CFG [] [] [EVar 1%nat] [IT_CLH; IT_CLX] [].

Definition KCb (spb s1 pb S lo codes F cty : Z) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw s1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + 2 * lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cty
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw codes /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F.
Definition kcb_list : list reg := [2; 9; 19; 20; 21; 22; 23; 24; 25; 27]%bv.
Definition kcb_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kcb_list.

Lemma KCb_frame : forall spb s1 pb S lo codes F cty regs R L,
  kcb_kept L = true -> KCb spb s1 pb S lo codes F cty regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) -> KCb spb s1 pb S lo codes F cty R.
Proof using.
  intros spb s1 pb S lo codes F cty regs R L HL HK Hfr.
  unfold kcb_kept, kcb_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KCb in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

Lemma itm_count_n_bound : forall n lens lo j, Z.of_nat n < 65536 ->
  0 <= arr_get (itm_count_k lens lo (Z.of_nat n)) j <= Z.of_nat n.
Proof using.
  induction n as [|n IH]; intros lens lo j Hn.
  - rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, itm_count_k_step by lia. cbv zeta. rewrite arr_get_set.
    destruct (_ && _); [| specialize (IH lens lo j ltac:(lia)); lia].
    pose proof (IH lens lo (arr_get lens (lo + Z.of_nat n)) ltac:(lia)). rewrite wrap16_id by lia. lia.
Qed.
Lemma itm_count_k_bound : forall lens lo k, 0 <= k < 65536 -> forall j, 0 <= arr_get (itm_count_k lens lo k) j <= k.
Proof using. intros lens lo k Hk j. pose proof (itm_count_n_bound (Z.to_nat k) lens lo j ltac:(lia)) as H. rewrite Z2Nat.id in H by lia. exact H. Qed.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B. Let Hl15 := ib_l15 _ _ _ _ _ _ _ _ B.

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
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | idtac]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).

Definition SVin (SV : list (Z * nat * Z)) : Prop :=
  forall e, In e SV -> let '(o, w, _) := e in 8 <= o /\ o + Z.of_nat w <= 152.

Definition CLk (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - (F + 32)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - (S + 168 + 2 * lo)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * codes) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 16.

Local Ltac clt_sw := try side; try sh_rd; try symex_read_auto; guards.
Lemma blk_CLT : forall i m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= i < codes -> CLk regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * i) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if codes - i =? 1 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ m' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32 + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + i)))
                    (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + i)) + 1))
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + (i + 1)) * 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + (i + 1)) * 2)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * (i + 1))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hs1.
  fpi_facts FPI.
  intros i m cnt wk tb nxt bt SV regs HK HM Hi HC H10 H5 H12.
  pose proof (ITM_lens B _ _ _ _ _ _ _ HM) as Clens.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  set (len := arr_get lens (lo + i)) in *. set (c := arr_get cnt len) in *.
  assert (Hlen : 0 <= len <= 15) by (subst len; pose proof (Hblens (lo + i) ltac:(lia)); pose proof (Hl15 i ltac:(lia)); lia).
  assert (Hc : 0 <= c < 32768) by (subst c; apply Bc; lia).
  pose proof HK as HK'. kcb_destr HK. destruct HC as (C13 & C14 & C15 & C16 & C17).
  destruct (Z.eqb_spec (codes - i) 1) as [E1|E1].
  2: symexF_open s6a_segs itC1 30%nat [false; false; false; false; false; false; true]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(10, EVar 32%nat); (5, EVar 32%nat); (12, EVar 33%nat); (20, ELit 2147450880); (24, EVar 34%nat);
       (13, EVar 37%nat); (14, ELit 0); (15, EVar 38%nat); (16, EVar 39%nat); (17, ELit 16)]
      [(32%nat, 2^63); (33%nat, 2^10); (34%nat, 2^63); (35%nat, 16); (36%nat, 2^15); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^10)] NoRegions
      [S + 168 + (lo + i) * 2; 2 * i; F + 32; len; c; 2 ^ 64 - 1 - (F + 32); 2 ^ 64 - 1 - (S + 168 + 2 * lo); 2 * codes]
      NoVals F0 F0' RNG
      (mkst regs (((waddr! (AddrAU.f_inflate_table + 0x188)) : word)) m s6a_rom) R HR Hfr Hms.
  7: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
  11: obGA.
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
  1: symexF_open s6a_segs itC1 30%nat [false; false; false; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(10, EVar 32%nat); (5, EVar 32%nat); (12, EVar 33%nat); (20, ELit 2147450880); (24, EVar 34%nat);
       (13, EVar 37%nat); (14, ELit 0); (15, EVar 38%nat); (16, EVar 39%nat); (17, ELit 16)]
      [(32%nat, 2^63); (33%nat, 2^10); (34%nat, 2^63); (35%nat, 16); (36%nat, 2^15); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^10)] NoRegions
      [S + 168 + (lo + i) * 2; 2 * i; F + 32; len; c; 2 ^ 64 - 1 - (F + 32); 2 ^ 64 - 1 - (S + 168 + 2 * lo); 2 * codes]
      NoVals F0 F0' RNG
      (mkst regs (((waddr! (AddrAU.f_inflate_table + 0x188)) : word)) m s6a_rom) R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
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
  10: clt_sw.
  9: clt_sw.
  8: clt_sw.
  7: clt_sw.
  6: clt_sw.
  5: clt_sw.
  4: clt_sw.
  3: clt_sw.
  2: clt_sw.
  1: clt_sw.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CLT-LEFT" G end.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [do 2 f_equal; lia|].
  all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (10%bv : reg) as A10; symex_reg HR (5%bv : reg) as A5; symex_reg HR (12%bv : reg) as A12.
  all: split; [rewrite A10; f_equal; first [lia | brc | mlia]|].
  all: split; [rewrite A5; f_equal; first [lia | brc | mlia]|].
  all: split; [rewrite A12; f_equal; first [lia | brc | mlia]|].
  all: fr_weak Hfr.
Qed.

Lemma cl_loop : forall n i m wk tb nxt bt SV regs,
  n = Z.to_nat (codes - i) ->
  KC regs -> IM m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo i) wk tb nxt bt SV -> SVin SV -> 0 <= i < codes -> CLk regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * i) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ IM m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hs1.
  fpi_facts FPI.
  induction n as [|n IH]; intros i m wk tb nxt bt SV regs En HK HM HSV Hi HC H10 H5 H12; [lia|].
  destruct (blk_CLT i m _ wk tb nxt bt SV regs HK HM Hi HC H10 H5 H12) as (R1 & m1 & Hms1 & Em1 & HK1 & A10 & A5 & A12 & Hfr1).
  assert (HC1 : CLk R1).
  { destruct HC as (C13 & C14 & C15 & C16 & C17). unfold CLk.
    repeat split; (rewrite Hfr1 by reflexivity; assumption). }
  pose proof (itm_count_k_bound lens lo i ltac:(lia) (arr_get lens (lo + i))) as Hcb.
  assert (Ecnt : itm_count_k lens lo (i + 1) =
                 arr_set (itm_count_k lens lo i) (arr_get lens (lo + i)) (arr_get (itm_count_k lens lo i) (arr_get lens (lo + i)) + 1)).
  { rewrite itm_count_k_step by lia. cbv zeta. rewrite wrap16_id by lia. reflexivity. }
  assert (HM1 : IM m1 (itm_count_k lens lo (i + 1)) wk tb nxt bt SV).
  { rewrite Em1, Ecnt. apply (ITM_cnt_store B); [exact HM | | lia | exact HSV].
    pose proof (Hblens (lo + i) ltac:(lia)). pose proof (Hl15 i ltac:(lia)). lia. }
  destruct (Z.eqb_spec (codes - i) 1) as [E1|E1].
  - exists R1, m1. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo (i + 1)) by (f_equal; lia); exact HM1|].
    intros r Hr. apply Hfr1. exact Hr.
  - destruct (IH (i + 1) m1 wk tb nxt bt SV R1 ltac:(lia) HK1 HM1 HSV ltac:(lia) HC1 A10 A5 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Local Tactic Notation "clreg" string(tag) :=
  rewrite ?zw_not_both;
  first [ reflexivity | f_equal; first [lia | brc | mlia]
        | match goal with |- ?G => idtac tag G end; fail ].

Lemma blk_CL0 : forall m regs,
  KC regs ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x15c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if codes =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ (codes <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + 0) * 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + 0) * 2)
                             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * 0) /\ CLk R)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 10; 12; 13; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hlo Hs1.
  fpi_facts FPI.
  intros m regs HK. pose proof HK as HK'. kcb_destr HK. pose proof HS as (HS0 & HS1 & HS16).
  destruct (Z.eqb_spec codes 0) as [E0|E0];
    [ symexF s6a_segs itC1 20%nat [true] NoReads [(25, EVar 32%nat); (22, EVar 33%nat); (24, EVar 34%nat)]
        [(32%nat, 2^9); (33%nat, 2^63); (34%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC1 20%nat [false; false] NoReads [(25, EVar 32%nat); (22, EVar 33%nat); (24, EVar 34%nat)]
        [(32%nat, 2^9); (33%nat, 2^63); (34%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CL0-LEFT" G end.
  all: exists R; split; [exact Hms|].
  all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [intros Hc; first [lia |
         split; [symex_reg HR (10%bv : reg) as A10; rewrite A10; clreg "CL0-a0"|];
         split; [symex_reg HR (5%bv : reg) as A5; rewrite A5; clreg "CL0-t0"|];
         split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; clreg "CL0-a2"|];
         unfold CLk;
         split; [symex_reg HR (13%bv : reg) as A13; rewrite A13; clreg "CL0-a3"|];
         split; [symex_reg HR (14%bv : reg) as A14; rewrite A14;
                 replace (S + 168 + 2 * lo) with (S + 2 * (84 + lo)) by lia;
                 rewrite ?(mod2_of_mod16_both _ _ HS16); clreg "CL0-a4"|];
         split; [symex_reg HR (15%bv : reg) as A15; rewrite A15; clreg "CL0-a5"|];
         split; [symex_reg HR (16%bv : reg) as A16; rewrite A16; clreg "CL0-a6"|];
         symex_reg HR (17%bv : reg) as A17; rewrite A17; clreg "CL0-a7"]|].
  all: fr_weak Hfr.
Qed.

Lemma count_phase : forall m wk tb nxt bt SV regs,
  KC regs -> IM m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo 0) wk tb nxt bt SV -> SVin SV ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x15c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ IM m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hs1.
  fpi_facts FPI.
  intros m wk tb nxt bt SV regs HK HM HSV.
  destruct (blk_CL0 m regs HK) as (R1 & Hms1 & HK1 & Aregs & Hfr1).
  destruct (Z.eqb_spec codes 0) as [E0|E0]; [| destruct (Aregs E0) as (A10 & A5 & A12 & HC1)].
  - exists R1, m. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo 0) by (f_equal; lia); exact HM|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
  - destruct (cl_loop (Z.to_nat (codes - 0)) 0 m wk tb nxt bt SV R1 eq_refl HK1 HM HSV ltac:(lia) HC1 A10 A5 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
