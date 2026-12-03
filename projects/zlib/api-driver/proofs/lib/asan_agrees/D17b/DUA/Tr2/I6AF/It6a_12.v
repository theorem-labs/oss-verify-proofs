(*      SPEED EDITION (           ,           , proof only, statements SAME): text-local open split with goal-range closers (the 9-12 range as 11-12 then 9-10), access hook, one stack-region / side goal per sentence, a context-cut fast path for one sc goal; zify flag line #[local] from the start (           ) *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop, the count / next-symbol block (            +0x780 ..
   +0x818: huff updated from the backward increment, sym + 1, count[len] - 1 stored as a u16 (lh / sh: the model's
   wrap16); a zero count with len = max ends the loop (+0x9e4), else len = lens[lo + work[sym]]) and the sub-table test
   (+0x818: len > root and huff & mask <> low goes to +0x890). The model's pieces: I6S/S_It0's tr_huff / tr_c /
   tr_count / tr_brk / tr_len / tr_sub. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_7 It6a_8 It6a_11.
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
   6: obS_acc. 5: obS_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obS_sc. The engine is unchanged (    (1)). *)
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
(*               (helper for            ;     , text-local): the run's access / range / side-condition assertions as
   symexF_open's obF_acc / obF_sok / obF_sc, with two changes. (1) After the engine's cbn, the address terms
   x * 2 ^ 32 / 2 ^ 32 * 2 ^ 1 (the srai 32 / slli 1 of the index) become x * 2, as in hdx_side; the shadow byte and the
   base table read then match their facts as the extra ones do. (2) A range goal with a division goes straight to dlia:
   this text turns lia's own division handling off, so the engine's lia runs on such goals all failed first. *)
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
(*      (           ): the access / stack-region assertions after one context cut (Z arithmetic and rng facts),
   the plain obS closer as the fallback *)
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
(*      (           ): one stack-region goal per sentence (                   ): obS_sok's per-goal part, after
   obK_sok's context cut, the plain per-goal part as the fallback *)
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

(** the update of huff after the backward increment, as symex states it *)
Lemma huff_upd : forall c h, 0 <= c ->
  Z.land ((if c <? 1 then 1 else 0) + -1) (Z.land (c + -1) h + c) = (if negb (c =? 0) then Z.land h (c - 1) + c else 0).
Proof.
  intros c h Hc. destruct (Z.eqb_spec c 0) as [->|Hne]; cbn [negb].
  - reflexivity.
  - rewrite (proj2 (Z.ltb_ge c 1)) by lia. rewrite Z.add_0_l, Z.land_m1_l, (Z.land_comm (c + -1) h).
    replace (c + -1) with (c - 1) by lia. reflexivity.
Qed.
(* (sym + 1) << 32 >> 31 *)
Lemma div_sym : forall s, (s * 2 ^ 32 + 4294967296) / 2 ^ 31 = (s + 1) * 2.
Proof.
  intros s. replace (s * 2 ^ 32 + 4294967296) with ((s + 1) * 2 * 2 ^ 31) by lia.
  apply Z.div_mul. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC12: cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x86c)); (addr! (AddrA.f_inflate_table + 0xa34))] [].
Definition itC12s : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x684)); (addr! (AddrA.f_inflate_table + 0x8e4))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (shl32 1 (t_curr st))).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B.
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
Local Ltac km_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K27 & K13 & K14 & K12 & K8 & K18 & K26 & K3 & K4).
Local Ltac ms_destr HS := destruct HS as (S31 & S5 & S24 & S15 & S30).
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.
(* lens[lo + w], from the lens cells, at the address s6 + 2 w *)
Local Ltac lens_rd Clens i :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?mm (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
      eapply (u16_read_at sg mm (S + 168) 320 (arr_get lens) i a v Clens);
        [lia | apply Hblens; lia | try change (2 ^ 1) with 2; lia | reflexivity]
  end.

(** CT, +0x780: huff from incr, sym + 1, count[len] - 1; then +0x818 (len kept, or the next symbol's length) or
    +0x9e4 (a zero count at len = max: the loop's end) *)
Lemma blk_CT : forall st regs m tb,
  KM regs -> MSR S st regs -> IM65 m (t_count st) (t_work st) tb NXT bt (SVm st) ->
  getr regs 11 = zw (S_It0.tr_incr2 st) -> 0 <= S_It0.tr_incr2 st < 2 ^ 15 ->
  0 <= t_sym st < 288 -> 1 <= t_len st <= 15 -> 0 <= t_huff st < 65536 -> 1 <= mx <= 15 ->
  (S_It0.tr_c st = 0 -> t_len st <> mx ->
     t_sym st + 1 < 288 /\ 0 <= lo + arr_get (t_work st) (t_sym st + 1) < 320) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word) m s6a_rom)
                 (mkst R (if S_It0.tr_brk X st then ((waddr! (AddrA.f_inflate_table + 0xa34)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x86c)) : word)) m' s6a_rom)
   /\ IM65 m' (S_It0.tr_count st) (t_work st) tb NXT bt (SVm st)
   /\ KM R /\ getr R 31 = zw (t_sym st + 1) /\ getr R 24 = zw (S_It0.tr_huff st)
   /\ getr R 17 = zw (t_drop st) /\ getr R 30 = zw (S + 1384 + 4 * t_next st)
   /\ getr R 15 = zw (S_It0.tr_len X st) /\ MTR ty R
   /\ (forall r, reg_in r [5; 7; 10; 11; 15; 16; 24; 29; 31]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m tb HK HSt HM H11 Hi Hsym Hl Hh Hmx Hnext.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof (ib_amF _ _ _ _ _ _ _ _ B) as AmF.
  pose proof (ITM_lens B _ _ _ _ _ _ _ HM) as Clens.
  pose proof HM as HM'. destruct HM' as (_ & _ & Cw & Lw & Bw & _ & _ & _ & Cc & Lc & Bc & _ & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & _ & _ & _ & _ & _ & C72 & _).
  assert (Hmt : 0 <= it_match ty <= 257) by (destruct ty; cbn; lia).
  assert (HSVin : SVin (SVm st)) by (apply SVin_b; reflexivity).
  unfold S_It0.tr_count, S_It0.tr_brk, S_It0.tr_len, S_It0.tr_sym. fold (S_It0.tr_c st) in *.
  cbn [x_max x_lens x_lens_ofs itm_ctx]. rewrite (S_It0.wrap32_small (t_sym st + 1)) by lia.
  set (c := arr_get (t_count st) (t_len st)) in *.
  assert (Hc : 0 <= c < 65536) by (apply Bc; lia).
  assert (Etc : S_It0.tr_c st = wrap16 (c - 1)) by reflexivity.
  pose proof (wrap16_range (c - 1)) as Wc. change (2 ^ 16) with 65536 in Wc.
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  destruct (Z.eqb_spec (S_It0.tr_c st) 0) as [E0|E0]; [destruct (Z.eqb_spec (t_len st) mx) as [El|El] |];
    cbn [andb negb].
  all: match goal with
       | E : S_It0.tr_c _ = 0 |- _ => assert (C1 : c = 1) by (rewrite Etc, wrap16_mod in E; mlia)
       | E : S_It0.tr_c _ <> 0 |- _ => assert (C1 : c <> 1) by (intros Ec1; apply E; rewrite Etc, Ec1; reflexivity)
       end.
  - (* zero count at len = max: +0x9e4 *)
    symexF_open s6a_segs itC12 50%nat [false; false; true] [RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 40%nat)]
      [(15, EVar 32%nat); (23, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (31, EVar 35%nat);
       (24, EVar 36%nat); (14, EVar 37%nat); (9, EVar 42%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (40%nat, 2^16); (41%nat, 2^9); (42%nat, 2^63)]
      NoRegions [t_len st; F + 32; S_It0.tr_incr2 st; t_sym st; t_huff st; mx; 0; 0; c; it_match ty; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word) m s6a_rom) R HR Hfr Hms.
    6: obK_acc.
    5: obK_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obS_sc.
    all: try side. all: try sh_rd. all: try sh_sep. all: try symex_read_auto. all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-B" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (31%bv : reg)|]. split; [let A := fresh "A" in symex_reg HR (24%bv : reg) as A; rewrite A, huff_upd by lia; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S30|]. split; [keep Hfr S15|].
    split; [unfold MTR; rg HR (29%bv : reg)|]. fr_weak Hfr.
  - (* zero count, len < max: the next symbol's length *)
    destruct (Hnext E0 El) as (Hs1' & Hli).
    set (w' := arr_get (t_work st) (t_sym st + 1)) in *.
    assert (Hw' : 0 <= w' < 65536) by (apply Bw; lia).
    assert (Hl' : 0 <= arr_get lens (lo + w') < 65536) by (apply Hblens; lia).
    symexF_open s6a_segs itC12 50%nat [false; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat)]
      [(15, EVar 32%nat); (23, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (31, EVar 35%nat);
       (24, EVar 36%nat); (14, EVar 37%nat); (21, EVar 38%nat); (22, EVar 39%nat); (9, EVar 44%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (38%nat, 2^63);
       (39%nat, 2^63); (40%nat, 2^16); (41%nat, 2^16); (42%nat, 2^16); (43%nat, 2^9); (44%nat, 2^63)]
      NoRegions [t_len st; F + 32; S_It0.tr_incr2 st; t_sym st; t_huff st; mx; S + 808; S + 168 + 2 * lo; c; w';
                 arr_get lens (lo + w'); it_match ty; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word) m s6a_rom) R HR Hfr Hms.
    6: obK_acc.
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
    12: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    11: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    10: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    9: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    8: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    7: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    6: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    5: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div).
    13-16: first [ assumption | symex_read_auto | symex_auto ].
    12: first [ assumption | symex_read_auto | symex_auto ].
    11: first [ assumption | solve [ ob_keep; symex_auto ] | symex_read_auto | symex_auto ].
    9-10: first [ assumption | symex_read_auto | symex_auto ].
    5-8: first [ assumption | symex_read_auto | symex_auto ].
    1-4: first [ assumption | symex_read_auto | symex_auto ].
    all: rewrite ?div_sym. all: try change (2 ^ 1) with 2.
    all: try side. all: try sh_rd. all: try sh_sep. all: try symex_read_auto. all: try lens_rd Clens (lo + w'). all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-C" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (31%bv : reg)|]. split; [let A := fresh "A" in symex_reg HR (24%bv : reg) as A; rewrite A, huff_upd by lia; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S30|]. split; [rg HR (15%bv : reg)|].
    split; [unfold MTR; rg HR (29%bv : reg)|]. fr_weak Hfr.
  - (* non-zero count: +0x818, len kept *)
    symexF_open s6a_segs itC12 50%nat [false; true] [RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 40%nat)]
      [(15, EVar 32%nat); (23, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (31, EVar 35%nat);
       (24, EVar 36%nat); (14, EVar 37%nat); (9, EVar 42%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (40%nat, 2^16); (41%nat, 2^9); (42%nat, 2^63)]
      NoRegions [t_len st; F + 32; S_It0.tr_incr2 st; t_sym st; t_huff st; mx; 0; 0; c; it_match ty; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word) m s6a_rom) R HR Hfr Hms.
    6: obK_acc.
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
    8: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    7: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    6: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    5: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obS_sc.
    all: try side. all: try sh_rd. all: try sh_sep. all: try symex_read_auto. all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-A" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (31%bv : reg)|]. split; [let A := fresh "A" in symex_reg HR (24%bv : reg) as A; rewrite A, huff_upd by lia; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S30|]. split; [keep Hfr S15|].
    split; [unfold MTR; rg HR (29%bv : reg)|]. fr_weak Hfr.
Qed.

(** SBC, +0x818: len <= root, or huff & mask = low: back to +0x630; else +0x890 with t2 = huff & mask *)
Lemma blk_SBC : forall st regs m cnt tb h len,
  KM regs -> getr regs 24 = zw h -> getr regs 15 = zw len ->
  IM65 m cnt (t_work st) tb NXT bt (SVm st) ->
  0 <= h < 2 ^ 16 -> 0 <= len <= 15 -> 1 <= root <= 15 ->
  (t_low st = 4294967295 \/ 0 <= t_low st < 2 ^ 32) ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x86c)) : word) m s6a_rom)
     (mkst R (if (root <? len) && negb (Z.land h (2 ^ root - 1) =? t_low st)
              then ((waddr! (AddrA.f_inflate_table + 0x8e4)) : word)
              else ((waddr! (AddrA.f_inflate_table + 0x684)) : word)) m s6a_rom)
   /\ (root < len -> getr R 6 = zw (Z.land h (2 ^ root - 1)))
   /\ (forall r, reg_in r [6; 10]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m cnt tb h len HK H24 H15 HM Hh Hl Hr Hlow.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & _ & _ & _ & C56 & C64 & _).
  assert (P : 1 <= 2 ^ root <= 2 ^ 15) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (La : 0 <= Z.land h (2 ^ root - 1) <= 2 ^ root - 1)
    by (split; [apply Z.land_nonneg; left; lia | apply S_It0.land_le_r; lia]).
  assert (Lv : 0 <= lowv (t_low st) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  pose proof HK as HK'. km_destr HK.
  destruct (Z.ltb_spec root len) as [Er|Er]; cbn [andb].
  - destruct (Z.eqb_spec (Z.land h (2 ^ root - 1)) (t_low st)) as [Eq|Eq]; cbn [negb].
    + assert (G : Z.land h (2 ^ root - 1) = lowv (t_low st) mod 2 ^ 64).
      { unfold lowv. destruct (Z.eqb_spec (t_low st) 4294967295); [exfalso; lia | rewrite Z.mod_small; lia]. }
      symexF s6a_segs itC12s 10%nat [false; true] [RVal (EVar 35%nat); RVal (EVar 36%nat)]
        [(13, EVar 32%nat); (15, EVar 33%nat); (24, EVar 34%nat); (9, EVar 37%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^16); (35%nat, 2^16); (36%nat, 2^64); (37%nat, 2^63)] NoRegions
        [root; len; h; 2 ^ root - 1; lowv (t_low st) mod 2 ^ 64; s1] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x86c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: try symexF_acc.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SBC-LEFT-E" G end.
      exists R. split; [exact Hms|]. split; [intros _; rg HR (6%bv : reg) | fr_weak Hfr].
    + assert (G : Z.land h (2 ^ root - 1) <> lowv (t_low st) mod 2 ^ 64).
      { unfold lowv. destruct (Z.eqb_spec (t_low st) 4294967295); [change (-1 mod 2 ^ 64) with 18446744073709551615; lia|].
        rewrite Z.mod_small; lia. }
      symexF s6a_segs itC12s 10%nat [false; false] [RVal (EVar 35%nat); RVal (EVar 36%nat)]
        [(13, EVar 32%nat); (15, EVar 33%nat); (24, EVar 34%nat); (9, EVar 37%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^16); (35%nat, 2^16); (36%nat, 2^64); (37%nat, 2^63)] NoRegions
        [root; len; h; 2 ^ root - 1; lowv (t_low st) mod 2 ^ 64; s1] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x86c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: try symexF_acc.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SBC-LEFT-N" G end.
      exists R. split; [exact Hms|]. split; [intros _; rg HR (6%bv : reg) | fr_weak Hfr].
  - symexF s6a_segs itC12s 10%nat [true] NoReads [(13, EVar 32%nat); (15, EVar 33%nat)] [(32%nat, 16); (33%nat, 16)]
      NoRegions [root; len] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x86c)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SBC-LEFT-R" G end.
    exists R. split; [exact Hms|]. split; [intros; lia | fr_weak Hfr].
Qed.
End Walk.
End FXG.
