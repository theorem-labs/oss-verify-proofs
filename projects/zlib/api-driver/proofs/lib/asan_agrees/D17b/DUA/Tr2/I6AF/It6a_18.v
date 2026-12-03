(*                             speed edition (proof only, statements SAME):      step 3 (text-local LiaFastL ed.4), a text-local #[local] symexF_acc_hook0 fast path, and both runs by a text-local symexF_open (one sentence per assertion; the access closer after one context cut to Z arithmetic and rng facts, the plain closer as its fallback); c16 worst sentence 1.75 s u, was 4.44 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table after the main loop (            +0x9e4 .. +0xab8): the final
   incomplete entry (huff <> 0: op 64, bits len - drop, val 0 at next + huff, three checked stores), then the
   write-back: *table += 4 used (shadow_of (&table) checked again, slot 24) and *bits = root (its shadow byte through
   a2, set at +0x1e0), a0 = 0. ITMEM's next / bits cells take the new values. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_7 It6a_8.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*      step 3 (    , text-local): LiaFastL ed.4's lia_fast for this text only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed. *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.

Lemma bytes4_eq : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> Z_to_le_bytes 4 a = Z_to_le_bytes 4 b.
Proof.
  intros a b H. cbn [Z_to_le_bytes]. rewrite !Z.shiftr_div_pow2 by lia.
  f_equal; [|f_equal; [|f_equal; [|f_equal]]]; apply bv8_mod; Z.to_euclidean_division_equations; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC18a: cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0xa90))] [].
Definition itC18b : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0xac4))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (shl32 1 (t_curr st))).
Local Notation NXT := (S + 1384 + 4 * nx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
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

(* sh_sep with the shadow byte's end as symex writes it, x / 8 + SHB + 1 *)
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

(** *table's and *bits's stores *)
Lemma ITM_nxt_store : forall CB m cnt wk tb nxt bt' SV v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> SVin SV -> a = S + 160 -> bs = Z_to_le_bytes 8 v ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb v bt' SV.
Proof.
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
Proof.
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

(** FE at 1.4, +0xa34 -> +0xa90: a6 = used (slot 32); huff <> 0: the entry 64 / len - drop / 0 at next + huff (the
    bits byte is t1) *)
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
Lemma blk_FE : forall st regs m,
  KM regs -> MSR S st regs -> getr regs 6 = zw (t_len st - t_drop st) ->
  IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt (SVm st) ->
  0 <= t_drop st <= t_len st -> t_len st <= 15 -> 0 <= t_huff st < 65536 -> 0 <= t_next st ->
  (t_huff st <> 0 -> 0 <= t_next st + t_huff st < 1444) -> 0 <= t_used st < 65536 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa34)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0xa90)) : word) m' s6a_rom)
   /\ IM65 m' (t_count st) (t_work st)
          (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
           else t_tbl st) NXT bt (SVm st)
   /\ getr R 16 = zw (t_used st)
   /\ (forall r, reg_in r [10; 11; 14; 16; 24]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m HK HSt H7 HM Hd Hl Hh Hn Hj Hu.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'.
  assert (HSVin : SVin (SVm st)) by (apply SVin_b; reflexivity).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & C32 & _).
  pose proof HSt as HSt'. destruct HSt' as (_ & _ & S24 & _ & S30).
  pose proof HK as HK'. destruct HK' as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K27 & K13 & K14 & K12 & K8 & K18 & K26 & K3 & K4).
  destruct (Z.eqb_spec (t_huff st) 0) as [E0|E0]; cbn [negb].
  - symexF s6a_segs itC18a 10%nat [true] [RVal (EVar 33%nat)] [(24, EVar 32%nat); (9, EVar 34%nat)]
      [(32%nat, 2^16); (33%nat, 2^16); (34%nat, 2^63)] NoRegions [t_huff st; t_used st; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa34)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FE-LEFT-0" G end.
    exists R, m. split; [exact Hms|]. split; [exact HM|]. split; [rg HR (16%bv : reg) | fr_weak Hfr].
  - specialize (Hj E0).
    symexF_open s6a_segs itC18a 30%nat [false; false; false; false]
      [RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
      [(24, EVar 32%nat); (30, EVar 33%nat); (20, ELit 2147450880); (6, EVar 34%nat); (9, EVar 36%nat)]
      [(32%nat, 2^16); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^16); (36%nat, 2^63)] NoRegions
      [t_huff st; S + 1384 + 4 * t_next st; t_len st - t_drop st; t_used st; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa34)) : word) m s6a_rom) R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: try change (2 ^ 2) with 4. all: try side. all: try sh_rd. all: try sh_sep. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FE-LEFT-1" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply (ITM_tb_store3 B); [exact HM | exact HSVin | lia | lia]|].
    split; [rg HR (16%bv : reg) | fr_weak Hfr].
Qed.

(** WB, +0xa90 -> +0xac4: *table += 4 used (a6), *bits = root, a0 = 0 *)
Lemma blk_WB : forall regs m cnt wk tb used low fill,
  getr regs 9 = zw s1 -> getr regs 19 = zw pb -> getr regs 20 = zw SHB -> getr regs 13 = zw root ->
  getr regs 12 = zw (pb / 2 ^ 3 + 2147450880) -> getr regs 16 = zw used ->
  IM65 m cnt wk tb NXT bt (SVM S F root ty used low fill) -> 0 <= used < 65536 -> 1 <= root <= 15 -> 0 <= nx < 1444 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa90)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m' s6a_rom)
   /\ IM65 m' cnt wk tb (S + 1384 + 4 * (nx + used)) root (SVM S F root ty used low fill)
   /\ getr R 10 = zw 0
   /\ (forall r, reg_in r [10; 11; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m cnt wk tb used low fill H9 H19 H20 H13 H12 H16 HM Hu Hr Hnx.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'.
  assert (HSVin : SVin (SVM S F root ty used low fill)) by (apply SVin_b; reflexivity).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & C24 & C32 & _ & _ & _ & _ & _ & _ & C88 & _).
  assert (Htsh : 0 <= (S + 160) / 2 ^ 3 + 2147450880 < 2 ^ 64) by mlia.
  assert (Hpbs : 0 <= pb / 2 ^ 3 + 2147450880 < 2 ^ 63) by mlia.
  symexF_open s6a_segs itC18b 20%nat [false; false]
    [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (19, EVar 33%nat); (20, ELit 2147450880); (13, EVar 34%nat); (12, EVar 35%nat); (16, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^16); (38%nat, 2^63);
     (39%nat, 2^63)] NoRegions
    [s1; pb; root; pb / 2 ^ 3 + 2147450880; (S + 160) / 2 ^ 3 + 2147450880; used; S + 160; S + 1384 + 4 * nx]
    NoVals F0 F0' RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa90)) : word) m s6a_rom) R HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try change (2 ^ 2) with 4. all: try side. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try cell_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WB-LEFT" G end.
  exists R; eexists; split; [exact Hms|].
  split.
  { eapply ITM_bt_store; [ | exact HSVin | lia | first [reflexivity | apply bytes4_eq; mlia]].
    eapply ITM_nxt_store; [exact HM | exact HSVin | lia | apply bytes8_eq; mlia]. }
  split; [rg HR (10%bv : reg) | fr_weak Hfr].
Qed.
End Walk.
End FXG.
