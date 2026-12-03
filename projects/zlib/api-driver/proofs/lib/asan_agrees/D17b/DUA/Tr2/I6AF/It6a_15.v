(*                             speed edition (proof only, statements SAME): a text-local #[local] symexF_acc_hook0 fast path, mlia with empty-context / keep_arith fast paths before its original body, and the run by a text-local symexF_open (one sentence per assertion; the access closer after one context cut to Z arithmetic and rng facts, the plain closer as its fallback); no step 3; the zify flag line #[local] (the     's              ); c19 worst sentence 0.93 s u, was 11.6 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's new sub-table, the stores (            +0x938 .. +0x9b8 and
   +0x620 .. +0x630): used' into slot 32; shadow_of (&table) checked again (slot 24); the root table's entry at
   *table + 4 low: op = curr, bits = root, val = next' - table with next' = next + (1 << curr_old) (slot 80), each
   store checked; drop = root; slots 80 / 64 := 1 << curr, low. *)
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
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC15 : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x684))] [].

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

(*     (2) /      (           , proof only): fast paths for whole-context lia / mlia side goals. is_arithZ / keep_arith
   after            's                 (keep only the Z-arithmetic Prop facts); kq_clear empties the context;
   keep_arith_nodiv also drops the facts with a division or modulo (Z.to_euclidean_division_equations generalizes every
   one of them). Each use keeps the original tactic as its LAST alternative, so every goal it closed is still closed. *)
Local Ltac kq_clear := let X := fresh "kq" in pose proof I as X; clear - X.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac keep_arith_nodiv :=
  keep_arith;
  repeat match goal with
         | H : context [Z.div _ _] |- _ => clear H
         | H : context [Z.modulo _ _] |- _ => clear H
         end.
Local Ltac slia := first [ solve [ keep_arith; lia ] | lia ].
Local Ltac mlia := first [ solve [ kq_clear; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith_nodiv; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith; Z.to_euclidean_division_equations; lia ]
                         | (Z.to_euclidean_division_equations; lia) ].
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
Local Ltac rgm HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm; zrw; mlia.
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

(** ITM_tb_store3 with the stored bytes up to equality *)
Lemma ITM_tb_store3' : forall CB m cnt wk tb nxt bt' SV j op bits val a bs1 bs2 bs3,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> SVin SV -> 0 <= j < 1444 -> a = S + 1384 + 4 * j ->
  bs1 = Z_to_le_bytes 1 op -> bs2 = Z_to_le_bytes 1 bits -> bs3 = Z_to_le_bytes 2 val ->
  ITMEM M0 S pb F s1 CB (wbytes (wbytes (wbytes m (zw a) bs1) (zw (a + 1)) bs2) (zw (a + 2)) bs3)
    cnt wk (arr_set tb j (code_pack op bits val)) nxt bt' SV.
Proof. intros. subst bs1 bs2 bs3. apply (ITM_tb_store3 B); assumption. Qed.

Lemma lowv_small : forall l, 0 <= l < 2 ^ 31 -> lowv l = l.
Proof. intros l Hl. unfold lowv. destruct (Z.eqb_spec l 4294967295); [lia | reflexivity]. Qed.

(** NS2b, +0x938 -> +0x630 *)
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
Lemma blk_NS2b : forall st regs m cnt tb cu low nxi used',
  KM regs -> IM65 m cnt (t_work st) tb NXT bt (SVm st) ->
  getr regs 17 = zw used' -> getr regs 7 = zw cu -> getr regs 1 = zw root -> getr regs 6 = zw low ->
  getr regs 25 = zw 1 -> getr regs 30 = zw (S + 1384 + 4 * nxi) ->
  0 <= used' < 2 ^ 17 -> 1 <= cu <= 14 -> 0 <= low < 2 ^ 15 -> 0 <= t_curr st <= 15 -> 1 <= root <= 15 ->
  0 <= nx <= nxi -> nx + low < 1444 -> nxi + 2 ^ t_curr st - nx < 65536 -> nxi < 2 ^ 20 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x988)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m' s6a_rom)
   /\ IM65 m' cnt (t_work st) (arr_set tb (nx + low) (code_pack cu root (nxi + 2 ^ t_curr st - nx))) NXT bt
          (SVM S F root ty used' low (2 ^ cu))
   /\ KM R /\ getr R 17 = zw root /\ getr R 30 = zw (S + 1384 + 4 * (nxi + 2 ^ t_curr st))
   /\ (forall r, reg_in r [5; 6; 10; 11; 16; 17; 30]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m cnt tb cu low nxi used' HK HM H17 H6 H29 H7 H28 H30 Hu Hc Hl Hcur Hr Hn1 Hn2 Hn3 Hn4.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'. pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & C24 & _ & _ & _ & _ & _ & _ & C80 & C88 & _).
  rewrite (S_It0.shl32_1 (t_curr st)) in C80 by lia.
  assert (P : 1 <= 2 ^ cu <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (Pc : 1 <= 2 ^ t_curr st <= 2 ^ 15) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (HSV1 : SVin (svrep (SVm st) 32 used')) by (apply SVin_b; reflexivity).
  assert (Esv : SVM S F root ty used' low (2 ^ cu)
                = svrep (svrep (svrep (SVm st) 32 used') 80 (2 ^ cu)) 64 low) by reflexivity.
  assert (Htsh : 0 <= (S + 160) / 2 ^ 3 + 2147450880 < 2 ^ 64) by mlia.
  (* the shadow byte of &table against s1's frame: shadow bytes are no client bytes (LayoutA) *)
  assert (Hsep : forall b c, s1 <= b -> c <= s1 + 224 ->
            (S + 160) / 2 ^ 3 + 2147450880 + 1 <= b \/ c <= (S + 160) / 2 ^ 3 + 2147450880).
  { intros b c Hb0 Hc0. pose proof AmS as AmSx. pose proof Ams as Amsx.
    unfold amem_rng, SHB, HIGHMEM_LO in AmSx, Amsx. mlia. }
  pose proof HK as HK'. km_destr HK.
  symexF_open s6a_segs itC15 40%nat [false; false; false; false]
    [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit 0); RVal (EVar 42%nat)]
    [(17, EVar 32%nat); (9, EVar 33%nat); (20, ELit 2147450880); (6, EVar 34%nat); (7, EVar 35%nat); (13, EVar 36%nat);
     (30, EVar 37%nat); (1, EVar 38%nat); (25, ELit 1)]
    [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 16); (36%nat, 16); (37%nat, 2^63); (38%nat, 16);
     (39%nat, 2^63); (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^16)] NoRegions
    [used'; s1; low; cu; root; S + 1384 + 4 * nxi; root; (S + 160) / 2 ^ 3 + 2147450880; S + 160; S + 1384 + 4 * nx;
     2 ^ t_curr st] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x988)) : word) m s6a_rom) R HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try change (2 ^ 2) with 4. all: try side. all: try sh_rd. all: try sh_sep. all: try cell_rd.
  all: try (apply Hsep; lia). all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2b-LEFT" G end.
  exists R; eexists; split; [exact Hms|].
  split.
  { rewrite Esv.
    eapply (ITM_slot_rep B); [ | lia | apply bytes8_eq; zrw; mlia | reflexivity | reflexivity | lia | lia ].
    eapply (ITM_slot_rep B); [ | lia | apply bytes8_eq; zrw; mlia | reflexivity | reflexivity | lia | lia ].
    eapply ITM_tb_store3'; [ | exact HSV1 | lia | lia | reflexivity | reflexivity | apply bytes2_eq; mlia ].
    eapply (ITM_slot_rep B); [ exact HM | lia | reflexivity | reflexivity | reflexivity | lia | lia ]. }
  split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  split; [rg HR (17%bv : reg)|]. split; [rgm HR (30%bv : reg) | fr_weak Hfr].
Qed.
End Walk.
End FXG.
