(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop, the replication of the entry (            +0x6c0 ..
   +0x760): t2 = len - drop, s9 = -incr, t1 = (huff >> drop) - incr, t4 = fill = 1 << curr; per trip the entry's three
   checked stores (op byte, bits byte, val u16) at next + (huff >> drop) + fill - incr, then fill -= incr. The loop
   head is +0x6e8 (after the entry's address), so the address is a register the trips carry. The table follows the
   model's fill_body (I6S/S_It0) trip by trip, ITM_tb_store3 per entry. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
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
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed.
   (         , helper under               this block word for word from            's            , as in its It6a_1) *)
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
(*     (2) /      (           , proof only): fast paths for whole-context lia / mlia side goals. is_arithZ / keep_arith
   after            's                 (keep only the Z-arithmetic Prop facts); kq_clear empties the context;
   keep_arith_nodiv also drops the facts with a division or modulo (Z.to_euclidean_division_equations generalizes every
   one of them). Each use keeps the original tactic as its LAST alternative, so every goal it closed is still closed.
   (           this block word for word from            's              ; used in guards and rgm below) *)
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma zaluw_m1u : forall op b, zaluw op 18446744073709551615 b = zaluw op (-1) b.
Proof. intros op b. unfold zaluw. do 3 f_equal. all: try (apply zw_eqm; reflexivity). Qed.

Definition itC10a : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x738))] [].
Definition itC10 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x738)); (addr! (AddrA.f_inflate_table + 0x7b0))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (shl32 1 (t_curr st))).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation HDv st := (Z.shiftr (t_huff st) (t_drop st)).
Local Notation INC st := (2 ^ (t_len st - t_drop st)).
Local Notation FIL st := (2 ^ t_curr st).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac zrw :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?zaluw_m1u; rewrite ?zaluw_srl_small by lia; rewrite ?zaluw_sll_m1 by lia.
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
(*     (         ): guards and rgm try keep_arith first (lia / mlia over the Z-arithmetic facts only); the original
   whole-context tactics follow as before, so a goal either closes as before or is left as before (was 1.9 s for one
   `all: guards.` sweep) *)
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ =>
  first [solve [keep_arith; brc] | solve [keep_arith; mlia] | brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
(* a register up to mod 2 ^ 64; E turns huff / 2 ^ drop into the shiftr atom *)
Local Ltac rgm HR q E := let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm; zrw; rewrite ?E;
  first [solve [keep_arith; mlia] | mlia].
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
Local Ltac keep_all Hfr :=
  repeat split; match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity end; assumption.
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

Lemma hd_bounds : forall st, 0 <= t_drop st -> 0 <= t_huff st < 65536 ->
  t_huff st / 2 ^ t_drop st = HDv st /\ 0 <= HDv st <= t_huff st.
Proof.
  intros st Hd Hh. rewrite Z.shiftr_div_pow2 by lia. split; [reflexivity|].
  assert (1 <= 2 ^ t_drop st) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia].
Qed.

(** RP0, +0x6c0 -> +0x6e8: the replication's registers and the first entry's address *)
Lemma blk_RP0 : forall st regs m op val,
  KM regs -> MSR S st regs -> IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt (SVm st) ->
  getr regs 1 = zw op -> getr regs 28 = zw val ->
  0 <= t_drop st <= t_len st -> t_len st <= 15 -> t_len st - t_drop st <= t_curr st <= 15 -> 0 <= t_huff st < 65536 ->
  0 <= t_next st -> t_next st + HDv st + FIL st - INC st < 1444 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x710)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_table + 0x738)) : word) m s6a_rom)
   /\ KM R /\ MSR S st R /\ getr R 1 = zw op /\ getr R 28 = zw val
   /\ getr R 6 = zw (t_len st - t_drop st) /\ getr R 25 = zw (2 ^ 64 - INC st)
   /\ getr R 7 = zw (HDv st + (2 ^ 64 - INC st)) /\ getr R 29 = zw (FIL st)
   /\ getr R 10 = zw (S + 1384 + 4 * (t_next st + HDv st + FIL st - INC st))
   /\ (forall r, reg_in r [6; 7; 10; 25; 29]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m op val HK HSt HM H1 H28 Hd Hl Hc Hh Hn Hj.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & C80 & _).
  rewrite (S_It0.shl32_1 (t_curr st)) in C80 by lia.
  assert (P1 : 1 <= INC st <= FIL st) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (P2 : FIL st <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  destruct (hd_bounds st ltac:(lia) Hh) as (Ehd & Hhd).
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  symF_open s6a_segs itC10a 20%nat (@nil bool) [RVal (EVar 37%nat)]
    [(24, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat); (30, EVar 35%nat); (9, EVar 36%nat)]
    [(32%nat, 2^16); (33%nat, 16); (34%nat, 16); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^16)] NoRegions
    [t_huff st; t_drop st; t_len st; S + 1384 + 4 * t_next st; s1; FIL st] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x710)) : word) m s6a_rom) R HR Hfr Hms.
  6: symF_ob_acc.
  5: symF_ob_sok.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: try side. all: try cell_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "RP0-LEFT" G end.
  exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  split; [unfold MSR; keep_all Hfr|]. split; [keep Hfr H1|]. split; [keep Hfr H28|].
  split; [rgm HR (6%bv : reg) Ehd|]. split; [rgm HR (25%bv : reg) Ehd|]. split; [rgm HR (7%bv : reg) Ehd|].
  split; [rgm HR (29%bv : reg) Ehd|].
  (* B6 (C): register 10 closed as rgm does, with the context cut down to the lemma's own arithmetic facts before
     the euclidean-division step (a proof-only change: the step ran over the whole context) *)
  split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; apply zw_eqm; zrw; rewrite ?Ehd;
          clear - P1 P2 Hhd Hd Hl Hc Hh Hn Hj; mlia|].
  fr_weak Hfr.
Qed.

(** RPT, +0x6e8 -> +0x6e8 / +0x760: one entry (op / bits / val) at next + (huff >> drop) + f - incr, f -= incr *)
Lemma blk_RPT : forall st regs m tb op val f,
  KM regs -> MSR S st regs -> IM65 m (t_count st) (t_work st) tb NXT bt (SVm st) ->
  getr regs 1 = zw op -> getr regs 28 = zw val -> getr regs 6 = zw (t_len st - t_drop st) ->
  getr regs 25 = zw (2 ^ 64 - INC st) -> getr regs 7 = zw (HDv st + (2 ^ 64 - INC st)) -> getr regs 29 = zw f ->
  getr regs 10 = zw (S + 1384 + 4 * (t_next st + HDv st + f - INC st)) ->
  0 <= op < 65536 -> 0 <= val < 65536 -> 0 <= t_drop st <= t_len st -> t_len st <= 15 ->
  1 <= INC st -> INC st <= f <= 2 ^ 15 -> (f - INC st = 0 \/ INC st <= f - INC st) ->
  0 <= HDv st < 65536 -> 0 <= t_next st -> t_next st + HDv st + f - INC st < 1444 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x738)) : word) m s6a_rom)
                 (mkst R (if f - INC st =? 0 then ((waddr! (AddrA.f_inflate_table + 0x7b0)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x738)) : word)) m' s6a_rom)
   /\ IM65 m' (t_count st) (t_work st)
          (arr_set tb (t_next st + (HDv st + (f - INC st))) (code_pack op (t_len st - t_drop st) val)) NXT bt (SVm st)
   /\ KM R /\ MSR S st R /\ getr R 1 = zw op /\ getr R 28 = zw val /\ getr R 6 = zw (t_len st - t_drop st)
   /\ getr R 25 = zw (2 ^ 64 - INC st) /\ getr R 7 = zw (HDv st + (2 ^ 64 - INC st)) /\ getr R 29 = zw (f - INC st)
   /\ (f - INC st <> 0 -> getr R 10 = zw (S + 1384 + 4 * (t_next st + HDv st + (f - INC st) - INC st)))
   /\ (forall r, reg_in r [5; 10; 11; 16; 29]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m tb op val f HK HSt HM H1 H28 H7 H25 H6 H29 H10 Hop Hval Hd Hl Hi Hf Hf2 Hhd Hn Hj.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'.
  assert (HSVin : SVin (SVm st)) by (apply SVin_b; reflexivity).
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  destruct (Z.eqb_spec (f - INC st) 0) as [E0|E0].
  1: symF_open s6a_segs itC10 30%nat [false; false; false; false] [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
        [(10, EVar 32%nat); (7, ESub (EVar 33%nat) (EVar 34%nat)); (25, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat);
         (1, EVar 36%nat); (6, EVar 37%nat); (28, EVar 38%nat); (20, ELit 2147450880); (30, EVar 39%nat)]
        [(32%nat, 2^63); (33%nat, 2^16); (34%nat, 2^16); (35%nat, 2^16); (36%nat, 2^16); (37%nat, 16); (38%nat, 2^16);
         (39%nat, 2^63)] NoRegions
        [S + 1384 + 4 * (t_next st + HDv st + f - INC st); HDv st; INC st; f; op; t_len st - t_drop st; val;
         S + 1384 + 4 * t_next st] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x738)) : word) m s6a_rom) R HR Hfr Hms.
  8: symF_open s6a_segs itC10 30%nat [false; false; false; true] [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
        [(10, EVar 32%nat); (7, ESub (EVar 33%nat) (EVar 34%nat)); (25, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat);
         (1, EVar 36%nat); (6, EVar 37%nat); (28, EVar 38%nat); (20, ELit 2147450880); (30, EVar 39%nat)]
        [(32%nat, 2^63); (33%nat, 2^16); (34%nat, 2^16); (35%nat, 2^16); (36%nat, 2^16); (37%nat, 16); (38%nat, 2^16);
         (39%nat, 2^63)] NoRegions
        [S + 1384 + 4 * (t_next st + HDv st + f - INC st); HDv st; INC st; f; op; t_len st - t_drop st; val;
         S + 1384 + 4 * t_next st] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x738)) : word) m s6a_rom) R HR Hfr Hms.
  (*     (         ): the two runs opened (run 1 = goals 1-7, run 2 = goals 8-14); each side assertion one sentence, last goal first *)
  13: symF_ob_acc.
  12: symF_ob_sok.
  11: symF_ob_fb.
  10: symF_ob_vb.
  9: symF_ob_pins.
  8: symF_ob_sc.
  6: symF_ob_acc.
  5: symF_ob_sok.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: try side. all: try sh_rd. all: try sh_sep. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "RPT-LEFT" G end.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply (ITM_tb_store3 B); [exact HM | exact HSVin | lia | lia]|].
  all: split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  all: split; [unfold MSR; keep_all Hfr|]. all: split; [keep Hfr H1|]. all: split; [keep Hfr H28|].
  all: split; [keep Hfr H7|]. all: split; [keep Hfr H25|]. all: split; [keep Hfr H6|].
  all: split; [rgm HR (29%bv : reg) H1|].
  - split; [intros; lia | fr_weak Hfr].
  - (*     (         ): the bound the register needs, out of the disjunction Hf2 (keep_arith keeps no disjunction;
       a       showed rgm's whole-context mlia at 1.8 s here) *)
    assert (Hge : INC st <= f - INC st) by (destruct Hf2 as [Hz|Hz]; [exfalso; exact (E0 Hz) | exact Hz]).
    split; [intros _; rgm HR (10%bv : reg) H1 | fr_weak Hfr].
Qed.

(** the replication: k + 1 trips while fill = (k + 1) incr; the table is the model's fill loop *)
Lemma rp_loop : forall k st regs m tb op val f n,
  f = (Z.of_nat k + 1) * INC st -> Z.of_nat k + 1 <= n ->
  KM regs -> MSR S st regs -> IM65 m (t_count st) (t_work st) tb NXT bt (SVm st) ->
  getr regs 1 = zw op -> getr regs 28 = zw val -> getr regs 6 = zw (t_len st - t_drop st) ->
  getr regs 25 = zw (2 ^ 64 - INC st) -> getr regs 7 = zw (HDv st + (2 ^ 64 - INC st)) -> getr regs 29 = zw f ->
  getr regs 10 = zw (S + 1384 + 4 * (t_next st + HDv st + f - INC st)) ->
  0 <= op < 65536 -> 0 <= val < 65536 -> 0 <= t_drop st <= t_len st -> t_len st <= 15 ->
  1 <= INC st -> f <= 2 ^ 15 ->
  0 <= HDv st < 65536 -> 0 <= t_next st -> t_next st + HDv st + f - INC st < 1444 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x738)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_inflate_table + 0x7b0)) : word) m' s6a_rom)
   /\ IM65 m' (t_count st) (t_work st)
          (snd (loopZ n (S_It0.fill_body (code_pack op (t_len st - t_drop st) val) (INC st) (HDv st) (t_next st)) (f, tb)))
          NXT bt (SVm st)
   /\ KM R /\ MSR S st R /\ getr R 1 = zw op /\ getr R 28 = zw val /\ getr R 6 = zw (t_len st - t_drop st)
   /\ getr R 25 = zw (2 ^ 64 - INC st) /\ getr R 7 = zw (HDv st + (2 ^ 64 - INC st)) /\ getr R 29 = zw 0
   /\ (forall r, reg_in r [5; 10; 11; 16; 29]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction k as [|k IH]; intros st regs m tb op val f n Ef Hn HK HSt HM H1 H28 H7 H25 H6 H29 H10 Hop Hval Hd Hl Hi Hf
    Hhd Hnx Hj.
  - destruct (blk_RPT st regs m tb op val f HK HSt HM H1 H28 H7 H25 H6 H29 H10 Hop Hval Hd Hl Hi ltac:(lia)
                ltac:(left; lia) Hhd Hnx Hj)
      as (R & m' & Hms & HM' & HK' & HS' & A1 & A28 & A7 & A25 & A6 & A29 & _ & Hfr).
    replace (f - INC st =? 0) with true in Hms by (symmetry; apply Z.eqb_eq; lia).
    exists R, m'. split; [exact Hms|].
    split.
    { rewrite S_It0.fill_last by first [lia | rewrite S_It0.wrap32_small by lia; lia]. cbn [snd].
      replace (t_next st + (HDv st + 0)) with (t_next st + (HDv st + (f - INC st))) by lia. exact HM'. }
    split; [exact HK'|]. split; [exact HS'|]. split; [exact A1|]. split; [exact A28|]. split; [exact A7|].
    split; [exact A25|]. split; [exact A6|]. split; [rewrite A29; f_equal; lia | exact Hfr].
  - destruct (blk_RPT st regs m tb op val f HK HSt HM H1 H28 H7 H25 H6 H29 H10 Hop Hval Hd Hl Hi ltac:(lia)
                ltac:(right; lia) Hhd Hnx Hj)
      as (R1 & m1 & Hms1 & HM1 & HK1 & HS1 & A1 & A28 & A7 & A25 & A6 & A29 & A10 & Hfr1).
    replace (f - INC st =? 0) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH st R1 m1 _ op val (f - INC st) (n - 1) ltac:(lia) ltac:(lia) HK1 HS1 HM1 A1 A28 A7 A25 A6 A29
                (A10 ltac:(lia)) Hop Hval Hd Hl Hi ltac:(lia) Hhd Hnx ltac:(lia))
      as (R2 & m2 & Hms2 & HM2 & HK2 & HS2 & B1 & B28 & B7 & B25 & B6 & B29 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split.
    { rewrite S_It0.fill_more by first [lia | rewrite S_It0.wrap32_small by lia; lia].
      rewrite S_It0.wrap32_small by lia. exact HM2. }
    repeat (split; [eassumption|]).
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End Walk.
End FXG.
