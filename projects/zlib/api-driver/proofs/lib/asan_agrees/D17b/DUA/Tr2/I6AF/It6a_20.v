(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table without a length >= 2 (            +0xc14 .. +0xd18): count[1] <> 0
   is max = 1 (root = max = min = 1, a1 = 1, joining +0x310 -> +0x314); count[1] = 0 is max = 0: two entries op 64,
   bits 1, val 0 at *table and *table + 1 (the table pointer advanced by 4 bytes before each; shadow_of (&table) and each store
   checked), *bits = 1 (its shadow through a2), return 0 (+0xa6c -> +0xab8). The model: inflate_table at max = 0. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_7 It6a_8 It6a_15 It6a_18.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed.
   (         , helper under               this block word for word from            's            ) *)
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
   (           this block word for word from            's              ; used in guards) *)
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

Definition itC20a : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0xc4c)); (addr! (AddrA.f_inflate_table + 0x314))] [].
Definition itC20b : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0xac4))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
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
(*     (         ): guards tries keep_arith first (lia / mlia over the Z-arithmetic facts only); the original
   whole-context tactics follow as before, so a goal either closes as before or is left as before *)
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ =>
  first [solve [keep_arith; brc] | solve [keep_arith; mlia] | brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.
Local Ltac arr_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get ?A ?j =>
      match goal with
      | H : cells sg m ?P 2 2%nat ?n (arr_get A) |- _ =>
          eapply (u16_read_at sg m P n (arr_get A) j a (arr_get A j) H); [lia | | lia | reflexivity];
          match goal with Hb : forall i, 0 <= i < _ -> 0 <= arr_get A i < _ |- _ => pose proof (Hb j ltac:(lia)); lia end
      end
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

(** ITM_tb_store3 with each store's address and bytes up to equality (symex folds a + 4 + 1 into a + 5) *)
Lemma ITM_tb_store3a : forall CB m cnt wk tb nxt bt' SV j op bits val a a1 a2 bs1 bs2 bs3,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> SVin SV -> 0 <= j < 1444 -> a = S + 1384 + 4 * j ->
  a1 = a + 1 -> a2 = a + 2 ->
  bs1 = Z_to_le_bytes 1 op -> bs2 = Z_to_le_bytes 1 bits -> bs3 = Z_to_le_bytes 2 val ->
  ITMEM M0 S pb F s1 CB (wbytes (wbytes (wbytes m (zw a) bs1) (zw a1) bs2) (zw a2) bs3)
    cnt wk (arr_set tb j (code_pack op bits val)) nxt bt' SV.
Proof. intros. subst a1 a2 bs1 bs2 bs3. apply (ITM_tb_store3 B); assumption. Qed.

(** C14, +0xc14: count[1] = 0 is max = 0 (+0xc48); else root = max = min = 1, a1 = 1 at +0x314 *)
Lemma blk_C14 : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> getr regs 13 = zw bt -> 1 <= bt <= 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xc18)) : word) m s6a_rom)
              (mkst R (if arr_get cnt 1 =? 0 then ((waddr! (AddrA.f_inflate_table + 0xc4c)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x314)) : word)) m s6a_rom)
   /\ KC R
   /\ (arr_get cnt 1 <> 0 -> getr R 13 = zw 1 /\ getr R 14 = zw 1 /\ getr R 15 = zw 1 /\ getr R 11 = zw 1)
   /\ (forall r, reg_in r [10; 11; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM H13 Hbt.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof (Bc 1 ltac:(lia)) as B1.
  pose proof HK as HK'. kcb_destr HK.
  destruct (Z.eqb_spec (arr_get cnt 1) 0) as [E0|E0].
  1: symF_open s6a_segs itC20a 10%nat [true] [RVal (EVar 34%nat)] [(23, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^15)] NoRegions [F + 32; bt; arr_get cnt 1] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0xc18)) : word) m s6a_rom) R HR Hfr Hms.
  8: symF_open s6a_segs itC20a 10%nat [false; true] [RVal (EVar 34%nat)] [(23, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^15)] NoRegions [F + 32; bt; arr_get cnt 1] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0xc18)) : word) m s6a_rom) R HR Hfr Hms.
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
  all: try side. all: try arr_rd. all: try symex_read_auto.
  all: try (match goal with |- context [0 <? ?b] => destruct (Z.ltb_spec 0 b); lia end). all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C14-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  - split; [intros; lia | fr_weak Hfr].
  - split; [intros _; split; [rg HR (13%bv : reg)|]; split; [rg HR (14%bv : reg)|]; split; [rg HR (15%bv : reg) | rg HR (11%bv : reg)]|].
    fr_weak Hfr.
Qed.

(** M0, +0xc48 -> +0xab8: max = 0 *)
Lemma blk_M0 : forall m cnt wk tb bt nx regs,
  KC regs -> getr regs 12 = zw (pb / 2 ^ 3 + 2147450880) ->
  IM m cnt wk tb (S + 1384 + 4 * nx) bt (SV0 S F) -> 0 <= nx -> nx + 2 <= 1444 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xc4c)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m' s6a_rom)
   /\ IM m' cnt wk (arr_set (arr_set tb nx (code_pack 64 1 0)) (nx + 1) (code_pack 64 1 0)) (S + 1384 + 4 * (nx + 2)) 1
         (SV0 S F)
   /\ KC R /\ getr R 10 = zw 0
   /\ (forall r, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb bt nx regs HK H12 HM Hn0 Hn2.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'. pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  assert (HSVin : SVin (SV0 S F)) by (apply SVin_b; reflexivity).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & _ & Fs).
  assert (C88 : cell s6a_segs m (s1 + 88) 8 (S + 160)).
  { apply (fcells_get s6a_segs s1 m _ 88 8 (S + 160) Fs). cbn [SV0 In]. left. reflexivity. }
  assert (Hpbs : 0 <= pb / 2 ^ 3 + 2147450880 < 2 ^ 63) by mlia.
  pose proof HK as HK'. kcb_destr HK.
  symF_open s6a_segs itC20b 60%nat [false; false; false; false; false; false; false; true]
    [RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
    [(9, EVar 32%nat); (20, ELit 2147450880); (12, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63)] NoRegions
    [s1; pb / 2 ^ 3 + 2147450880; pb; S + 160; S + 1384 + 4 * nx] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0xc4c)) : word) m s6a_rom) R HR Hfr Hms.
  (* acc: 22 conjuncts,       sum 4.41 s, max 1.12 s; ranges from the last *)
  6: symF_cut_acc.
  27: symF_go.
  25-26: symF_go.
  21-24: symF_go.
  14-20: symF_go.
  9-13: symF_go.
  6-8: symF_go.
  5: symF_ob_sok.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: try side. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try cell_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "M0-LEFT" G end.
  exists R; eexists; split; [exact Hms|].
  split.
  { eapply (ITM_bt_store B); [ | exact HSVin | lia | first [reflexivity | apply bytes4_eq; mlia]].
    eapply ITM_tb_store3a; [ | exact HSVin | | | | | first [reflexivity | apply bytes1_eq; mlia]
                           | first [reflexivity | apply bytes1_eq; mlia] | first [reflexivity | apply bytes2_eq; mlia] ];
      [ | lia | lia | lia | lia ].
    eapply (ITM_nxt_store B); [ | exact HSVin | lia | apply bytes8_eq; mlia ].
    eapply ITM_tb_store3a; [ | exact HSVin | | | | | first [reflexivity | apply bytes1_eq; mlia]
                           | first [reflexivity | apply bytes1_eq; mlia] | first [reflexivity | apply bytes2_eq; mlia] ];
      [ | lia | lia | lia | lia ].
    eapply (ITM_nxt_store B); [ exact HM | exact HSVin | lia | first [reflexivity | apply bytes8_eq; mlia] ]. }
  split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  split; [rg HR (10%bv : reg) | fr_weak Hfr].
Qed.
End Walk.
End FXG.
