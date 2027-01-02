(*                             speed edition (proof only, statements SAME): a text-local #[local] symexF_acc_hook0 fast path, mlia with empty-context / keep_arith fast paths before its original body, and the three-run destruct sentence one run per sentence (last goal first); no step 3; blk_NS1 with Proof using its old Section variables; the zify flag line #[local] (the     's              ); c19 worst sentence 0.88 s u, was 3.07 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's new sub-table, the size (            +0x890 .. +0x904): drop' =
   drop ? drop : root (drop is 0 or root, so drop' = root); curr = len - root, left = 1 << curr; while curr + root < max:
   left -= count[curr + root] (count's shadow is shz0), stop at left <= 0, else curr++, left <<= 1 (loop +0x8b0); then
   a1 = 1 << curr (+0x950). The model: I6S/S_It0's curr_body loop (it_subtable_curr). *)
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

Definition itC13a : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x904)); (addr! (AddrA.f_inflate_table + 0x954))] [].
Definition itC13b : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x904)); (addr! (AddrA.f_inflate_table + 0x950))] [].
Definition itC13c : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x954))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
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
Local Ltac km_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K27 & K13 & K14 & K12 & K8 & K18 & K26 & K3 & K4).
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

Lemma pow_rng : forall e, 0 <= e <= 14 -> 1 <= 2 ^ e <= 2 ^ 14.
Proof. intros e He. split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia. Qed.

(** NS0, +0x890: t4 = root (drop is 0 or root), left = 1 << (len - root); len < max: the size loop (+0x8b0, t0 = len,
    t1 = max - root), else +0x904 with t1 = len - root *)
Lemma blk_NS0 : forall regs m drop len,
  KM regs -> getr regs 17 = zw drop -> getr regs 15 = zw len -> getr regs 25 = zw 1 ->
  (drop = 0 \/ drop = root) -> 1 <= root -> root < len <= 15 -> 1 <= mx <= 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x8e4)) : word) m s6a_rom)
                 (mkst R (if len <? mx then ((waddr! (AddrA.f_inflate_table + 0x904)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x954)) : word)) m s6a_rom)
   /\ KM R /\ getr R 1 = zw root /\ getr R 11 = zw (2 ^ (len - root))
   /\ getr R 7 = zw (if len <? mx then mx - root else len - root)
   /\ (len < mx -> getr R 17 = zw len)
   /\ (forall r, reg_in r [1; 7; 11; 17]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m drop len HK H5 H15 H28 Hd Hr Hl Hmx.
  pose proof (pow_rng (len - root) ltac:(lia)) as P.
  pose proof HK as HK'. km_destr HK.
  destruct (Z.ltb_spec len mx) as [Elm|Elm]; destruct Hd as [->| ->].
  - symexF s6a_segs itC13a 10%nat [true; false] NoReads
      [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat); (25, ELit 1); (14, EVar 35%nat)]
      [(32%nat, 16); (33%nat, 16); (34%nat, 16); (35%nat, 16)] NoRegions [root; 0; len; mx] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x8e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (1%bv : reg)|]. split; [rgm HR (11%bv : reg)|]. split; [rg HR (7%bv : reg)|].
    split; [intros _; rg HR (17%bv : reg) | fr_weak Hfr].
  - symexF s6a_segs itC13a 10%nat [false; false] NoReads
      [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat); (25, ELit 1); (14, EVar 35%nat)]
      [(32%nat, 16); (33%nat, 16); (34%nat, 16); (35%nat, 16)] NoRegions [root; root; len; mx] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x8e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (1%bv : reg)|]. split; [rgm HR (11%bv : reg)|]. split; [rg HR (7%bv : reg)|].
    split; [intros _; rg HR (17%bv : reg) | fr_weak Hfr].
  - symexF s6a_segs itC13a 10%nat [true; true] NoReads
      [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat); (25, ELit 1); (14, EVar 35%nat)]
      [(32%nat, 16); (33%nat, 16); (34%nat, 16); (35%nat, 16)] NoRegions [root; 0; len; mx] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x8e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (1%bv : reg)|]. split; [rgm HR (11%bv : reg)|]. split; [rg HR (7%bv : reg)|].
    split; [intros; lia | fr_weak Hfr].
  - symexF s6a_segs itC13a 10%nat [false; true] NoReads
      [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat); (25, ELit 1); (14, EVar 35%nat)]
      [(32%nat, 16); (33%nat, 16); (34%nat, 16); (35%nat, 16)] NoRegions [root; root; len; mx] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x8e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (1%bv : reg)|]. split; [rgm HR (11%bv : reg)|]. split; [rg HR (7%bv : reg)|].
    split; [intros; lia | fr_weak Hfr].
Qed.

(** NSL, +0x8b0: left -= count[i]; left <= 0: t1 = i - root, +0x950; else i + 1, left <<= 1, and +0x8b0 while
    i + 1 < max, else +0x950 (t1 = max - root kept) *)
Lemma blk_NSL : forall regs m cnt wk tb nxt SV i lft,
  KM regs -> IM65 m cnt wk tb nxt bt SV ->
  getr regs 17 = zw i -> getr regs 11 = zw lft -> getr regs 1 = zw root -> getr regs 7 = zw (mx - root) ->
  1 <= root -> root < i < mx -> mx <= 15 -> 1 <= lft <= 2 ^ 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x904)) : word) m s6a_rom)
     (mkst R (if lft - arr_get cnt i <=? 0 then ((waddr! (AddrA.f_inflate_table + 0x950)) : word)
              else if i + 1 <? mx then ((waddr! (AddrA.f_inflate_table + 0x904)) : word)
              else ((waddr! (AddrA.f_inflate_table + 0x950)) : word)) m s6a_rom)
   /\ KM R /\ getr R 1 = zw root
   /\ (lft - arr_get cnt i <= 0 -> getr R 7 = zw (i - root))
   /\ (0 < lft - arr_get cnt i -> getr R 7 = zw (mx - root) /\ getr R 17 = zw (i + 1)
         /\ getr R 11 = zw ((lft - arr_get cnt i) * 2))
   /\ (forall r, reg_in r [7; 10; 11; 16; 17; 28]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m cnt wk tb nxt SV i lft HK HM H5 H11 H29 H6 Hr Hi Hmx Hlft.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (_ & ShC & _).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  set (c := arr_get cnt i) in *.
  assert (Hc : 0 <= c < 65536) by (apply Bc; lia).
  pose proof HK as HK'. km_destr HK.
  destruct (Z.leb_spec (lft - c) 0) as [E0|E0]; [| destruct (Z.ltb_spec (i + 1) mx) as [E1|E1]].
  3: symexF s6a_segs itC13b 20%nat [false; false; false] [RVal (ELit 0); RVal (EVar 37%nat)]
        [(17, EVar 32%nat); (11, EVar 33%nat); (23, EVar 34%nat); (20, ELit 2147450880); (1, EVar 35%nat); (14, EVar 36%nat)]
        [(32%nat, 16); (33%nat, 2^16); (34%nat, 2^63); (35%nat, 16); (36%nat, 16); (37%nat, 2^16)] NoRegions
        [i; lft; F + 32; root; mx; c] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x904)) : word) m s6a_rom) R HR Hfr Hms.
  2: symexF s6a_segs itC13b 20%nat [false; false; true] [RVal (ELit 0); RVal (EVar 37%nat)]
        [(17, EVar 32%nat); (11, EVar 33%nat); (23, EVar 34%nat); (20, ELit 2147450880); (1, EVar 35%nat); (14, EVar 36%nat)]
        [(32%nat, 16); (33%nat, 2^16); (34%nat, 2^63); (35%nat, 16); (36%nat, 16); (37%nat, 2^16)] NoRegions
        [i; lft; F + 32; root; mx; c] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x904)) : word) m s6a_rom) R HR Hfr Hms.
  1: symexF s6a_segs itC13b 20%nat [false; true] [RVal (ELit 0); RVal (EVar 37%nat)]
        [(17, EVar 32%nat); (11, EVar 33%nat); (23, EVar 34%nat); (20, ELit 2147450880); (1, EVar 35%nat); (14, EVar 36%nat)]
        [(32%nat, 16); (33%nat, 2^16); (34%nat, 2^63); (35%nat, 16); (36%nat, 16); (37%nat, 2^16)] NoRegions
        [i; lft; F + 32; root; mx; c] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x904)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: try sh_rd. all: try symex_read_auto. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NSL-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  all: split; [keep Hfr H29|].
  - split; [intros _; rg HR (7%bv : reg)|]. split; [intros; lia | fr_weak Hfr].
  - split; [intros; lia|]. split; [intros _; split; [keep Hfr H6|]; split; [rg HR (17%bv : reg) | rgm HR (11%bv : reg)]|].
    fr_weak Hfr.
  - split; [intros; lia|]. split; [intros _; split; [keep Hfr H6|]; split; [rg HR (17%bv : reg) | rgm HR (11%bv : reg)]|].
    fr_weak Hfr.
Qed.

(** the size loop: the model's curr_body loop from (i - root, left) *)
Lemma nsl_loop : forall k regs m cnt wk tb nxt SV i lft n,
  i + Z.of_nat k + 1 = mx -> Z.of_nat k + 1 <= n ->
  KM regs -> IM65 m cnt wk tb nxt bt SV ->
  getr regs 17 = zw i -> getr regs 11 = zw lft -> getr regs 1 = zw root -> getr regs 7 = zw (mx - root) ->
  1 <= root -> root < i -> mx <= 15 -> 1 <= lft <= 2 ^ (i - root) ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x904)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_table + 0x950)) : word) m s6a_rom)
   /\ KM R /\ getr R 1 = zw root
   /\ getr R 7 = zw (fst (loopZ n (S_It0.curr_body cnt root mx) (i - root, lft)))
   /\ (forall r, reg_in r [7; 10; 11; 16; 17; 28]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction k as [|k IH]; intros regs m cnt wk tb nxt SV i lft n Ek Hn HK HM H5 H11 H29 H6 Hr Hi Hmx Hlft.
  all: pose proof (pow_rng (i - root) ltac:(lia)) as P.
  all: pose proof HM as HM0; destruct HM0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bc & _).
  all: assert (Hc : 0 <= arr_get cnt i < 65536) by (apply Bc; lia).
  all: destruct (blk_NSL regs m cnt wk tb nxt SV i lft HK HM H5 H11 H29 H6 Hr ltac:(lia) Hmx ltac:(lia))
         as (R1 & Hms1 & HK1 & A29 & Astop & Amore & Hfr1).
  - destruct (Z.leb_spec (lft - arr_get cnt i) 0) as [E0|E0].
    + exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A29|].
      split; [|exact Hfr1]. rewrite S_It0.curr_stop_le by first [lia | rewrite Z.sub_add; lia]. cbn [fst]. apply Astop. lia.
    + replace (i + 1 <? mx) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
      destruct (Amore E0) as (B6 & _ & _).
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A29|].
      split; [|exact Hfr1]. rewrite S_It0.curr_more by first [lia | rewrite Z.sub_add; lia]. rewrite ?Z.sub_add.
      destruct (Z_lt_le_dec 0 (n - 1)) as [Hn1|Hn1].
      * rewrite S_It0.curr_stop_ge by lia. cbn [fst]. rewrite B6. f_equal. lia.
      * rewrite loopZ_le0 by lia. cbn [fst]. rewrite B6. f_equal. lia.
  - destruct (Z.leb_spec (lft - arr_get cnt i) 0) as [E0|E0].
    + exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A29|].
      split; [|exact Hfr1]. rewrite S_It0.curr_stop_le by first [lia | rewrite Z.sub_add; lia]. cbn [fst]. apply Astop. lia.
    + replace (i + 1 <? mx) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
      destruct (Amore E0) as (B6 & B5 & B11).
      assert (Hl2 : 1 <= (lft - arr_get cnt i) * 2 <= 2 ^ (i + 1 - root)).
      { replace (i + 1 - root) with (Z.succ (i - root)) by lia. rewrite Z.pow_succ_r by lia. lia. }
      destruct (IH R1 m cnt wk tb nxt SV (i + 1) ((lft - arr_get cnt i) * 2) (n - 1) ltac:(lia) ltac:(lia) HK1 HM
                  B5 B11 A29 B6 Hr ltac:(lia) Hmx Hl2)
        as (R2 & Hms2 & HK2 & C29 & C6 & Hfr2).
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact C29|].
      split; [|intros r Hr'; rewrite (Hfr2 r Hr'); exact (Hfr1 r Hr')].
      rewrite S_It0.curr_more by first [lia | rewrite Z.sub_add; lia]. rewrite ?Z.sub_add. replace (i + 1 - root) with (i - root + 1) in C6 by lia.
      rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. exact C6.
Qed.

(** NS1, +0x950 -> +0x904: a1 = 1 << curr, t3 = 1 *)
Lemma blk_NS1 : forall regs m cu,
  getr regs 7 = zw cu -> getr regs 25 = zw 1 -> 0 <= cu <= 14 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x950)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m s6a_rom)
   /\ getr R 11 = zw (2 ^ cu) /\ getr R 25 = zw 1
   /\ (forall r, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using fx B FPI.
  fpi_facts FPI.
  intros regs m cu H6 H25 Hc. pose proof (pow_rng cu Hc) as P.
  symexF s6a_segs itC13c 5%nat (@nil bool) NoReads [(7, EVar 32%nat); (25, ELit 1)] [(32%nat, 16)] NoRegions [cu] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x950)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS1-LEFT" G end.
  exists R. split; [exact Hms|]. split; [rgm HR (11%bv : reg)|]. split; [keep Hfr H25 | fr_weak Hfr].
Qed.
End Walk.
End FXG.
