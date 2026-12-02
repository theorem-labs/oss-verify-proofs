(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop after the replication (            +0x760 .. +0x82c):
   the backward increment (+0x760, loop +0x76c: incr = 1 << (len - 1), halved while incr & huff), the count / next
   symbol block (+0x780: huff updated, sym + 1, count[len] - 1 stored as a u16 (count's shadow is shz0); a zero count
   with len = max ends the loop (+0x9e4), else len = lens[work[sym]]), and the sub-table test (+0x818: len > root and
   huff & mask <> low goes to +0x890). The model's pieces are I6S/S_It0's tr_incr2 / tr_huff / tr_c / tr_count /
   tr_brk / tr_len / tr_sub. *)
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC11a : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x7bc))] [].
Definition itC11b : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x7bc)); (addr! (AddrA.f_inflate_table + 0x7d0))] [].
Definition itC11c : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x86c)); (addr! (AddrA.f_inflate_table + 0xa34))] [].
Definition itC11d : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x684)); (addr! (AddrA.f_inflate_table + 0x8e4))] [].

(** the low slot's 64-bit value against huff & mask *)
Lemma lowv_cmp : forall a l, 0 <= a < 2 ^ 31 -> (l = 4294967295 \/ 0 <= l < 2 ^ 32) ->
  (a =? lowv l mod 2 ^ 64) = (a =? l).
Proof.
  intros a l Ha Hl. unfold lowv. destruct (Z.eqb_spec l 4294967295) as [->|Hne].
  - change (-1 mod 2 ^ 64) with 18446744073709551615. destruct (Z.eqb_spec a 18446744073709551615); [exfalso; lia|].
    destruct (Z.eqb_spec a 4294967295); [exfalso; lia | reflexivity].
  - rewrite Z.mod_small by lia. reflexivity.
Qed.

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
Local Ltac zrw :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?zaluw_srl_small by lia; rewrite ?zaluw_sll_small by lia.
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
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | unfold szwrap; mlia | idtac] end.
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
Local Ltac ms_destr HS := destruct HS as (S31 & S5 & S24 & S15 & S30).
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

(** IB0, +0x760 -> +0x76c: a0 = 1 << (len - 1) *)
Lemma blk_IB0 : forall regs m len,
  getr regs 15 = zw len -> 1 <= len <= 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7b0)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom)
   /\ getr R 10 = zw (2 ^ (len - 1)) /\ getr R 25 = zw 1
   /\ (forall r, reg_in r [10; 25]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m len H15 Hl.
  assert (P : 1 <= 2 ^ (len - 1) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia). assert (Ep : len + -1 = len - 1) by lia.
  symexF s6a_segs itC11a 10%nat (@nil bool) NoReads [(15, EVar 32%nat)] [(32%nat, 16)] NoRegions [len] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7b0)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "IB0-LEFT" G end.
  exists R. split; [exact Hms|]. split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; apply zw_eqm; rewrite Ep; zrw; mlia|]. split; [rg HR (25%bv : reg) | fr_weak Hfr].
Qed.

(** IBT, +0x76c: a1 = incr; incr & huff <> 0: incr >>= 1, back to +0x76c; else +0x780 *)
Lemma blk_IBT : forall regs m c h,
  getr regs 10 = zw c -> getr regs 24 = zw h -> 0 <= c < 2 ^ 15 -> 0 <= h < 2 ^ 16 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom)
                 (mkst R (if Z.land h c =? 0 then ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word)) m s6a_rom)
   /\ getr R 11 = zw c /\ getr R 10 = zw (c / 2)
   /\ (forall r, reg_in r [10; 11; 16]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m c h H10 H24 Hc Hh.
  assert (L1 : 0 <= Z.land c h <= c) by (split; [apply Z.land_nonneg; left; lia | apply S_It0.land_le_l; lia]).
  assert (Ec : Z.land c h = Z.land h c) by apply Z.land_comm.
  destruct (Z.eqb_spec (Z.land h c) 0) as [E0|E0];
    [ symexF s6a_segs itC11b 10%nat [false] NoReads [(10, EVar 32%nat); (24, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^16)]
        NoRegions [c; h] NoVals F0 F0' RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC11b 10%nat [true] NoReads [(10, EVar 32%nat); (24, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^16)]
        NoRegions [c; h] NoVals F0 F0' RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "IBT-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [rg HR (11%bv : reg)|]; split; [rgm HR (10%bv : reg) | fr_weak Hfr].
Qed.

(** the backward increment: from incr = c, the model's loop *)
Lemma ib_loop : forall k regs m c h n,
  0 <= c < 2 ^ Z.of_nat k -> Z.of_nat k < n -> c < 2 ^ 15 ->
  getr regs 10 = zw c -> getr regs 24 = zw h -> 0 <= h < 2 ^ 16 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word) m s6a_rom)
   /\ getr R 11 = zw (loopZ n (S_It0.incr_body h) c)
   /\ (forall r, reg_in r [10; 11; 16]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction k as [|k IH]; intros regs m c h n Hc Hn Hc15 H10 H24 Hh.
  - change (2 ^ Z.of_nat 0) with 1 in Hc. assert (c = 0) by lia. subst c.
    destruct (blk_IBT regs m 0 h H10 H24 ltac:(lia) Hh) as (R & Hms & A11 & _ & Hfr).
    rewrite Z.land_0_r in Hms. cbn [Z.eqb] in Hms.
    exists R. split; [exact Hms|]. split; [|exact Hfr].
    rewrite S_It0.incr_last by (rewrite ?Z.land_0_r; lia). exact A11.
  - destruct (blk_IBT regs m c h H10 H24 ltac:(lia) Hh) as (R1 & Hms1 & A11 & A10 & Hfr1).
    destruct (Z.eqb_spec (Z.land h c) 0) as [E0|E0].
    + exists R1. split; [exact Hms1|]. split; [|exact Hfr1]. rewrite S_It0.incr_last by lia. exact A11.
    + assert (Hk : 0 <= c / 2 < 2 ^ Z.of_nat k).
      { rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hc by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
      destruct (IH R1 m (c / 2) h (n - 1) Hk ltac:(lia) ltac:(apply Z.div_lt_upper_bound; lia) A10
                  ltac:(rewrite (Hfr1 24%bv) by reflexivity; exact H24) Hh)
        as (R2 & Hms2 & B11 & Hfr2).
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [|intros r Hr; rewrite (Hfr2 r Hr); exact (Hfr1 r Hr)].
      rewrite S_It0.incr_more by lia. rewrite Z.shiftr_div_pow2 by lia. exact B11.
Qed.
End Walk.
End FXG.
