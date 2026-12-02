(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's root and min (            +0x2d0 .. +0x314): root0 =
   the smaller of *bits and max, the min search over count[1 ..] (unchecked frame reads), root = max(root0, min). At +0x314:
   a3 = itm_root bits max min, a4 = max, a5 = min, a1 = 0 (ItableModel.find_min_rec). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC3 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x2e4)); (addr! (AddrA.f_inflate_table + 0x314))] [].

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
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; first [lia | brc | mlia].

(** RT0: +0x2d0 -> +0x2e4: root0 = min(bits, max); a0 = &count[1], a1 = max - 1, a5 = 1 *)
Lemma blk_RT0 : forall m bt M regs,
  KC regs -> 1 <= bt <= 15 -> 2 <= M <= 15 -> getr regs 13 = zw bt -> getr regs 14 = zw M ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word) m s6a_rom)
   /\ KC R /\ getr R 13 = zw (if M <? bt then M else bt) /\ getr R 14 = zw M
   /\ getr R 15 = zw 1 /\ getr R 10 = zw (F + 32 + 2 * 1) /\ getr R 11 = zw (M - 1)
   /\ (forall r, reg_in r [10; 11; 13; 15]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m bt M regs HK Hbt HM H13 H14. pose proof HK as HK'. kcb_destr HK.
  destruct (Z.ltb_spec bt M) as [Hl|Hg];
    [ symexF s6a_segs itC3 10%nat [true] NoReads [(13, EVar 32%nat); (14, EVar 33%nat); (23, EVar 34%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^63)] NoRegions [bt; M; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC3 10%nat [false] NoReads [(13, EVar 32%nat); (14, EVar 33%nat); (23, EVar 34%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^63)] NoRegions [bt; M; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "RT0-LEFT" G end.
  all: exists R; split; [exact Hms|]. all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [destruct (Z.ltb_spec M bt); cbn [andb]; rg HR (13%bv : reg)|]. all: split; [rg HR (14%bv : reg)|]. all: split; [rg HR (15%bv : reg)|].
  all: split; [rg HR (10%bv : reg)|]. all: split; [rg HR (11%bv : reg)|]. all: fr_weak Hfr.
Qed.

(** MNT: one trip of the min search at +0x2e4 (a5 = j, a0 = &count[j], a1 = max - j, a3 = root0, a4 = max); its
    exit computes root = max(root0, min) *)
Lemma blk_MNT : forall j m cnt wk tb nxt bt SV regs r0 M,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= j < M -> M <= 15 -> 1 <= r0 <= M ->
  getr regs 15 = zw j -> getr regs 10 = zw (F + 32 + 2 * j) -> getr regs 11 = zw (M - j) -> getr regs 13 = zw r0 ->
  getr regs 14 = zw M ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word) m s6a_rom)
              (mkst R (if (arr_get cnt j =? 0) && negb (j + 1 =? M) then ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x314)) : word)) m s6a_rom)
   /\ KC R /\ getr R 14 = zw M
   /\ (arr_get cnt j = 0 -> j + 1 < M ->
        getr R 15 = zw (j + 1) /\ getr R 10 = zw (F + 32 + 2 * (j + 1)) /\ getr R 11 = zw (M - (j + 1)) /\ getr R 13 = zw r0)
   /\ (arr_get cnt j <> 0 \/ j + 1 = M ->
        let mn := if arr_get cnt j =? 0 then M else j in
        getr R 13 = zw (if r0 <? mn then mn else r0) /\ getr R 15 = zw mn /\ getr R 11 = zw 0)
   /\ (forall r, reg_in r [10; 11; 13; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros j m cnt wk tb nxt bt SV regs r0 M HK HM Hj HM15 Hr0 H15 H10 H11 H13 H14.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof (Bc j ltac:(lia)) as Hcj.
  pose proof HK as HK'. kcb_destr HK.
  destruct (Z.eqb_spec (arr_get cnt j) 0) as [Ez|Enz]; cbn [andb negb];
    [ destruct (Z.eqb_spec (j + 1) M) as [Ee|Ene]; cbn [negb] | destruct (Z.ltb_spec j r0) as [Hjr|Hjr] ].
  - (* count[j] = 0, last: min = max *)
    symexF s6a_segs itC3 20%nat [false; false; true] [RVal (EVar 36%nat)]
      [(15, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (13, EVar 35%nat); (14, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-A" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (14%bv : reg)|]. split; [intros _ Hc; lia|].
    split; [intros _; cbn [andb]; split; [destruct (Z.ltb_spec r0 M); cbn [andb]; rg HR (13%bv : reg)|];
            split; [rg HR (15%bv : reg) | rg HR (11%bv : reg)]|].
    fr_weak Hfr.
  - (* count[j] = 0, go on *)
    symexF s6a_segs itC3 20%nat [false; true] [RVal (EVar 36%nat)]
      [(15, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (13, EVar 35%nat); (14, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-B" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (14%bv : reg)|].
    split; [intros _ _; split; [rg HR (15%bv : reg)|]; split; [rg HR (10%bv : reg)|]; split; [rg HR (11%bv : reg) | rg HR (13%bv : reg)]|].
    split; [intros [Hc|Hc]; lia|].
    fr_weak Hfr.
  - (* count[j] <> 0, j < root0: root stays root0 *)
    symexF s6a_segs itC3 20%nat [true; true] [RVal (EVar 36%nat)]
      [(15, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (13, EVar 35%nat); (14, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-C" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (14%bv : reg)|]. split; [intros Hc; lia|].
    split; [intros _;
            cbn [andb]; split; [destruct (Z.ltb_spec r0 j); cbn [andb]; rg HR (13%bv : reg)|]; split; [rg HR (15%bv : reg) | rg HR (11%bv : reg)]|].
    fr_weak Hfr.
  - (* count[j] <> 0, j >= root0: root = j *)
    symexF s6a_segs itC3 20%nat [true; false] [RVal (EVar 36%nat)]
      [(15, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (13, EVar 35%nat); (14, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-D" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (14%bv : reg)|]. split; [intros Hc; lia|].
    split; [intros _;
            cbn [andb]; split; [destruct (Z.ltb_spec r0 j); cbn [andb]; rg HR (13%bv : reg)|]; split; [rg HR (15%bv : reg) | rg HR (11%bv : reg)]|].
    fr_weak Hfr.
Qed.

(** the min loop: from j (j <= the model's min) to +0x314 *)
Lemma mn_loop : forall n j m cnt wk tb nxt bt SV regs r0 M,
  n = Z.to_nat (M - j) ->
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= j < M -> M <= 15 -> 1 <= r0 <= M ->
  j <= find_min_rec cnt M 16 1 ->
  getr regs 15 = zw j -> getr regs 10 = zw (F + 32 + 2 * j) -> getr regs 11 = zw (M - j) -> getr regs 13 = zw r0 ->
  getr regs 14 = zw M ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2e4)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom)
   /\ KC R /\ getr R 14 = zw M
   /\ getr R 13 = zw (if r0 <? find_min_rec cnt M 16 1 then find_min_rec cnt M 16 1 else r0)
   /\ getr R 15 = zw (find_min_rec cnt M 16 1) /\ getr R 11 = zw 0
   /\ (forall r, reg_in r [10; 11; 13; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction n as [|n IH]; intros j m cnt wk tb nxt bt SV regs r0 M En HK HM Hj HM15 Hr0 Hjm H15 H10 H11 H13 H14; [lia|].
  destruct (find_min_rec_spec cnt M 16 1 ltac:(lia) ltac:(lia)) as (Hmn0 & Hmn1 & Hmn2). cbv zeta in Hmn0, Hmn1, Hmn2.
  destruct (blk_MNT j m cnt wk tb nxt bt SV regs r0 M HK HM Hj HM15 Hr0 H15 H10 H11 H13 H14)
    as (R1 & Hms1 & HK1 & A14 & Acont & Aexit & Hfr1).
  destruct (Z.eqb_spec (arr_get cnt j) 0) as [Ez|Enz]; cbn [andb] in Hms1, Aexit.
  - destruct (Z.eqb_spec (j + 1) M) as [Ee|Ene]; cbn [negb] in Hms1.
    + assert (Emn : find_min_rec cnt M 16 1 = M).
      { destruct (Z.eq_dec (find_min_rec cnt M 16 1) j) as [Ej|Ej]; [|lia].
        destruct Hmn1 as [Hc|Hc]; [lia | rewrite Ej in Hc; contradiction]. }
      destruct (Aexit (or_intror Ee)) as (B13 & B15 & B11).
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A14|].
      rewrite Emn. split; [exact B13|]. split; [exact B15|]. split; [exact B11|]. exact Hfr1.
    + destruct (Acont Ez ltac:(lia)) as (B15 & B10 & B11 & B13).
      assert (Hj1 : j + 1 <= find_min_rec cnt M 16 1).
      { destruct (Z.eq_dec (find_min_rec cnt M 16 1) j) as [Ej|Ej]; [|lia].
        destruct Hmn1 as [Hc|Hc]; [lia | rewrite Ej in Hc; contradiction]. }
      destruct (IH (j + 1) m cnt wk tb nxt bt SV R1 r0 M ltac:(lia) HK1 HM ltac:(lia) HM15 Hr0 Hj1 B15 B10 B11 B13 A14)
        as (R2 & Hms2 & HK2 & C14 & C13 & C15 & C11 & Hfr2).
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact C14|].
      split; [exact C13|]. split; [exact C15|]. split; [exact C11|].
      intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - assert (Emn : find_min_rec cnt M 16 1 = j).
    { destruct (Z.eq_dec (find_min_rec cnt M 16 1) j) as [Ej|Ej]; [exact Ej|].
      exfalso. apply Enz. apply Hmn2. lia. }
    destruct (Aexit (or_introl Enz)) as (B13 & B15 & B11).
    exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A14|].
    rewrite Emn. split; [exact B13|]. split; [exact B15|]. split; [exact B11|]. exact Hfr1.
Qed.

(** the root / min phase: +0x2d0 -> +0x314, a3 = itm_root bits max min, a5 = min *)
Lemma rootmin_phase : forall m cnt wk tb nxt bt SV regs M,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 2 <= M <= 15 ->
  getr regs 13 = zw bt -> getr regs 14 = zw M ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom)
   /\ KC R /\ getr R 14 = zw M /\ getr R 13 = zw (itm_root bt M (find_min_rec cnt M 16 1))
   /\ getr R 15 = zw (find_min_rec cnt M 16 1) /\ getr R 11 = zw 0
   /\ (forall r, reg_in r [10; 11; 13; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs M HK HM Hbt HM2 H13 H14.
  destruct (blk_RT0 m bt M regs HK Hbt HM2 H13 H14) as (R1 & Hms1 & HK1 & A13 & A14 & A15 & A10 & A11 & Hfr1).
  destruct (find_min_rec_spec cnt M 16 1 ltac:(lia) ltac:(lia)) as (Hmn0 & _ & _). cbv zeta in Hmn0.
  destruct (mn_loop (Z.to_nat (M - 1)) 1 m cnt wk tb nxt bt SV R1 (if M <? bt then M else bt) M eq_refl HK1 HM
              ltac:(lia) ltac:(lia) ltac:(destruct (Z.ltb_spec M bt); lia) ltac:(lia) A15 A10 A11 A13 A14)
    as (R2 & Hms2 & HK2 & B14 & B13 & B15 & B11 & Hfr2).
  exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact B14|].
  split; [unfold itm_root; exact B13|]. split; [exact B15|]. split; [exact B11|].
  intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
