(* inflate_table, the sub-table size: the new current length, the left-count loop over the lengths, and the
   enough check; each case walk of the loop step in its own sentence. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_8.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC13a : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0xa30)); (addr! (AddrAU.f_inflate_table + 0xa94))] [].
Definition itC13b : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0xa30)); (addr! (AddrAU.f_inflate_table + 0xa88))] [].
Definition itC13c : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_inflate_table + 0xa94))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation NXT := (S + 1384 + 4 * nx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.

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
Local Ltac rgm HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm; zrw; mlia.
Local Ltac km_destr HK :=
  destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K27 & K14 & K15 & K13 & K8 & K18 & K26 & K3 & K4).

Local Ltac sh30 :=
  lazymatch goal with
  | |- _ / 2 ^ 30 = 0 => rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; apply Z.div_small; lia
  end.
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

Lemma pow_rng : forall e, 0 <= e <= 14 -> 1 <= 2 ^ e <= 2 ^ 14.
Proof using. intros e He. split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia. Qed.

Lemma ITM_curr_store : forall CB m cnt wk tb nxt bt' x used low curr sym v a bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr sym) ->
  a = s1 + 96 -> bs = Z_to_le_bytes 8 v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) cnt wk tb nxt bt' ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low v sym).
Proof using B.
  intros CB m cnt wk tb nxt bt' x used low curr sym v a bs H Ea Eb.
  exact (ITM_slot_rep B CB m cnt wk tb nxt bt' _ 96 v a bs H Ea Eb eq_refl eq_refl ltac:(lia) ltac:(lia)).
Qed.

Local Ltac ns0_run dirs dv root len fil nx' m regs R HR Hfr Hms :=
  symexF s6a_segs itC13a 40%nat dirs NoReads
    [(14, EVar 32%nat); (5, EVar 33%nat); (6, EVar 34%nat); (15, EVar 35%nat); (17, EVar 36%nat); (1, EVar 37%nat);
     (9, EVar 38%nat)]
    [(32%nat, 16); (33%nat, 16); (34%nat, 16); (35%nat, 16); (36%nat, 2^16); (37%nat, 2^63); (38%nat, 2^63)] NoRegions
    [root; dv; len; mx; fil; S + 1384 + 4 * nx'; s1] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x9e4)) : word) m s6a_rom) R HR Hfr Hms.

Local Ltac rgs HR q len :=
  let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm;
  rewrite ?szwrap32_small by lia; rewrite ?(Z.mod_small (len - root)) by lia; rewrite ?zaluw_sll_small by lia;
  first [reflexivity | f_equal; lia | mlia].

Lemma blk_NS0 : forall regs m cnt wk tb nxt x used low curr sym drop len fil nx',
  KM regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw drop -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw fil ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384 + 4 * nx') ->
  IM65 m cnt wk tb nxt bt ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr sym) ->
  (drop = 0 \/ drop = root) -> 1 <= root -> root < len <= 15 -> 1 <= mx <= 15 ->
  0 <= fil < 2 ^ 16 -> 0 <= nx' < 1444 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x9e4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if len <? mx then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa30)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa94)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' cnt wk tb nxt bt ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low (len - root) sym)
   /\ KM R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384 + 4 * (nx' + fil))
   /\ (len < mx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ (len - root)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mx - root) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 16; 17; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  intros regs m cnt wk tb nxt x used low curr sym drop len fil nx' HK H5 H6 H17 H1 HM Hd Hr Hl Hmx Hfil Hnx.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof (pow_rng (len - root) ltac:(lia)) as P.
  pose proof HK as HK'. km_destr HK.
  destruct (Z.ltb_spec len mx) as [Elm|Elm]; destruct Hd as [->| ->].
  - ns0_run [true; false; false; false; false; false] 0 root len fil nx' m regs R HR Hfr Hms.
    all: try side. all: try sh_sep. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply ITM_curr_store; [exact HM | lia | apply bytes8_eq; rewrite ?szwrap32_small by lia; reflexivity]|].
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (16%bv : reg)|]. split; [rg HR (12%bv : reg)|].
    split; [intros _; split; [rgs HR (17%bv : reg) len|]; split; [rgm HR (31%bv : reg) | rg HR (11%bv : reg)] | fr_weak Hfr].
  - ns0_run [false; false; false; false; false; false] root root len fil nx' m regs R HR Hfr Hms.
    all: try side. all: try sh_sep. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply ITM_curr_store; [exact HM | lia | apply bytes8_eq; rewrite ?szwrap32_small by lia; reflexivity]|].
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (16%bv : reg)|]. split; [rg HR (12%bv : reg)|].
    split; [intros _; split; [rgs HR (17%bv : reg) len|]; split; [rgm HR (31%bv : reg) | rg HR (11%bv : reg)] | fr_weak Hfr].
  - ns0_run [true; false; false; false; false; true] 0 root len fil nx' m regs R HR Hfr Hms.
    all: try side. all: try sh_sep. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply ITM_curr_store; [exact HM | lia | apply bytes8_eq; rewrite ?szwrap32_small by lia; reflexivity]|].
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (16%bv : reg)|]. split; [rg HR (12%bv : reg)|].
    split; [intros; lia | fr_weak Hfr].
  - ns0_run [false; false; false; false; false; true] root root len fil nx' m regs R HR Hfr Hms.
    all: try side. all: try sh_sep. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS0-LEFT" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply ITM_curr_store; [exact HM | lia | apply bytes8_eq; rewrite ?szwrap32_small by lia; reflexivity]|].
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (16%bv : reg)|]. split; [rg HR (12%bv : reg)|].
    split; [intros; lia | fr_weak Hfr].
Qed.

Lemma blk_NSL : forall regs m cnt wk tb nxt SV i lft,
  KM regs -> IM65 m cnt wk tb nxt bt SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 112) 8 (2 ^ 64 - 1 - (F + 32)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mx - root) ->
  1 <= root -> root < i < mx -> mx <= 15 -> 1 <= lft <= 2 ^ 15 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa30)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if lft - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt i <=? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa88)) : word)
              else if i + 1 <? mx then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa30)) : word)
              else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa88)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KM R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root
   /\ (lft - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt i <= 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i - root))
   /\ (0 < lft - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mx - root) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 1)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((lft - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt i) * 2))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 10; 11; 17; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  intros regs m cnt wk tb nxt SV i lft HK HM C112 H5 H11 H29 H6 Hr Hi Hmx Hlft.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (_ & ShC & _).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  set (c := arr_get cnt i) in *.
  assert (Hc : 0 <= c < 65536) by (apply Bc; lia).
  pose proof HK as HK'. km_destr HK.
  destruct (Z.leb_spec (lft - c) 0) as [E0|E0].
  2: destruct (Z.ltb_spec (i + 1) mx) as [E1|E1].
  3: symexF s6a_segs itC13b 30%nat [false; false; false; false; false] [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (24, EVar 34%nat); (20, ELit 2147450880); (16, EVar 35%nat); (15, EVar 36%nat);
       (9, EVar 38%nat)]
      [(32%nat, 16); (33%nat, 2^16); (34%nat, 2^63); (35%nat, 16); (36%nat, 16); (37%nat, 2^16); (38%nat, 2^63);
       (39%nat, 2^64)] NoRegions
      [i; lft; F + 32; root; mx; c; s1; 2 ^ 64 - 1 - (F + 32)] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xa30)) : word) m s6a_rom) R HR Hfr Hms.
  2: symexF s6a_segs itC13b 30%nat [false; false; false; false; true] [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (24, EVar 34%nat); (20, ELit 2147450880); (16, EVar 35%nat); (15, EVar 36%nat);
       (9, EVar 38%nat)]
      [(32%nat, 16); (33%nat, 2^16); (34%nat, 2^63); (35%nat, 16); (36%nat, 16); (37%nat, 2^16); (38%nat, 2^63);
       (39%nat, 2^64)] NoRegions
      [i; lft; F + 32; root; mx; c; s1; 2 ^ 64 - 1 - (F + 32)] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xa30)) : word) m s6a_rom) R HR Hfr Hms.
  1: symexF s6a_segs itC13b 30%nat [false; false; true] [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (24, EVar 34%nat); (20, ELit 2147450880); (16, EVar 35%nat); (15, EVar 36%nat);
       (9, EVar 38%nat)]
      [(32%nat, 16); (33%nat, 2^16); (34%nat, 2^63); (35%nat, 16); (36%nat, 16); (37%nat, 2^16); (38%nat, 2^63);
       (39%nat, 2^64)] NoRegions
      [i; lft; F + 32; root; mx; c; s1; 2 ^ 64 - 1 - (F + 32)] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xa30)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: try sh_rd. all: try symex_read_auto. all: try cell_rd. all: try sh30. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NSL-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
  all: split; [keep Hfr H29|].
  - split; [intros _; rgm HR (31%bv : reg)|]. split; [intros; lia | fr_weak Hfr].
  - split; [intros; lia|]. split; [intros _; split; [keep Hfr H6|]; split; [rg HR (11%bv : reg) | rgm HR (17%bv : reg)]|].
    fr_weak Hfr.
  - split; [intros; lia|]. split; [intros _; split; [keep Hfr H6|]; split; [rg HR (11%bv : reg) | rgm HR (17%bv : reg)]|].
    fr_weak Hfr.
Qed.

Lemma nsl_loop : forall k regs m cnt wk tb nxt SV i lft n,
  i + Z.of_nat k + 1 = mx -> Z.of_nat k + 1 <= n ->
  KM regs -> IM65 m cnt wk tb nxt bt SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 112) 8 (2 ^ 64 - 1 - (F + 32)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mx - root) ->
  1 <= root -> root < i -> mx <= 15 -> 1 <= lft <= 2 ^ (i - root) ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa30)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa88)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KM R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.loopZ n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_body cnt root mx) (i - root, lft)))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 10; 11; 17; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hs1.
  fpi_facts FPI.
  induction k as [|k IH]; intros regs m cnt wk tb nxt SV i lft n Ek Hn HK HM C112 H5 H11 H29 H6 Hr Hi Hmx Hlft.
  all: pose proof (pow_rng (i - root) ltac:(lia)) as P.
  all: pose proof HM as HM0; destruct HM0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bc & _).
  all: assert (Hc : 0 <= arr_get cnt i < 65536) by (apply Bc; lia).
  all: destruct (blk_NSL regs m cnt wk tb nxt SV i lft HK HM C112 H5 H11 H29 H6 Hr ltac:(lia) Hmx ltac:(lia))
         as (R1 & Hms1 & HK1 & A29 & Astop & Amore & Hfr1).
  - destruct (Z.leb_spec (lft - arr_get cnt i) 0) as [E0|E0].
    + exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A29|].
      split; [|exact Hfr1]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_stop_le by first [lia | rewrite Z.sub_add; lia]. cbn [fst]. apply Astop. lia.
    + replace (i + 1 <? mx) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
      destruct (Amore E0) as (B6 & _ & _).
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A29|].
      split; [|exact Hfr1]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_more by first [lia | rewrite Z.sub_add; lia]. rewrite ?Z.sub_add.
      destruct (Z_lt_le_dec 0 (n - 1)) as [Hn1|Hn1].
      * rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_stop_ge by lia. cbn [fst]. rewrite B6. f_equal. lia.
      * rewrite loopZ_le0 by lia. cbn [fst]. rewrite B6. f_equal. lia.
  - destruct (Z.leb_spec (lft - arr_get cnt i) 0) as [E0|E0].
    + exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact A29|].
      split; [|exact Hfr1]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_stop_le by first [lia | rewrite Z.sub_add; lia]. cbn [fst]. apply Astop. lia.
    + replace (i + 1 <? mx) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
      destruct (Amore E0) as (B6 & B5 & B11).
      assert (Hl2 : 1 <= (lft - arr_get cnt i) * 2 <= 2 ^ (i + 1 - root)).
      { replace (i + 1 - root) with (Z.succ (i - root)) by lia. rewrite Z.pow_succ_r by lia. lia. }
      destruct (IH R1 m cnt wk tb nxt SV (i + 1) ((lft - arr_get cnt i) * 2) (n - 1) ltac:(lia) ltac:(lia) HK1 HM C112
                  B5 B11 A29 B6 Hr ltac:(lia) Hmx Hl2)
        as (R2 & Hms2 & HK2 & C29 & C6 & Hfr2).
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact C29|].
      split; [|intros r Hr'; rewrite (Hfr2 r Hr'); exact (Hfr1 r Hr')].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_more by first [lia | rewrite Z.sub_add; lia]. rewrite ?Z.sub_add. replace (i + 1 - root) with (i - root + 1) in C6 by lia.
      rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. exact C6.
Qed.

Lemma blk_NS1 : forall regs m cnt wk tb nxt x used low curr sym cu,
  KM regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cu -> 0 <= cu <= 14 ->
  IM65 m cnt wk tb nxt bt ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr sym) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa88)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa94)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' cnt wk tb nxt bt ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low cu sym)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI Hs1.
  fpi_facts FPI.
  intros regs m cnt wk tb nxt x used low curr sym cu HK H31 Hc HM.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof HK as HK'. km_destr HK.
  symexF s6a_segs itC13c 10%nat [false] NoReads [(31, EVar 32%nat); (9, EVar 33%nat)] [(32%nat, 16); (33%nat, 2^63)]
    NoRegions [cu; s1] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xa88)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: try sh_sep. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS1-LEFT" G end.
  exists R; eexists; split; [exact Hms|].
  split; [eapply ITM_curr_store; [exact HM | lia | reflexivity] | fr_weak Hfr].
Qed.
End Walk.
End FXG.
