(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             It6a_3 re-walked onto the both image (ASan + UBSan).
   The both code + 0x304 .. + 0x348 has the ASan instructions of + 0x2d0 .. + 0x314 in other registers and no check
   of its own: root in a4 (ASan a3), max in a5 (ASan a4), the min counter in a2 (ASan a5), count in s8 (ASan s7).
   Stops: + 0x304 (root0), + 0x318 (the min loop's head), + 0x348 (after it). *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's root and min (            +0x2d0 .. +0x314): root0 =
   the smaller of *bits and max, the min search over count[1 ..] (unchecked frame reads), root = max(root0, min). At +0x314:
   a3 = itm_root bits max min, a4 = max, a5 = min, a1 = 0 (ItableModel.find_min_rec). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC3 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0x318)); (addr! (AddrAU.f_inflate_table + 0x348))] [].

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

(** RT0: +0x304 -> +0x318: root0 = min(bits, max); a0 = &count[1], a1 = max - 1, a2 = 1 *)
Lemma blk_RT0 : forall m bt M regs,
  KC regs -> 1 <= bt <= 15 -> 2 <= M <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x318)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if M <? bt then M else bt) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32 + 2 * 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (M - 1)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  fpi_facts FPI.
  intros m bt M regs HK Hbt HM H13 H14. pose proof HK as HK'. kcb_destr HK.
  destruct (Z.ltb_spec bt M) as [Hl|Hg];
    [ symexF s6a_segs itC3 10%nat [true] NoReads [(14, EVar 32%nat); (15, EVar 33%nat); (24, EVar 34%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^63)] NoRegions [bt; M; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x304)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC3 10%nat [false] NoReads [(14, EVar 32%nat); (15, EVar 33%nat); (24, EVar 34%nat)]
        [(32%nat, 16); (33%nat, 16); (34%nat, 2^63)] NoRegions [bt; M; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x304)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "RT0-LEFT" G end.
  all: exists R; split; [exact Hms|]. all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [destruct (Z.ltb_spec M bt); cbn [andb]; rg HR (14%bv : reg)|]. all: split; [rg HR (15%bv : reg)|]. all: split; [rg HR (12%bv : reg)|].
  all: split; [rg HR (10%bv : reg)|]. all: split; [rg HR (11%bv : reg)|]. all: fr_weak Hfr.
Qed.

(** MNT: one trip of the min search at +0x318 (a2 = j, a0 = &count[j], a1 = max - j, a4 = root0, a5 = max); its
    exit computes root = max(root0, min) *)
Lemma blk_MNT : forall j m cnt wk tb nxt bt SV regs r0 M,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= j < M -> M <= 15 -> 1 <= r0 <= M ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw j -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32 + 2 * j) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (M - j) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x318)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt j =? 0) && negb (j + 1 =? M) then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x318)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x348)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M
   /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt j = 0 -> j + 1 < M ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (j + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32 + 2 * (j + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (M - (j + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r0)
   /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt j <> 0 \/ j + 1 = M ->
        let mn := if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt j =? 0 then M else j in
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if r0 <? mn then mn else r0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mn /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 14; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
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
      [(12, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (14, EVar 35%nat); (15, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x318)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-A" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (15%bv : reg)|]. split; [intros _ Hc; lia|].
    split; [intros _; cbn [andb]; split; [destruct (Z.ltb_spec r0 M); cbn [andb]; rg HR (14%bv : reg)|];
            split; [rg HR (12%bv : reg) | rg HR (11%bv : reg)]|].
    fr_weak Hfr.
  - (* count[j] = 0, go on *)
    symexF s6a_segs itC3 20%nat [false; true] [RVal (EVar 36%nat)]
      [(12, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (14, EVar 35%nat); (15, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x318)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-B" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (15%bv : reg)|].
    split; [intros _ _; split; [rg HR (12%bv : reg)|]; split; [rg HR (10%bv : reg)|]; split; [rg HR (11%bv : reg) | rg HR (14%bv : reg)]|].
    split; [intros [Hc|Hc]; lia|].
    fr_weak Hfr.
  - (* count[j] <> 0, j < root0: root stays root0 *)
    symexF s6a_segs itC3 20%nat [true; true] [RVal (EVar 36%nat)]
      [(12, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (14, EVar 35%nat); (15, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x318)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-C" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (15%bv : reg)|]. split; [intros Hc; lia|].
    split; [intros _;
            cbn [andb]; split; [destruct (Z.ltb_spec r0 j); cbn [andb]; rg HR (14%bv : reg)|]; split; [rg HR (12%bv : reg) | rg HR (11%bv : reg)]|].
    fr_weak Hfr.
  - (* count[j] <> 0, j >= root0: root = j *)
    symexF s6a_segs itC3 20%nat [true; false] [RVal (EVar 36%nat)]
      [(12, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (14, EVar 35%nat); (15, EVar 37%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 16); (35%nat, 16); (36%nat, 2^15); (37%nat, 16)] NoRegions
      [j; F + 32 + 2 * j; M - j; r0; arr_get cnt j; M] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x318)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try arr_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "MNT-LEFT-D" G end.
    exists R. split; [exact Hms|]. split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (15%bv : reg)|]. split; [intros Hc; lia|].
    split; [intros _;
            cbn [andb]; split; [destruct (Z.ltb_spec r0 j); cbn [andb]; rg HR (14%bv : reg)|]; split; [rg HR (12%bv : reg) | rg HR (11%bv : reg)]|].
    fr_weak Hfr.
Qed.

(** the min loop: from j (j <= the model's min) to +0x348 *)
Lemma mn_loop : forall n j m cnt wk tb nxt bt SV regs r0 M,
  n = Z.to_nat (M - j) ->
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= j < M -> M <= 15 -> 1 <= r0 <= M ->
  j <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_min_rec cnt M 16 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw j -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32 + 2 * j) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (M - j) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x318)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x348)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if r0 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_min_rec cnt M 16 1 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_min_rec cnt M 16 1 else r0)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_min_rec cnt M 16 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 14; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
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

(** the root / min phase: +0x304 -> +0x348, a4 = itm_root bits max min, a2 = min *)
Lemma rootmin_phase : forall m cnt wk tb nxt bt SV regs M,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 2 <= M <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x304)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x348)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_root bt M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_min_rec cnt M 16 1))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.find_min_rec cnt M 16 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 14; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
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
