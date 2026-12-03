(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            2 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             It6a_14 re-walked onto the both image (ASan + UBSan).
   The both code + 0xa94 .. + 0xad4 / + 0xcc0: 1 << curr with curr read from SLOT 96, used from slot 40, used' in
   t0; the two ENOUGH tests are made from the type itself (s7; ASan: the two flag slots): `snez (type - 1) | (used' <
   853)` and `seqz (type - 2) & ((used' < 593) ^ 1)`. The lemma takes the two slot cells (it holds for any slot
   list). The cfg of the next block stops at the PRELUDE's second entry + 0x730 (ASan: the tail + 0x620). *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's new sub-table, the rest (            +0x904 .. +0x9b8, then
   +0x620 .. +0x630): used' = used + (1 << curr); LENS with used' > 852 or DISTS with used' > 592 return 1 (+0xab8, the
   flags in slots 16 / 8); else used' is stored, the root table's entry at *table + 4 low (low = huff & mask; the
   shadow of &table checked again, the entry's three stores checked) holds op = curr, bits = root, val = next' - table
   with next' = next + (1 << curr_old) (slot 80), drop = root, and slots 80 / 64 get 1 << curr and low. *)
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
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC14a : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0xad4)); (addr! (AddrAU.f_inflate_table + 0xcc0))] [].
Definition itC14b : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_inflate_table + 0x730))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).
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
(* the flag tests: used' < 853 / 593 as booleans, and the flags' literals *)
Local Ltac gflag :=
  rewrite ?zaluw_sll_small by lia;
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  first [ lia | vm_compute; congruence | vm_compute; lia ].
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | gflag | idtac] end.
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
Local Ltac km_destr HK :=
  destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K27 & K14 & K15 & K13 & K8 & K18 & K26 & K3 & K4).
(* used' in t0: sllw first, then the sign extension of the sum *)
Local Ltac rgu HR q :=
  let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm;
  rewrite ?zaluw_sll_small by lia; rewrite ?szwrap32_small by lia; first [f_equal; lia | mlia].

(* the run of NS2a (both): the type is a literal of s7 *)
Local Ltac ns2_run tyv dirs cu used m regs R HR Hfr Hms :=
  symexF s6a_segs itC14a 30%nat dirs [RVal (EVar 32%nat); RVal (EVar 34%nat)]
    [(23, ELit tyv); (9, EVar 33%nat)] [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^16)] NoRegions
    [cu; s1; used] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAU.f_inflate_table + 0xa94)) : word) m s6a_rom) R HR Hfr Hms.

(** NS2a (both), +0xa94: used' = used + (1 << curr) (curr from slot 96, used from slot 40); the ENOUGH tests by the
    type (s7): LENS with used' > 852 and DISTS with used' > 592 leave to +0xcc0 with a0 = 1 *)
Lemma blk_NS2a : forall regs m cu used,
  KM regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 96) 8 cu -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 40) 8 used ->
  0 <= cu <= 14 -> 0 <= used < 65536 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xa94)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (used + 2 ^ cu) then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xcc0)) : word)
              else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xad4)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KM R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (used + 2 ^ cu) = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (used + 2 ^ cu)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 10; 11; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m cu used HK C96 C40 Hc Hu.
  assert (P : 1 <= 2 ^ cu <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  pose proof HK as HK'. km_destr HK.
  destruct ty; cbn [it_not_enough OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6] in *; unfold ENOUGH_LENS, ENOUGH_DISTS.
  - ns2_run 0 [false; false] cu used m regs R HR Hfr Hms.
    all: try side. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-C" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [intros Hc'; discriminate|]. split; [rgu HR (5%bv : reg) | fr_weak Hfr].
  - destruct (Z.ltb_spec 852 (used + 2 ^ cu)) as [E|E].
    + ns2_run 1 [true] cu used m regs R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-L1" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; rg HR (10%bv : reg)|]. split; [rgu HR (5%bv : reg) | fr_weak Hfr].
    + ns2_run 1 [false; false] cu used m regs R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-L0" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc'; discriminate|]. split; [rgu HR (5%bv : reg) | fr_weak Hfr].
  - destruct (Z.ltb_spec 592 (used + 2 ^ cu)) as [E|E].
    + ns2_run 2 [false; true] cu used m regs R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-D1" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; rg HR (10%bv : reg)|]. split; [rgu HR (5%bv : reg) | fr_weak Hfr].
    + ns2_run 2 [false; false] cu used m regs R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-D0" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc'; discriminate|]. split; [rgu HR (5%bv : reg) | fr_weak Hfr].
Qed.
End Walk.
End FXG.
