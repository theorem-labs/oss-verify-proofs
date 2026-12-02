(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's new sub-table, the rest (            +0x904 .. +0x9b8, then
   +0x620 .. +0x630): used' = used + (1 << curr); LENS with used' > 852 or DISTS with used' > 592 return 1 (+0xab8, the
   flags in slots 16 / 8); else used' is stored, the root table's entry at *table + 4 low (low = huff & mask; the
   shadow of &table checked again, the entry's three stores checked) holds op = curr, bits = root, val = next' - table
   with next' = next + (1 << curr_old) (slot 80), drop = root, and slots 80 / 64 get 1 << curr and low. *)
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

Definition itC14a : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x988)); (addr! (AddrA.f_inflate_table + 0xac4))] [].
Definition itC14b : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x684))] [].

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
(* the flag tests: used' < 853 / 593 as booleans, and the flags' literals *)
Local Ltac gflag :=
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
Local Ltac km_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K27 & K13 & K14 & K12 & K8 & K18 & K26 & K3 & K4).

(** NS2a, +0x904: used' = used + (1 << curr); the ENOUGH tests by the type's flags *)
Lemma blk_NS2a : forall st regs m cnt tb cu,
  KM regs -> IM65 m cnt (t_work st) tb NXT bt (SVm st) -> getr regs 11 = zw (2 ^ cu) ->
  0 <= cu <= 14 -> 0 <= t_used st < 65536 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m s6a_rom)
     (mkst R (if it_not_enough ty (t_used st + 2 ^ cu) then ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
              else ((waddr! (AddrA.f_inflate_table + 0x988)) : word)) m s6a_rom)
   /\ KM R /\ (it_not_enough ty (t_used st + 2 ^ cu) = true -> getr R 10 = zw 1)
   /\ getr R 17 = zw (t_used st + 2 ^ cu)
   /\ (forall r, reg_in r [10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m cnt tb cu HK HM H11 Hc Hu.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (C8 & C16 & _ & C32 & _).
  assert (P : 1 <= 2 ^ cu <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  pose proof HK as HK'. km_destr HK.
  destruct ty; cbn [it_not_enough dflA lflA] in *; unfold ENOUGH_LENS, ENOUGH_DISTS.
  - symexF s6a_segs itC14a 20%nat [false; false] [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0)]
      [(11, EVar 32%nat); (9, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^63); (34%nat, 2^16)] NoRegions
      [2 ^ cu; s1; t_used st] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-C" G end.
    exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [intros Hc'; discriminate|]. split; [rgm HR (17%bv : reg) | fr_weak Hfr].
  - destruct (Z.ltb_spec 852 (t_used st + 2 ^ cu)) as [E|E].
    + symexF s6a_segs itC14a 20%nat [true] [RVal (EVar 34%nat); RVal (ELit 1)]
        [(11, EVar 32%nat); (9, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^63); (34%nat, 2^16)] NoRegions
        [2 ^ cu; s1; t_used st] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-L1" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; rg HR (10%bv : reg)|]. split; [rgm HR (17%bv : reg) | fr_weak Hfr].
    + symexF s6a_segs itC14a 20%nat [false; false] [RVal (EVar 34%nat); RVal (ELit 1); RVal (ELit 0)]
        [(11, EVar 32%nat); (9, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^63); (34%nat, 2^16)] NoRegions
        [2 ^ cu; s1; t_used st] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-L0" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc'; discriminate|]. split; [rgm HR (17%bv : reg) | fr_weak Hfr].
  - destruct (Z.ltb_spec 592 (t_used st + 2 ^ cu)) as [E|E].
    + symexF s6a_segs itC14a 20%nat [false; true] [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 1)]
        [(11, EVar 32%nat); (9, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^63); (34%nat, 2^16)] NoRegions
        [2 ^ cu; s1; t_used st] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-D1" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; rg HR (10%bv : reg)|]. split; [rgm HR (17%bv : reg) | fr_weak Hfr].
    + symexF s6a_segs itC14a 20%nat [false; false] [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 1)]
        [(11, EVar 32%nat); (9, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^63); (34%nat, 2^16)] NoRegions
        [2 ^ cu; s1; t_used st] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "NS2a-LEFT-D0" G end.
      exists R. split; [exact Hms|]. split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc'; discriminate|]. split; [rgm HR (17%bv : reg) | fr_weak Hfr].
Qed.
End Walk.
End FXG.
