(* ZIB_P, IbA_Tab4p (mmap-port): the P twin of              (       ), re-cut on the plain image's code: TABLE after
   the order loop (+0x478): the zero fill (lens[order[have]] = 0 up to 19 in the loop at +0x490, have = 19 at +0x4b0;
   a1 = have + 1, a2 = &order[have], a4 = 19), the code-length code's table (+0x4b4: lencode = next = codes, lenbits = 7;
   inflate_table(CODES, lens, 19, &next, &lenbits, work) at +0x4e0) and its return +0x4e4 (BAD with "invalid code
   lengths set" through the message tail +0x124, or on to CODELENS at +0x54c). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_Tab1p IbA_Tab2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac order_read :=
  lazymatch goal with
  | H : rod6p_clear ?m |- exists bs, rdn DPImg.psegs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(* the zero fill's loop head, the table call, inflate_table's return, CODELENS' entry *)
Definition tab_Z : Z := (addr! (AddrP.f_inflateBack + 0x47c)).
Definition tab_T : Z := (addr! (AddrP.f_inflateBack + 0x4a0)).
Definition tab_TR : Z := (addr! (AddrP.f_inflateBack + 0x4d0)).
Definition pcb_cl : Z := (addr! (AddrP.f_inflateBack + 0x500)).
Definition itZT_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x47c)); (addr! (AddrP.f_inflateBack + 0x4a0))] [].
Definition itIT_C : cfg := CFG [] [] [] [AddrP.f_inflate_table] [].
Definition itCL_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x500))] [].

(** the order loop ended with have = 19 (a1): straight to the call (state + 140 already holds 19) *)
Lemma tab_zf_skip : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 11 = zw 19 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_X) M s6p_rom) (mkst R' (zw tab_T) M s6p_rom)
    /\ (forall q, reg_in q [10; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H11. unfold tab_X, tab_T. symex_pc_lit.
  symex DPImg.psegs itZT_C 10%nat [true] (@nil (option expr)) [(11, ELit 19)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x468))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-ZK" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = hn < 19 (a1; a2 = order's base): into the fill loop at j = hn (a2 = &order[hn], a1 = hn + 1) *)
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x468 .. + 0x4d8): the fill
   loop's bound 19 is s9 (set at the arm's entry; 1.3.1 set a4 = 19 here), so tab_zf_start has no `a4 = 19` part;
   inflate_table's &next argument comes from s0 = state + 160 (`mv a3,s0`; 1.3.1: the frame cell 48(sp)), &lenbits
   from 48(sp) and work from 40(sp) (1.3.1: 40(sp), 32(sp)) *)
Lemma tab_zf_start : forall (M : word -> option byte) (R : bvmap 5 word) (hn : Z),
  getr R 11 = zw hn -> getr R 12 = zw IB_ORDER -> 1 <= hn <= 18 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_X) M s6p_rom) (mkst R' (zw tab_Z) M s6p_rom)
    /\ getr R' 12 = zw (IB_ORDER + 2 * hn) /\ getr R' 11 = zw (hn + 1)
    /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hn H11 H12 Hhn. unfold tab_X, tab_Z, IB_ORDER in *. symex_pc_lit.
  symex DPImg.psegs itZT_C 10%nat [false] (@nil (option expr))
    [(11, EVar 32%nat); (12, ELit AddrP.d_inflateBack__order)] [(32%nat, 19)]
    NoRegions [hn] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x468))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-ZS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one trip of the fill: lens[order[j]] = 0; back to the head while j + 1 < 19, else have = 19 and on to the call *)
Lemma tab_zf_iter : forall (M : word -> option byte) (R : bvmap 5 word) (S j : Z),
  getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 12 = zw (IB_ORDER + 2 * j) -> getr R 11 = zw (j + 1) ->
  getr R 25 = zw 19 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= j < 19 -> (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) -> rod6p_clear M ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  let M1 := wbytes M (zw (S + arr_get order_a j * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0) in
  exists R' pc' M', msteps DPImg.psegs (mkst R (zw tab_Z) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
    /\ (j + 1 < 19 -> pc' = tab_Z /\ M' = M1)
    /\ (j + 1 = 19 -> pc' = tab_T /\ M' = wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19))
    /\ getr R' 12 = zw (IB_ORDER + 2 * (j + 1)) /\ getr R' 11 = zw (j + 2)
    /\ (forall q, reg_in q [10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S j H26 H23 H12 H11 H14 HS HS2 HSa Hj OS Rod W140 WL M1.
  unfold tab_Z, tab_T, IB_ORDER in *. symex_pc_lit.
  pose proof (ib_order_range j Hj) as Hor.
  destruct (Z_lt_le_dec (j + 1) 19) as [Hc|Hc].
  - symex DPImg.psegs itZT_C 20%nat [true] [RVal (EVar 34%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168));
       (12, EAdd (ELit AddrP.d_inflateBack__order) (EMul (ELit 2) (EVar 33%nat))); (11, EAdd (EVar 33%nat) (ELit 1));
       (25, ELit 19)]
      [(32%nat, 2^63); (33%nat, 19); (34%nat, 19)]
      NoRegions [S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x47c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI1" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x47c)), M1. split; [symex_pc_lit; exact Hms|].
    split; [intros _; split; reflexivity|]. split; [intros E; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs itZT_C 20%nat [false] [RVal (EVar 34%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168));
       (12, EAdd (ELit AddrP.d_inflateBack__order) (EMul (ELit 2) (EVar 33%nat))); (11, EAdd (EVar 33%nat) (ELit 1));
       (25, ELit 19)]
      [(32%nat, 2^63); (33%nat, 19); (34%nat, 19)]
      NoRegions [S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x47c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI2" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x4a0)), (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19)).
    split; [symex_pc_lit; exact Hms|].
    split; [intros E; lia|]. split; [intros _; split; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the call: lencode = next = codes (state + 1368), lenbits = 7; inflate_table(CODES, lens, 19, &next, &lenbits,
    work), ra = tab_TR; the four addresses come from the frame (56, 48, 40, 32), lens from s7 *)
Lemma tab_tcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> (S + 7176 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 56) 8 (S + 1384) -> getr R 8 = zw (S + 160) ->
  cell DPImg.psegs M (FR + 48) 8 (S + 136) -> cell DPImg.psegs M (FR + 40) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_T) M s6p_rom)
    (mkst R' (zw AddrP.f_inflate_table)
       (wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 7))
               (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) s6p_rom)
    /\ getr R' 10 = zw 0 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw 19 /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw tab_TR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 H23 HFR HFRa HS HS2 HSa DfS C56 C48 C40 C32 WS.
  unfold tab_T, tab_TR. symex_pc_lit.
  symex DPImg.psegs itIT_C 20%nat (@nil bool)
    [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (8, EAdd (EVar 33%nat) (ELit 160))]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x4a0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-TC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table answered 0: on to CODELENS *)
Lemma tab_tret_ok : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_TR) M s6p_rom) (mkst R' (zw pcb_cl) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_TR, pcb_cl. symex_pc_lit.
  symex DPImg.psegs itCL_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x4d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** inflate_table answered 1 or -1: msg "invalid code lengths set" (+0x4e8), mode = BAD through the message tail
    (+0x124), a0 = mode, to the dispatch *)
Lemma tab_tret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt ->
  (rt = 1 \/ rt = -1) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_TR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_4))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt H2 H26 H9 H10 Hrt HFR HFRa HS HSa HZ HZa D1 D2 Cbad WZ WM.
  unfold tab_TR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex DPImg.psegs itD_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit 1)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x4d0))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-TB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs itD_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x4d0))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-TB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
