(* reloc14 5167ad302cd6f30109f3a4d40036e770 *)
(* E24b, IbA_Tab4 (       ): inflateBack's TABLE arm after the order loop: the zero fill (lens[order[have]] = 0 up to
   19, have = 19), the code-length code's table (inflate_table(CODES, lens, 19, &next, &lenbits, work) with
   lencode = next = codes, lenbits = 7), and its return (BAD with "invalid code lengths set", or on to CODELENS). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab1 IbA_Tab2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac order_read :=
  lazymatch goal with
  | H : rod6_clear ?m |- exists bs, rdn s6u_segs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(* the zero fill's loop head, the table call, inflate_table's return, CODELENS' entry *)
Definition tab_Z : Z := (addr! (AddrU.f_inflateBack + 0x2f0)).
Definition tab_T : Z := (addr! (AddrU.f_inflateBack + 0x32c)).
Definition tab_TR : Z := (addr! (AddrU.f_inflateBack + 0x35c)).
Definition pcb_cl : Z := (addr! (AddrU.f_inflateBack + 0x5cc)).
Definition itZT_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x2f0)); (addr! (AddrU.f_inflateBack + 0x32c))] [].
Definition itIT_C : cfg := CFG [] [] [] [AddrU.f_inflate_table] [].
Definition itCL_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x5cc))] [].

(** the order loop ended with have = 19: straight to the call (s2 = have) *)
Lemma tab_zf_skip : forall (M : word -> option byte) (R : bvmap 5 word) (hv : Z),
  getr R 13 = zw 19 -> getr R 10 = zw hv -> 0 <= hv < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw tab_X) M s6u_rom) (mkst R' (zw tab_T) M s6u_rom)
    /\ getr R' 18 = zw hv /\ (forall q, reg_in q [10; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hv H13 H10 Hhv. unfold tab_X, tab_T. symex_pc_lit.
  symex s6u_segs itZT_C 10%nat [true] (@nil (option expr)) [(13, ELit 19); (10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [hv] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2d8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = hn < 19: into the fill loop at j = hn *)
Lemma tab_zf_start : forall (M : word -> option byte) (R : bvmap 5 word) (hn hv : Z),
  getr R 13 = zw hn -> getr R 10 = zw hv -> getr R 14 = zw IB_ORDER -> getr R 11 = zw (hn - 1) ->
  1 <= hn <= 18 -> 0 <= hv < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw tab_X) M s6u_rom) (mkst R' (zw tab_Z) M s6u_rom)
    /\ getr R' 18 = zw hv /\ getr R' 13 = zw (2 * hn) /\ getr R' 14 = zw (IB_ORDER + 2 * hn)
    /\ (forall q, reg_in q [10; 11; 13; 14; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hn hv H13 H10 H14 H11 Hhn Hhv. unfold tab_X, tab_Z, IB_ORDER in *. symex_pc_lit.
  symex s6u_segs itZT_C 10%nat [false] (@nil (option expr))
    [(13, EVar 32%nat); (10, EVar 33%nat); (14, ELit AddrU.d_inflateBack__order); (11, EVar 34%nat)]
    [(32%nat, 19); (33%nat, 2^31); (34%nat, 18)]
    NoRegions [hn; hv; hn - 1] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2d8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-ZS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one trip of the fill: lens[order[j]] = 0; back to the head while j + 1 < 19, else have = 19 and on to the call *)
Lemma tab_zf_iter : forall (M : word -> option byte) (R : bvmap 5 word) (FR S j : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw (2 * j) -> getr R 14 = zw (IB_ORDER + 2 * j) ->
  getr R 12 = zw (- (IB_ORDER + 1)) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= j < 19 -> (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  AddrU.img_hi <= FR -> rod6_clear M ->
  cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  let M1 := wbytes M (zw (S + arr_get order_a j * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0) in
  exists R' pc' M', msteps s6u_segs (mkst R (zw tab_Z) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
    /\ (j + 1 < 19 -> pc' = tab_Z /\ M' = M1)
    /\ (j + 1 = 19 -> pc' = tab_T /\ M' = wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19))
    /\ getr R' 13 = zw (2 * (j + 1)) /\ getr R' 14 = zw (IB_ORDER + 2 * (j + 1))
    /\ (forall q, reg_in q [10; 11; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S j H2 H26 H13 H14 H12 HFR HFRa HS HS2 HSa Hj DfS OS OF Rod C120 C128 W140 WL M1.
  unfold tab_Z, tab_T, IB_ORDER in *. symex_pc_lit.
  pose proof (ib_order_range j Hj) as Hor.
  destruct (Z_lt_le_dec (j + 1) 19) as [Hc|Hc].
  - symex s6u_segs itZT_C 30%nat [false; false; true]
      [RVal (EVar 35%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (13, EMul (ELit 2) (EVar 34%nat)); (14, EAdd (ELit AddrU.d_inflateBack__order) (EMul (ELit 2) (EVar 34%nat)));
       (12, ELit (addr! (- (AddrU.d_inflateBack__order + 1))))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 19); (35%nat, 19)]
      NoRegions [FR; S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2f0))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI1" G end.
    match type of Hms with ?T => idtac "HMS-ZI1" T end.
    exists R', (addr! (AddrU.f_inflateBack + 0x2f0)), M1. split; [symex_pc_lit; exact Hms|].
    split; [intros _; split; reflexivity|]. split; [intros E; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs itZT_C 30%nat [false; false; false]
      [RVal (EVar 35%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (13, EMul (ELit 2) (EVar 34%nat)); (14, EAdd (ELit AddrU.d_inflateBack__order) (EMul (ELit 2) (EVar 34%nat)));
       (12, ELit (addr! (- (AddrU.d_inflateBack__order + 1))))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 19); (35%nat, 19)]
      NoRegions [FR; S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2f0))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI2" G end.
    match type of Hms with ?T => idtac "HMS-ZI2" T end.
    exists R', (addr! (AddrU.f_inflateBack + 0x32c)), (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19)).
    split; [symex_pc_lit; exact Hms|].
    split; [intros E; lia|]. split; [intros _; split; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the call: lencode = next = codes (state + 1368), lenbits = 7; inflate_table(CODES, lens, 19, &next, &lenbits,
    work), ra = tab_TR *)
Lemma tab_tcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 ->
  S mod 16 = 0 -> (S + 7176 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 16) 8 (S + 1384) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  cell s6u_segs M (FR + 32) 8 (S + 160) -> cell s6u_segs M (FR + 112) 8 (S + 136) ->
  cell s6u_segs M (FR + 24) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_T) M s6u_rom)
    (mkst R' (zw AddrU.f_inflate_table)
       (wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 7))
               (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) s6u_rom)
    /\ getr R' 10 = zw 0 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw 19 /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw tab_TR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 HFR HFRa HS HS2 HSa DfS C16 C128 C32 C112 C24 WS.
  unfold tab_T, tab_TR. symex_pc_lit.
  symex s6u_segs itIT_C 20%nat (@nil bool)
    [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (EAdd (EVar 33%nat) (ELit 160));
     RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x32c))) M s6u_rom) R' HR Hfr Hms.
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
  exists R', msteps s6u_segs (mkst R (zw tab_TR) M s6u_rom) (mkst R' (zw pcb_cl) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_TR, pcb_cl. symex_pc_lit.
  symex s6u_segs itCL_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x35c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** inflate_table answered 1 or -1: msg "invalid code lengths set", mode = BAD, a0 = have (s2), to the dispatch *)
Lemma tab_tret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw rt -> getr R 18 = zw hv ->
  (rt = 1 \/ rt = -1) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hv < 2 ^ 31 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_TR) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_2))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 10 = zw hv /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt hv H2 H26 H10 H18 Hrt HFR HFRa HS HSa HZ HZa Hhv D1 D2 CZ Cbad WZ WM.
  unfold tab_TR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex s6u_segs itD_C 20%nat [false] [RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 1); (18, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63)]
      NoRegions [FR; S; hv; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x35c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-TB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs itD_C 20%nat [false] [RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit (-1)); (18, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63)]
      NoRegions [FR; S; hv; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x35c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-TB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
