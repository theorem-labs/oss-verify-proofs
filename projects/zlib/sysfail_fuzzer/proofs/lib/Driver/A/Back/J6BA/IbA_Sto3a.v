(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbLib6a IbIn6a IbA_Sto1a IbA_Sto2a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.
Definition sto_IR : Z := (addr! (AddrAS.f_inflateBack + 0x774)).
Definition sto_O : Z := (addr! (AddrAS.f_inflateBack + 0x784)).
Definition sto_OR : Z := (addr! (AddrAS.f_inflateBack + 0x848)).
Definition sto_M : Z := (addr! (AddrAS.f_inflateBack + 0x79c)).
Definition sto_MR : Z := (addr! (AddrAS.f_inflateBack + 0x7bc)).
Definition icO_C : cfg := CFG [] [] [] [sto_O] [].
Definition icI_C : cfg := CFG [] [] [] [AddrAS.f_ib_in] [].
Definition icN_C : cfg := CFG [] [] [] [pcb_innull2] [].
Definition icM_C : cfg := CFG [] [] [] [sto_M] [].
Definition icU_C : cfg := CFG [] [] [] [AddrAS.f_ib_out] [].
Definition icL_C : cfg := CFG [] [] [] [pcb_leave] [].
Definition icA_C : cfg := CFG [] [] [] [AddrAS.f___asan_memcpy] [].
Definition icB_C : cfg := CFG [] [] [] [sto_C; sto_Z] [].
Lemma sto_c_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_C) M s6a_rom) (mkst R' (zw sto_O) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R have H21 Hh. unfold sto_C, sto_O. symex_pc_lit.
  symexF s6a_segs icO_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x75c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CG" T end; fail]|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity | match type of Hfr with ?T => idtac "FR-CG" T end; fail].
Qed.
Lemma sto_c_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP P : Z),
  getr R 9 = zw FA -> getr R 21 = zw 0 -> getr R 23 = zw (NF + 32) -> getr R 12 = zw P ->
  0 < FA < 2 ^ 59 -> 0 <= CP < 2 ^ 63 -> 0 < NF < 2 ^ 47 -> 0 <= P < 2 ^ 63 ->
  cell s6a_segs M (FA + 432) 8 CP -> cell s6a_segs M (FA + 400) 8 AddrAS.f_ib_in -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_C) M s6a_rom) (mkst R' (zw AddrAS.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw sto_IR /\ getr R' 21 = zw P
    /\ (forall q, reg_in q [1; 10; 11; 12; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP P H9 H21 H23 H12 HFA HC HNF HP C432 C400 Rf. unfold sto_C, sto_IR. symex_pc_lit.
  symexF s6a_segs icI_C 10%nat [false] [RVal (EVar 34%nat); RVal (ELit AddrAS.f_ib_in)]
    [(9, EVar 32%nat); (21, ELit 0); (23, EVar 33%nat); (12, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63); (35%nat, 2^63)]
    NoRegions [FA; NF + 32; CP; P] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x75c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CC" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CC" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_ir_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (n P : Z),
  getr R 10 = zw n -> getr R 21 = zw P -> 0 < n < 2 ^ 31 -> 0 <= P < 2 ^ 63 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_IR) M s6a_rom) (mkst R' (zw sto_O) M s6a_rom)
    /\ getr R' 12 = zw P /\ getr R' 21 = zw n /\ (forall q, reg_in q [12; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R n P H10 H21 Hn HP. unfold sto_IR, sto_O. symex_pc_lit.
  symexF s6a_segs icO_C 10%nat [true] (@nil (option expr)) [(10, EVar 32%nat); (21, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^63)] NoRegions [n; P] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x774))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRG" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IRG" T end; fail]|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_ir_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA LF P : Z),
  getr R 10 = zw 0 -> getr R 9 = zw FA -> getr R 19 = zw LF -> getr R 21 = zw P ->
  0 < FA < 2 ^ 59 -> 0 <= LF < 2 ^ 64 -> 0 <= P < 2 ^ 63 ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_IR) M s6a_rom)
                (mkst R' (zw pcb_innull2) (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 LF)) s6a_rom)
    /\ getr R' 12 = zw P /\ getr R' 21 = zw 0 /\ (forall q, reg_in q [12; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA LF P H10 H9 H19 H21 HFA Hl HP WF Rf. unfold sto_IR, pcb_innull2. symex_pc_lit.
  symexF s6a_segs icN_C 10%nat [false] (@nil (option expr))
    [(10, ELit 0); (9, EVar 32%nat); (19, EVar 33%nat); (21, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^63)] NoRegions [FA; LF; P] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x774))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IRN" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IRN" T end; fail]|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma sto_o_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (len have left : Z),
  getr R 19 = zw left -> getr R 21 = zw have -> getr R 24 = zw len ->
  0 < left < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 <= len < 2 ^ 32 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_O) M s6a_rom) (mkst R' (zw sto_M) M s6a_rom)
    /\ getr R' 24 = zw (Z.min (Z.min len have) left) /\ getr R' 10 = zw have
    /\ (forall q, reg_in q [10; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R len have left H19 H21 H24 Hl Hh Hn. unfold sto_O, sto_M. symex_pc_lit.
  destruct (Z.ltb_spec len have) as [L1|L1].
  - destruct (Z.ltb_spec len left) as [L2|L2].
    + symexF s6a_segs icM_C 10%nat [false; true; true] (@nil (option expr))
        [(19, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x784))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG1" T end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
    + symexF s6a_segs icM_C 10%nat [false; true; false] (@nil (option expr))
        [(19, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x784))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG2" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG2" T end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - destruct (Z.ltb_spec have left) as [L2|L2].
    + symexF s6a_segs icM_C 10%nat [false; false; true] (@nil (option expr))
        [(19, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x784))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG3" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG3" T end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; rz|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
    + symexF s6a_segs icM_C 10%nat [false; false; false] (@nil (option expr))
        [(19, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat)] [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^32)]
        NoRegions [left; have; len] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x784))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OG4" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OG4" T end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
Qed.
Lemma sto_o_out : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S OD W ws : Z),
  getr R 9 = zw FA -> getr R 19 = zw 0 -> getr R 22 = zw OD -> getr R 18 = zw AddrAS.f_ib_out ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 -> 0 <= OD < 2 ^ 64 -> 0 <= W < 2 ^ 63 -> 0 < ws < 2 ^ 31 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 ->
  cell s6a_segs M (FA + 304) 8 (shadow_of (S + 88)) -> cell s6a_segs M (shadow_of (S + 88)) 1 0 ->
  cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)) -> cell s6a_segs M (shadow_of (S + 72)) 1 0 ->
  cell s6a_segs M (FA + 280) 8 (shadow_of (S + 76)) -> cell s6a_segs M (shadow_of (S + 76)) 1 0 ->
  cell s6a_segs M (FA + 312) 8 (S + 88) -> cell s6a_segs M (FA + 328) 8 (S + 72) ->
  cell s6a_segs M (FA + 288) 8 (S + 76) ->
  cell s6a_segs M (S + 88) 8 W -> cell s6a_segs M (S + 72) 4 ws ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_O) M s6a_rom)
                (mkst R' (zw AddrAS.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6a_rom)
    /\ getr R' 10 = zw OD /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw sto_OR
    /\ getr R' 26 = zw W /\ getr R' 19 = zw ws
    /\ (forall q, reg_in q [1; 10; 11; 12; 19; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S OD W ws H9 H19 H22 H18 HFA HS HSa HC HW Hws DS AmS AmF C304 Sh88 C320 Sh72 C280 Sh76 C312
    C328 C288 CW Cws W76 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 88) ltac:(lia)) as R72. pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60.
  pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64. unfold SHB in R72, R60, R64.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 88) AmS AmS ltac:(lia)) as A72.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 72) AmS AmS ltac:(lia)) as A60.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 76) AmS AmS ltac:(lia)) as A64.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 76) AmS AmF ltac:(lia)) as F64.
  unfold sto_O, sto_OR. symex_pc_lit.
  symexF s6a_segs icU_C 30%nat [true; true; false; false]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
     RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(9, EVar 32%nat); (19, ELit 0); (22, EVar 33%nat); (18, ELit AddrAS.f_ib_out)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^63);
     (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60)]
    NoRegions [FA; OD; shadow_of (S + 88); shadow_of (S + 72); S + 88; W; shadow_of (S + 76); S + 72; ws; S + 76]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x784))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-OO" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OO" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | rz]| fr_done Hfr].
Qed.
Lemma sto_or_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (W len have ws : Z),
  getr R 10 = zw 0 -> getr R 26 = zw W -> getr R 21 = zw have -> getr R 24 = zw len -> getr R 19 = zw ws ->
  0 <= W < 2 ^ 63 -> 0 < have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 < ws < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_OR) M s6a_rom) (mkst R' (zw sto_M) M s6a_rom)
    /\ getr R' 12 = zw W /\ getr R' 24 = zw (Z.min (Z.min len have) ws) /\ getr R' 10 = zw have
    /\ (forall q, reg_in q [10; 12; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R W len have ws H10 H26 H21 H24 H19 HW Hh Hn Hws. unfold sto_OR, sto_M. symex_pc_lit.
  destruct (Z.leb_spec have len) as [L1|L1].
  - destruct (Z.ltb_spec have ws) as [L2|L2].
    + symexF s6a_segs icM_C 12%nat [true; true; true] (@nil (option expr))
        [(10, ELit 0); (26, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat); (19, EVar 35%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31)]
        NoRegions [W; have; len; ws] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x848))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK1" T end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; rz|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
    + symexF s6a_segs icM_C 12%nat [true; true; false] (@nil (option expr))
        [(10, ELit 0); (26, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat); (19, EVar 35%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31)]
        NoRegions [W; have; len; ws] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x848))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK2" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK2" T end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; rz|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
  - destruct (Z.ltb_spec len ws) as [L2|L2].
    + symexF s6a_segs icM_C 12%nat [true; false; true] (@nil (option expr))
        [(10, ELit 0); (26, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat); (19, EVar 35%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31)]
        NoRegions [W; have; len; ws] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x848))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK3" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK3" T end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
    + symexF s6a_segs icM_C 12%nat [true; false; false] (@nil (option expr))
        [(10, ELit 0); (26, EVar 32%nat); (21, EVar 33%nat); (24, EVar 34%nat); (19, EVar 35%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^32); (35%nat, 2^31)]
        NoRegions [W; have; len; ws] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x848))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORK4" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORK4" T end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; rz| fr_done Hfr].
Qed.
Lemma sto_or_stop : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA LF rc ZP : Z),
  getr R 10 = zw rc -> rc <> 0 -> 0 <= rc < 2 ^ 64 -> getr R 9 = zw FA -> getr R 19 = zw LF ->
  0 < FA < 2 ^ 59 -> 0 <= LF < 2 ^ 64 -> 0 < ZP < 2 ^ 59 -> cell s6a_segs M (FA + 264) 8 ZP ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_OR) M s6a_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 LF)) s6a_rom)
    /\ getr R' 19 = zw (-5) /\ getr R' 24 = zw (-5) /\ getr R' 22 = zw ZP
    /\ (forall q, reg_in q [19; 22; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA LF rc ZP H10 Hrc Hr H9 H19 HFA Hl HZ C264 WF Rf. unfold sto_OR, pcb_leave. symex_pc_lit.
  symexF s6a_segs icL_C 10%nat [false] [RVal (EVar 35%nat)] [(10, EVar 34%nat); (9, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^59)] NoRegions [FA; LF; rc; ZP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x848))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ORS" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ORS" T end; fail]|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
