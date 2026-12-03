(* E24b, IbA_Cl6 (       ): CODELENS's repeat check and fill (         0x8d8-0x930): have + copy > nlen + ndist is
   "invalid bit length repeat" (0x117c); else lens[have++] = len, copy times (the loop at 0x900), have to state + 140,
   then the loop's head or its end. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Cl1 IbA_Cl2 IbA_Cl3.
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

Definition cl_FL : Z := (addr! (AddrU.f_inflateBack + 0x8dc)).
Definition cl_B17 : Z := (addr! (AddrU.f_inflateBack + 0x1144)).
Definition clFB_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x8dc)); (addr! (AddrU.f_inflateBack + 0x1144))] [].
Definition clFE_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x8dc)); (addr! (AddrU.f_inflateBack + 0x5f8));
                                        (addr! (AddrU.f_inflateBack + 0x5e4))] [].

(** too many lengths: "invalid bit length repeat" *)
Lemma cl_rep_bad : forall (M : word -> option byte) (R : bvmap 5 word) (S h nl nd copy : Z),
  getr R 19 = zw S -> getr R 14 = zw copy ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= h <= 320 -> 0 <= nl <= 286 -> 0 <= nd <= 30 -> 3 <= copy <= 138 -> nl + nd < h + copy ->
  cell s6u_segs M (S + 156) 4 h -> cell s6u_segs M (S + 148) 4 nl -> cell s6u_segs M (S + 152) 4 nd ->
  exists R', msteps s6u_segs (mkst R (zw cl_F) M s6u_rom) (mkst R' (zw cl_B17) M s6u_rom)
    /\ (forall q, reg_in q [11; 12; 15; 16]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S h nl nd copy H26 H14 HS HS2 HSa Hh Hnl Hnd Hc Hlt C140 C132 C136.
  unfold cl_F, cl_B17. symex_pc_lit.
  symex s6u_segs clFB_C 20%nat [true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat)]
    [(19, EVar 32%nat); (14, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 321); (34%nat, 287); (35%nat, 31); (36%nat, 139)]
    NoRegions [S; h; nl; nd; copy] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x8b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RB" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the check passes: to the fill loop's head (a1 = have, a4 = copy, a5 = nlen + ndist, a6 = 320) *)
Lemma cl_rep_start : forall (M : word -> option byte) (R : bvmap 5 word) (S h nl nd copy : Z),
  getr R 19 = zw S -> getr R 14 = zw copy ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= h <= 320 -> 0 <= nl <= 286 -> 0 <= nd <= 30 -> 3 <= copy <= 138 -> h + copy <= nl + nd ->
  cell s6u_segs M (S + 156) 4 h -> cell s6u_segs M (S + 148) 4 nl -> cell s6u_segs M (S + 152) 4 nd ->
  exists R', msteps s6u_segs (mkst R (zw cl_F) M s6u_rom) (mkst R' (zw cl_FL) M s6u_rom)
    /\ getr R' 11 = zw h /\ getr R' 15 = zw (nl + nd) /\ getr R' 16 = zw 320 /\ getr R' 12 = zw nl
    /\ (forall q, reg_in q [11; 12; 15; 16; 17]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S h nl nd copy H26 H14 HS HS2 HSa Hh Hnl Hnd Hc Hlt C140 C132 C136.
  unfold cl_F, cl_FL. symex_pc_lit.
  symex s6u_segs clFB_C 20%nat [false; false] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat)]
    [(19, EVar 32%nat); (14, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 321); (34%nat, 287); (35%nat, 31); (36%nat, 139)]
    NoRegions [S; h; nl; nd; copy] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x8b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RS" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (16%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one fill trip with more to come: lens[i] = len, i + 1, copy - 1 *)
Lemma cl_fill_iter : forall (M : word -> option byte) (R : bvmap 5 word) (FR S i c len : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 11 = zw i -> getr R 14 = zw c -> getr R 13 = zw len ->
  getr R 16 = zw 320 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= i < 320 -> 2 <= c <= 138 -> 0 <= len < 65536 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_FL) M s6u_rom)
      (mkst R' (zw cl_FL) (wbytes M (zw (S + i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 len)) s6u_rom)
    /\ getr R' 11 = zw (i + 1) /\ getr R' 14 = zw (c - 1)
    /\ (forall q, reg_in q [5; 11; 14; 17]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S i c len H2 H26 H11 H14 H13 H16 HFR HFRa HS HS2 HSa Hi Hc Hl DfS OS Rod C120 C128 WL.
  unfold cl_FL. symex_pc_lit.
  symex s6u_segs clFE_C 20%nat [false; false; true]
    [RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (11, EVar 34%nat); (14, EVar 35%nat); (13, EVar 36%nat); (16, ELit 320)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 320); (35%nat, 139); (36%nat, 65536)]
    NoRegions [FR; S; i; c; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x8dc))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FI" G end.
  match type of Hms with ?T => idtac "HMS-FI" T end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the last fill trip: lens[i] = len, have = i + 1 to state + 140; the loop's head or its end *)
Lemma cl_fill_last : forall (M : word -> option byte) (R : bvmap 5 word) (FR S i len nn : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 11 = zw i -> getr R 14 = zw 1 -> getr R 13 = zw len ->
  getr R 16 = zw 320 -> getr R 15 = zw nn ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= i < 320 -> 0 <= len < 65536 -> 0 <= nn <= 316 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  exists R' pc', msteps s6u_segs (mkst R (zw cl_FL) M s6u_rom)
      (mkst R' (zw pc') (wbytes (wbytes M (zw (S + i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 len))
                               (zw (S + 156)) (Z_to_le_bytes 4 (i + 1))) s6u_rom)
    /\ pc' = (if i + 1 <? nn then cl_H else cl_X)
    /\ (forall q, reg_in q [5; 11; 14; 17]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S i len nn H2 H26 H11 H14 H13 H16 H15 HFR HFRa HS HS2 HSa Hi Hl Hnn DfS OS Rod C120 C128 W140 WL.
  unfold cl_FL. symex_pc_lit.
  destruct (Z.ltb_spec (i + 1) nn) as [Hc|Hc].
  - symex s6u_segs clFE_C 20%nat [false; false; false; true]
      [RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (11, EVar 34%nat); (14, ELit 1); (13, EVar 35%nat); (16, ELit 320);
       (15, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 320); (35%nat, 65536); (36%nat, 317)]
      NoRegions [FR; S; i; len; nn] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x8dc))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FL1" G end.
    exists R', (addr! (AddrU.f_inflateBack + 0x5f8)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_H; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs clFE_C 20%nat [false; false; false; false]
      [RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (11, EVar 34%nat); (14, ELit 1); (13, EVar 35%nat); (16, ELit 320);
       (15, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 320); (35%nat, 65536); (36%nat, 317)]
      NoRegions [FR; S; i; len; nn] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x8dc))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FL2" G end.
    exists R', (addr! (AddrU.f_inflateBack + 0x5e4)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_X; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
