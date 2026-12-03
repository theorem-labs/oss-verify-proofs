(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbA_Cl1p IbA_Cl2p IbA_Cl3p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

 
Lemma ib_fill_ofs : forall i, 0 <= i < 2 ^ 31 -> i * 2 ^ 32 mod 2 ^ 64 / 2 ^ 31 = 2 * i.
Proof.
  intros i Hi. replace (i * 2 ^ 32) with (2 * i * 2 ^ 31) by lia.
  rewrite Z.mod_small by lia. apply Z.div_mul. lia.
Qed.

 
Definition cl_FL : Z := (addr! (AddrPS.f_inflateBack + 0x7d0)).
Definition clFL_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0x7d0))] [].
Definition clD6_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition clFE_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0x584)); (addr! (AddrPS.f_inflateBack + 0x514))] [].



 
Lemma cl_rep_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP h nl nd copy : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw copy -> getr R 27 = zw ZP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 <= h < 320 -> 0 <= nl <= 286 -> 0 <= nd <= 30 -> 0 <= copy <= 138 -> nl + nd < h + copy ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPSImg.psegsS M (FR + 72) 8 (S + 160) -> cell DPSImg.psegsS M (FR + 96) 8 BAD ->
  cell DPSImg.psegsS M (S + 156) 4 h -> cell DPSImg.psegsS M (S + 148) 4 nl -> cell DPSImg.psegsS M (S + 152) 4 nd ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_K) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrPS.a_inflateBack_9))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 8 = zw (S + 160) /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP h nl nd copy H2 H26 H13 H27 HFR HFRa HS HSa HZ HZa Hh Hnl Hnd Hc Hlt D1 D2 C72 Cbad C140 C132 C136
    WZ WM.
  unfold cl_K, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex DPSImg.psegsS clD6_C 30%nat [true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EAdd (EVar 33%nat) (ELit 160));
     RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (13, EVar 34%nat); (27, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 139); (35%nat, 320); (36%nat, 287); (37%nat, 31); (38%nat, 2^63)]
    NoRegions [FR; S; copy; h; nl; nd; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x7b4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.



Lemma cl_rep_start : forall (M : word -> option byte) (R : bvmap 5 word) (FR S h nl nd copy : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw copy ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= h < 320 -> 0 <= nl <= 286 -> 0 <= nd <= 30 -> 0 <= copy <= 138 -> h + copy <= nl + nd ->
  cell DPSImg.psegsS M (FR + 72) 8 (S + 160) ->
  cell DPSImg.psegsS M (S + 156) 4 h -> cell DPSImg.psegsS M (S + 148) 4 nl -> cell DPSImg.psegsS M (S + 152) 4 nd ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_K) M s6p_rom) (mkst R' (zw cl_FL) M s6p_rom)
    /\ getr R' 8 = zw (S + 160) /\ getr R' 11 = zw h /\ getr R' 12 = zw nl
    /\ getr R' 14 = zw (h + copy) /\ getr R' 13 = zw (nl + nd)
    /\ (forall q, reg_in q [8; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S h nl nd copy H2 H26 H13 HFR HFRa HS HSa Hh Hnl Hnd Hc Hle C72 C140 C132 C136.
  unfold cl_K, cl_FL. symex_pc_lit.
  symex DPSImg.psegsS clFL_C 20%nat [false]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EAdd (EVar 33%nat) (ELit 160))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (13, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 139); (35%nat, 320); (36%nat, 287); (37%nat, 31)]
    NoRegions [FR; S; copy; h; nl; nd] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x7b4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma cl_fill_iter : forall (M : word -> option byte) (R : bvmap 5 word) (S i e len : Z),
  getr R 24 = zw (S + 168) -> getr R 11 = zw i -> getr R 14 = zw e -> getr R 10 = zw len ->
  0 < S -> S + 7176 < 2 ^ 63 -> 0 <= i < 320 -> i + 1 < e <= 320 -> 0 <= len < 65536 ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_FL) M s6p_rom)
                (mkst R' (zw cl_FL) (wbytes M (zw (S + i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 len)) s6p_rom)
    /\ getr R' 11 = zw (i + 1)
    /\ (forall q, reg_in q [11; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S i e len H23 H11 H14 H10 HS HS2 Hi He Hl WL.
  unfold cl_FL. symex_pc_lit.
  symex DPSImg.psegsS clFL_C 20%nat [true] (@nil (option expr))
    [(24, EAdd (EVar 32%nat) (ELit 168)); (11, EVar 33%nat); (14, EVar 34%nat); (10, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 320); (34%nat, 321); (35%nat, 65536)]
    NoRegions [S; i; e; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x7d0))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?(ib_fill_ofs i) by lia.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FI" G end.
  rewrite ?(ib_fill_ofs i) in Hms by lia.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.



Lemma cl_fill_last : forall (M : word -> option byte) (R : bvmap 5 word) (S i len nn : Z),
  getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 11 = zw i -> getr R 14 = zw (i + 1) -> getr R 10 = zw len ->
  getr R 13 = zw nn ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= i < 320 -> i + 1 <= nn <= 316 -> 0 <= len < 65536 ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  exists R' pc', msteps DPSImg.psegsS (mkst R (zw cl_FL) M s6p_rom)
      (mkst R' (zw pc') (wbytes (wbytes M (zw (S + i * 2 ^ 1 + 168)) (Z_to_le_bytes 2 len))
                               (zw (S + 156)) (Z_to_le_bytes 4 (i + 1))) s6p_rom)
    /\ pc' = (if i + 1 <? nn then cl_H else cl_X)
    /\ getr R' 11 = zw (i + 1)
    /\ (forall q, reg_in q [11; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S i len nn H26 H23 H11 H14 H10 H13 HS HS2 HSa Hi Hnn Hl W140 WL.
  unfold cl_FL. symex_pc_lit.
  destruct (Z.ltb_spec (i + 1) nn) as [Hc|Hc].
  - symex DPSImg.psegsS clFE_C 20%nat [false; true] (@nil (option expr))
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168)); (11, EVar 33%nat); (14, EAdd (EVar 33%nat) (ELit 1));
       (10, EVar 34%nat); (13, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 320); (34%nat, 65536); (35%nat, 317)]
      NoRegions [S; i; len; nn] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x7d0))) M s6p_rom) R' HR Hfr Hms.
    all: rewrite ?(ib_fill_ofs i) by lia.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FL1" G end.
    rewrite ?(ib_fill_ofs i) in Hms by lia.
    exists R', (addr! (AddrPS.f_inflateBack + 0x584)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_H; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPSImg.psegsS clFE_C 20%nat [false; false] (@nil (option expr))
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168)); (11, EVar 33%nat); (14, EAdd (EVar 33%nat) (ELit 1));
       (10, EVar 34%nat); (13, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 320); (34%nat, 65536); (35%nat, 317)]
      NoRegions [S; i; len; nn] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x7d0))) M s6p_rom) R' HR Hfr Hms.
    all: rewrite ?(ib_fill_ofs i) by lia.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FL2" G end.
    rewrite ?(ib_fill_ofs i) in Hms by lia.
    exists R', (addr! (AddrPS.f_inflateBack + 0x514)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_X; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
