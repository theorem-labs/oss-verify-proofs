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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbA_Cl7p.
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



Definition clD8_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition clIT8_C : cfg := CFG [] [] [] [AddrPS.f_inflate_table] [].
Definition clLEN_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0x8a4))] [].

 
Lemma cl_tab_lret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt -> (rt = 1 \/ rt = -1) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPSImg.psegsS M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_LR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrPS.a_inflateBack_6))    
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt H2 H26 H9 H10 Hrt HFR HFRa HS HSa HZ HZa D1 D2 Cbad WZ WM.
  unfold cl_LR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex DPSImg.psegsS clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit 1)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x82c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-LB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPSImg.psegsS clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x82c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-LB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma cl_tab_dret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt -> (rt = 1 \/ rt = -1) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPSImg.psegsS M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_DR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrPS.a_inflateBack_8))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt H2 H26 H9 H10 Hrt HFR HFRa HS HSa HZ HZa D1 D2 Cbad WZ WM.
  unfold cl_DR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex DPSImg.psegsS clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit 1)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPSImg.psegsS clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.



Lemma cl_tab_dcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S nl nd nxp : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 8 = zw (S + 160) ->
  getr R 25 = zw (S + 808) -> getr R 10 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> 257 <= nl <= 286 -> 1 <= nd <= 30 -> 0 <= nxp < 2 ^ 64 ->
  cell DPSImg.psegsS M (S + 160) 8 nxp -> cell DPSImg.psegsS M (S + 148) 4 nl -> cell DPSImg.psegsS M (S + 152) 4 nd ->
  cell DPSImg.psegsS M (FR + 24) 8 (S + 140) ->
  (forall x : word, S + 128 <= bv_unsigned x < S + 144 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_LR) M s6p_rom)
    (mkst R' (zw AddrPS.f_inflate_table)
       (wbytes (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 nxp)) (zw (S + 140)) (Z_to_le_bytes 4 6)) s6p_rom)
    /\ getr R' 10 = zw 2 /\ getr R' 11 = zw (S + 168 + 2 * nl) /\ getr R' 12 = zw nd /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 140) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw cl_DR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S nl nd nxp H2 H26 H23 H8 H24 H10 HFR HFRa HS HS2 HSa DfS Hnl Hnd Hnx C144 C132 C136 C8 WS.
  unfold cl_LR. symex_pc_lit.
  symex DPSImg.psegsS clIT8_C 30%nat [true]
    [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 140))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (8, EAdd (EVar 33%nat) (ELit 160));
     (25, EAdd (EVar 33%nat) (ELit 808)); (10, ELit 0)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 287); (36%nat, 31)]
    NoRegions [FR; S; nxp; nl; nd] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x82c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; lia|].
  split; [symex_reg HR (12%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma cl_tab_dret_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  cell DPSImg.psegsS M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw cl_DR) M s6p_rom)
    (mkst R' (zw (pcb_arm LEN)) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
    /\ getr R' 10 = zw LEN
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 H10 HFR HFRa HS HSa Cbad WM.
  unfold cl_DR, pcb_arm. cbn [Z.eqb Pos.eqb LEN TABLE STORED TYPE]. symex_pc_lit. unfold BAD, LEN in *.
  symex DPSImg.psegsS clLEN_C 20%nat [true] [RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 0)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DOK" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
