(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbA_DistSp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.



Local Ltac side_step :=
  first [ match goal with |- context [szwrap 32 ?x] => rewrite (szwrap32_small x) by lia end
        | match goal with |- context [szwrap 64 ?x] => rewrite (szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side_step_in H :=
  first [ match type of H with context [szwrap 32 ?x] => rewrite (szwrap32_small x) in H by lia end
        | match type of H with context [szwrap 64 ?x] => rewrite (szwrap64_small x) in H by lia end
        | match type of H with context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) in H by lia end
        | match type of H with context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) in H by lia end
        | match type of H with context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) in H by lia | rewrite (proj2 (Z.ltb_ge a b)) in H by lia] end
        | rewrite Z.sub_0_l in H
        | rewrite Z.sub_0_r in H
        | rewrite Z.land_m1_l in H
        | rewrite Z.land_0_l in H ].
 
Local Ltac regv HR r :=
  let Q := fresh "Q" in symex_reg HR r as Q; rewrite Q; f_equal; repeat side_step; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.

 
Definition dc_L : Z := (addr! (AddrPS.f_inflateBack + 0xe5c)).
Definition dc_OR : Z := (addr! (AddrPS.f_inflateBack + 0xe08)).
Definition dc_E : Z := (addr! (AddrPS.f_inflateBack + 0xe74)).
Definition dcL_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xe5c))] [].
Definition dcE_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xe74))] [].
Definition dcS_C' : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xdb0))] [].
Definition dcO_C : cfg := CFG [] [] [ELit AddrPS.f_ib_out] [AddrPS.f_ib_out] [].
Definition dcD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition dcLv_C : cfg := CFG [] [] [] [pcb_leave] [].



Definition dc_T : Z := (addr! (AddrPS.f_inflateBack + 0xdb4)).
Definition dcT_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xdb4))] [].

 
Lemma dc_enter : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP : Z),
  getr R 2 = zw FR -> getr R 27 = zw ZP -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < ZP < 2 ^ 63 ->
  (forall x : word, FR + 8 <= bv_unsigned x < FR + 16 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dist_M) M s6p_rom)
                (mkst R' (zw dc_T) (wbytes M (zw (FR + 8)) (Z_to_le_bytes 8 ZP)) s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R FR ZP H2 H27 HFR HFRa HZ WF.
  unfold dist_M, dc_T. symex_pc_lit.
  symex DPSImg.psegsS dcT_C 5%nat (@nil bool) (@nil (option expr)) [(2, EVar 32%nat); (27, EVar 33%nat)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; ZP] NoVals F0 F0' (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xdb0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCN" G end.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

 
Lemma dc_pathA : forall (M : word -> option byte) (R : bvmap 5 word) (S P ws off len left : Z),
  getr R 19 = zw S -> getr R 20 = zw left -> getr R 26 = zw P ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < P < 2 ^ 63 -> P + (ws - off) < 2 ^ 63 ->
  P + Z.min (left - (ws - off)) len < 2 ^ 63 ->
  0 <= ws < 2 ^ 31 -> 0 <= off <= ws -> 0 < left < 2 ^ 31 -> 0 < len < 2 ^ 31 -> ws - off < left ->
  cell DPSImg.psegsS M (S + 72) 4 ws -> cell DPSImg.psegsS M (S + 112) 4 off -> cell DPSImg.psegsS M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dc_T) M s6p_rom)
                (mkst R' (zw dc_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min (left - (ws - off)) len)))
                      s6p_rom)
    /\ getr R' 10 = zw (ws - off) /\ getr R' 11 = zw (Z.min (left - (ws - off)) len)
    /\ getr R' 12 = zw (P + Z.min (left - (ws - off)) len) /\ getr R' 27 = zw left
    /\ (forall q, reg_in q [10; 11; 12; 13; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S P ws off len left H26 H19 H27 HS HS2 HSa HP HPc HPe Hws Hoff Hl Hlen Hc0 Cws Coff Clen WS.
  unfold dc_T, dc_L. symex_pc_lit.
  destruct (Z_lt_le_dec (left - (ws - off)) len) as [Lt|Ge].
  - rewrite (Z.min_l (left - (ws - off)) len) in * by lia.
    symex DPSImg.psegsS dcL_C 40%nat [false; true; true] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (26, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xdb4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCA1" G end.
    repeat side_step_in Hms.
    exists R'. split; [first [exact Hms | rewrite Z.sub_diag; exact Hms]|].
    split; [regv HR (10%bv : reg)|].
    split; [regv HR (11%bv : reg)|].
    split; [regv HR (12%bv : reg)|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r (left - (ws - off)) len) in * by lia.
    symex DPSImg.psegsS dcL_C 40%nat [false; true; false] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (26, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xdb4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCA2" G end.
    repeat side_step_in Hms.
    exists R'. split; [first [exact Hms | rewrite Z.sub_diag; exact Hms]|].
    split; [regv HR (10%bv : reg)|].
    split; [regv HR (11%bv : reg)|].
    split; [regv HR (12%bv : reg)|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dc_pathB : forall (M : word -> option byte) (R : bvmap 5 word) (S P ws off len left : Z),
  getr R 19 = zw S -> getr R 20 = zw left -> getr R 26 = zw P ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < P < 2 ^ 63 -> off < P -> P + Z.min left len < 2 ^ 63 ->
  0 <= ws < 2 ^ 31 -> 0 < off <= ws -> 0 < left < 2 ^ 31 -> 0 < len < 2 ^ 31 -> left <= ws - off ->
  cell DPSImg.psegsS M (S + 72) 4 ws -> cell DPSImg.psegsS M (S + 112) 4 off -> cell DPSImg.psegsS M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dc_T) M s6p_rom)
                (mkst R' (zw dc_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min left len))) s6p_rom)
    /\ getr R' 10 = zw (- off) /\ getr R' 11 = zw (Z.min left len)
    /\ getr R' 12 = zw (P + Z.min left len) /\ getr R' 27 = zw left
    /\ (forall q, reg_in q [10; 11; 12; 13; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S P ws off len left H26 H19 H27 HS HS2 HSa HP HPo HPe Hws Hoff Hl Hlen Hc0 Cws Coff Clen WS.
  unfold dc_T, dc_L. symex_pc_lit.
  destruct (Z_lt_le_dec left len) as [Lt|Ge].
  - rewrite (Z.min_l left len) in * by lia.
    symex DPSImg.psegsS dcL_C 40%nat [false; false; false] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (26, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xdb4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCB1" G end.
    repeat side_step_in Hms.
    exists R'. split; [first [exact Hms | rewrite Z.sub_diag; exact Hms]|].
    split; [regv HR (10%bv : reg)|].
    split; [regv HR (11%bv : reg)|].
    split; [regv HR (12%bv : reg)|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r left len) in * by lia.
    symex DPSImg.psegsS dcL_C 40%nat [false; false; true] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(19, EVar 32%nat); (20, EVar 33%nat); (26, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31)]
      NoRegions [S; left; P; ws; off; len] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xdb4))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCB2" G end.
    repeat side_step_in Hms.
    exists R'. split; [first [exact Hms | rewrite Z.sub_diag; exact Hms]|].
    split; [regv HR (10%bv : reg)|].
    split; [regv HR (11%bv : reg)|].
    split; [regv HR (12%bv : reg)|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
