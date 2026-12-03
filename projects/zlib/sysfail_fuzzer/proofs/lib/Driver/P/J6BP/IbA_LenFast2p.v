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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p.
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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

 
Definition lf_A : Z := (addr! (AddrPS.f_inflateBack + 0x8dc)).
Definition isFast_C : cfg := CFG [] [] [] [AddrPS.f_inflate_fast] [].
Definition isDisp_C : cfg := CFG [] [] [] [pcb_disp] [].

 
Definition lf_mem1 (M : word -> option byte) (ZP S nx have PUT left hold bits : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have))
                                (zw (ZP + 24)) (Z_to_le_bytes 8 PUT)) (zw (ZP + 32)) (Z_to_le_bytes 4 left))
                 (zw (S + 96)) (Z_to_le_bytes 8 hold)) (zw (S + 104)) (Z_to_le_bytes 4 bits).

 
Lemma lf_pre_a : forall (M : word -> option byte) (R : bvmap 5 word) (FR have left PUT hold bits S ZP nx wsize whave : Z),
  getr R 2 = zw FR -> getr R 21 = zw have -> getr R 20 = zw left -> getr R 26 = zw PUT -> getr R 18 = zw hold ->
  getr R 22 = zw bits -> getr R 19 = zw S -> getr R 27 = zw ZP ->
  0 < FR < 2 ^ 63 -> 6 <= have < 2 ^ 31 -> 258 <= left < 2 ^ 31 -> 0 <= PUT < 2 ^ 63 -> 0 <= hold < 2 ^ 64 ->
  0 <= bits < 64 -> 0 < S < 2 ^ 63 -> 0 < ZP < 2 ^ 63 -> 0 <= nx < 2 ^ 63 -> 0 <= wsize < 2 ^ 31 ->
  0 <= whave < 2 ^ 31 -> wsize <= whave ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M (S + 72) 4 wsize -> cell DPSImg.psegsS M (S + 76) 4 whave ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm LEN)) M s6p_rom)
                (mkst R' (zw AddrPS.f_inflate_fast) (lf_mem1 M ZP S nx have PUT left hold bits) s6p_rom)
    /\ getr R' 1 = zw lf_A /\ getr R' 10 = zw ZP /\ getr R' 11 = zw wsize
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR have left PUT hold bits S ZP nx wsize whave H2 H20 H19 H27 H18 H21 H26 H9 HFR Hhv Hlf HPUT Hh Hb HS HZP
    Hnx Hws Hwh Hge Cnx Cws Cwh MZ MS.
  change (pcb_arm LEN) with (addr! (AddrPS.f_inflateBack + 0x8a4)). symex_pc_lit.
  symex DPSImg.psegsS isFast_C 40%nat [false; false]
    [RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (21, EVar 33%nat); (20, EVar 34%nat); (26, EVar 35%nat); (18, EVar 36%nat); (22, EVar 37%nat);
     (19, EVar 38%nat); (27, EVar 39%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 64); (38%nat, 2^63);
     (39%nat, 2^63); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
    NoRegions [FR; have; left; PUT; hold; bits; S; ZP; nx; wsize; whave] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x8a4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LFA" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

 
Lemma lf_pre_b : forall (M : word -> option byte) (R : bvmap 5 word) (FR have left PUT hold bits S ZP nx wsize whave : Z),
  getr R 2 = zw FR -> getr R 21 = zw have -> getr R 20 = zw left -> getr R 26 = zw PUT -> getr R 18 = zw hold ->
  getr R 22 = zw bits -> getr R 19 = zw S -> getr R 27 = zw ZP ->
  0 < FR < 2 ^ 63 -> 6 <= have < 2 ^ 31 -> 258 <= left < 2 ^ 31 -> 0 <= PUT < 2 ^ 63 -> 0 <= hold < 2 ^ 64 ->
  0 <= bits < 64 -> 0 < S < 2 ^ 63 -> 0 < ZP < 2 ^ 63 -> 0 <= nx < 2 ^ 63 -> 0 <= wsize < 2 ^ 31 ->
  0 <= whave < 2 ^ 31 -> whave < wsize -> left <= wsize ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M (S + 72) 4 wsize -> cell DPSImg.psegsS M (S + 76) 4 whave ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm LEN)) M s6p_rom)
                

                (mkst R' (zw AddrPS.f_inflate_fast) (lf_mem1 M ZP S nx have PUT left hold bits) s6p_rom)
    /\ getr R' 1 = zw lf_A /\ getr R' 10 = zw ZP /\ getr R' 11 = zw wsize
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR have left PUT hold bits S ZP nx wsize whave H2 H20 H19 H27 H18 H21 H26 H9 HFR Hhv Hlf HPUT Hh Hb HS HZP
    Hnx Hws Hwh Hlt Hlw Cnx Cws Cwh MZ MS.
  change (pcb_arm LEN) with (addr! (AddrPS.f_inflateBack + 0x8a4)). symex_pc_lit.
  symex DPSImg.psegsS isFast_C 40%nat [false; false]
    [RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (21, EVar 33%nat); (20, EVar 34%nat); (26, EVar 35%nat); (18, EVar 36%nat); (22, EVar 37%nat);
     (19, EVar 38%nat); (27, EVar 39%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 64); (38%nat, 2^63);
     (39%nat, 2^63); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
    NoRegions [FR; have; left; PUT; hold; bits; S; ZP; nx; wsize; whave] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x8a4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LFB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

 
Lemma lf_post : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP S nxp have PUT left hold bits md : Z),
  getr R 2 = zw FR -> getr R 27 = zw ZP -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> 0 < ZP < 2 ^ 63 -> 0 < S < 2 ^ 63 -> 0 <= nxp < 2 ^ 63 -> 0 <= have < 2 ^ 31 ->
  0 <= PUT < 2 ^ 63 -> 0 <= left < 2 ^ 31 -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 0 <= md < 2 ^ 31 ->
  (S + 108 <= FR + 128 \/ FR + 136 <= S + 8) ->
  cell DPSImg.psegsS M ZP 8 nxp -> cell DPSImg.psegsS M (ZP + 8) 4 have -> cell DPSImg.psegsS M (ZP + 24) 8 PUT ->
  cell DPSImg.psegsS M (ZP + 32) 4 left -> cell DPSImg.psegsS M (S + 96) 8 hold -> cell DPSImg.psegsS M (S + 104) 4 bits ->
  cell DPSImg.psegsS M (S + 8) 4 md ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw lf_A) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 nxp)) s6p_rom)
    /\ getr R' 18 = zw hold /\ getr R' 22 = zw bits /\ getr R' 21 = zw have /\ getr R' 26 = zw PUT
    /\ getr R' 20 = zw left /\ getr R' 10 = zw md
    /\ (forall q, reg_in q [10; 18; 20; 21; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP S nxp have PUT left hold bits md H2 H9 H26 HFR HZP HS Hnx Hhv HPUT Hlf Hh Hb Hmd DS
    C0 C8 C24 C32 C80 C88 Cmd MF.
  unfold lf_A, pcb_disp. symex_pc_lit.
  symex DPSImg.psegsS isDisp_C 40%nat (@nil bool)
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
     RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (27, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 2^31);
     (39%nat, 2^64); (40%nat, 64); (41%nat, 2^31)]
    NoRegions [FR; ZP; S; nxp; have; PUT; left; hold; bits; md] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x8dc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LFP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
