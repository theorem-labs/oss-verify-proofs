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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_En1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac divside :=
  lazymatch goal with
  | |- context [_ / 2 ^ 3] =>
      first [ Z.div_mod_to_equations; lia
            | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H;
                                                 Z.div_mod_to_equations; lia end
            | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
                let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2;
                Z.div_mod_to_equations; lia end ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].


Local Ltac rgv :=
  lazymatch goal with
  | |- context [shadow_of] =>
      unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; first [reflexivity | f_equal; lia]
  | |- context [szwrap] => f_equal; rewrite ?szwrap32_small by lia; lia
  | |- _ => first [ reflexivity | f_equal; lia | unfold BAD, TYPE; reflexivity ]
  end.
Local Ltac slot :=
  rewrite ?word_le_ZA;
  repeat (first [ apply cell_write_same_eqA; [lia | first [reflexivity | f_equal; lia | rewrite ?Z.mod_mod by lia; lia]
                                              | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia
                                                                           | cbn; lia] ]).


Local Ltac acc_own :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      first
        [ match goal with
          | H : rng RNG ?lo ?len |- _ =>
              first [ constr_eq E lo | lazymatch E with lo + _ => idtac end ];
              eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
          end
        | match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              lazymatch E with P / 2 ^ 3 + _ => idtac | (P + _) / 2 ^ 3 + _ => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n);
                [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
          end ]
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
          end
        | acc_own ].

 
Lemma mrd_cell1A : forall m a b, cell s6a_segs m a 1 b -> Mem.mrd s6a_segs m (Mem.wa a) = Some (Z_to_bv 8 b).
Proof.
  intros m a b H. unfold cell in H. change (Z_to_le_bytes 1 b) with [Z_to_bv 8 b] in H.
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. change (Mem.wa a) with (zw a).
  destruct (Mem.mrd s6a_segs m (zw a)) as [x|]; [|discriminate].
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. injection H as Hb. rewrite Hb. reflexivity.
Qed.

 
Lemma hbuf_u8ro : forall m A, 0 <= A -> A + 8 <= 2 ^ 64 ->
  cell s6a_segs m A 1 0xf1 -> cell s6a_segs m (A + 1) 1 0xf1 -> cell s6a_segs m (A + 2) 1 0xf1 ->
  cell s6a_segs m (A + 3) 1 0xf1 -> cell s6a_segs m (A + 4) 1 4 -> cell s6a_segs m (A + 5) 1 0xf3 ->
  cell s6a_segs m (A + 6) 1 0xf3 -> cell s6a_segs m (A + 7) 1 0xf3 ->
  Arr.u8ro s6a_segs m A ia_hbuf_sh.
Proof.
  intros m A HA HA8 C0 C1 C2 C3 C4 C5 C6 C7. unfold Arr.u8ro, Mem.bytes_at. split; [lia|]. split; [cbn; lia|].
  apply mrd_cell1A in C0, C1, C2, C3, C4, C5, C6, C7.
  intros i Hi. unfold ia_hbuf_sh in *. cbn [length map] in Hi.
  destruct i as [|i]; [cbn [Z.of_nat nth_error map]; rewrite Z.add_0_r; exact C0|].
  destruct i as [|i]; [exact C1|].
  destruct i as [|i]; [exact C2|].
  destruct i as [|i]; [exact C3|].
  destruct i as [|i]; [exact C4|].
  destruct i as [|i]; [exact C5|].
  destruct i as [|i]; [exact C6|].
  destruct i as [|i]; [exact C7|].
  lia.
Qed.

 
Definition en_T : Z := (addr! (AddrAS.f_inflate + 0x254)).

Section En2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF ZP S ZA ZF mode nout nin : Z).
  Variable RNG : footprint.
  Local Abbreviation SH := (shadow_of NF).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H23 : getr R 25 = zw NF.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 2 ^ 20 <= FA < 2 ^ 47.
  Hypothesis HNF : 2 ^ 20 <= NF /\ NF + 64 <= 2 ^ 47.
  Hypothesis HZP : 0 < ZP /\ ZP + 112 <= 2 ^ 47.
  Hypothesis HS : 0 < S /\ S + 7176 <= 2 ^ 47.
  Hypothesis HZA : 0 < ZA < 2 ^ 64.
  Hypothesis HZF : 0 < ZF < 2 ^ 64.
  Hypothesis Hmode : HEAD <= mode <= SYNC.
  Hypothesis Hnout : 0 < nout < 2 ^ 64.
  Hypothesis Hnin : 0 < nin < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 536 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 536 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DNF : NF + 64 <= FA \/ FA + 536 <= NF.
  Hypothesis DNZ : NF + 64 <= ZP \/ ZP + 112 <= NF.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis AmF : LayoutA.amem_rng FA 536.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C64 : cell s6a_segs M (ZP + 64) 8 ZA.
  Hypothesis C72 : cell s6a_segs M (ZP + 72) 8 ZF.
  Hypothesis C56 : cell s6a_segs M (ZP + 56) 8 S.
  Hypothesis CS0 : cell s6a_segs M S 8 ZP.
  Hypothesis CS8 : cell s6a_segs M (S + 8) 4 mode.
  Hypothesis C24 : cell s6a_segs M (ZP + 24) 8 nout.
  Hypothesis C0 : cell s6a_segs M ZP 8 nin.
  Hypothesis WF : forall x : word, FA <= bv_unsigned x < FA + 536 -> M x <> None.
  Hypothesis WN : forall x : word, NF <= bv_unsigned x < NF + 64 -> M x <> None.
  Hypothesis WNs : forall x : word, SH <= bv_unsigned x < SH + 8 -> M x <> None.
  Hypothesis Rf : rng RNG FA 536.
  Hypothesis Rn : rng RNG NF 64.
  Hypothesis Rns : rng RNG (NF / 2 ^ 3 + 2147450880) 8.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  

  Lemma ia_en2 :
    exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw en_H) M s6a_rom) (mkst R1 (zw en_T) M1 s6a_rom)
      /\ getr R1 24 = zw SH /\ getr R1 23 = zw (-2) /\ getr R1 5 = zw nout /\ getr R1 6 = zw (shadow_of ZP)
      /\ getr R1 7 = zw nin
      /\ getr R1 17 = zw (ZP + 8) /\ getr R1 15 = zw (ZP + 24) /\ getr R1 16 = zw (shadow_of (ZP + 24))
      /\ getr R1 14 = zw S /\ getr R1 1 = zw (S + 8) /\ getr R1 30 = zw (shadow_of (S + 8))
      /\ getr R1 11 = zw mode /\ getr R1 12 = zw BAD /\ getr R1 13 = zw TYPE
      /\ (forall q, reg_in q [1; 5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 23; 24; 30]%bv = false -> getr R1 q = getr R q)
      /\ agree_out [(FA + 472, 16); (FA + 528, 8); (NF, 24); (SH, 8)] M M1 /\ (forall x, M x <> None -> M1 x <> None)
      /\ cell s6a_segs M1 (FA + 528) 8 NF /\ cell s6a_segs M1 (FA + 472) 8 BAD
      

      /\ cell s6a_segs M1 NF 8 1102416563 /\ cell s6a_segs M1 (NF + 8) 8 AddrAS.a_inflate_3 /\ cell s6a_segs M1 (NF + 16) 8 AddrAS.f_inflate
      /\ Arr.u8ro s6a_segs M1 SH ia_hbuf_sh.
  Proof using H9 H23 H18 H25 HFA HNF HZP HS HZA HZF Hmode Hnout Hnin DZF DSF DZS DNF DNZ DNS AmF AmN AmZ AmS ZZ ZS
              C64 C72 C56 CS0 CS8 C24 C0 WF WN WNs Rf Rn Rns Rz Rs Rzsh Rsh.
    pose proof (shadow_of_range NF ltac:(lia)) as RN. unfold SHB in RN, H25.
    pose proof (LayoutA.shadow_apart_or NF 64 ZP 112 (NF + 56) AmN AmZ ltac:(lia)) as ANZ.
    pose proof (LayoutA.shadow_apart_or NF 64 S 7176 (NF + 56) AmN AmS ltac:(lia)) as ANS.
    unfold shadow_of, SHB in ANZ, ANS. rewrite Z.shiftr_div_pow2 in ANZ, ANS by lia.
    pose proof (LayoutA.shadow_apart_or NF 64 FA 536 NF AmN AmF ltac:(lia)) as ANF.
    pose proof (LayoutA.shadow_apart_or NF 64 NF 64 NF AmN AmN ltac:(lia)) as ANN.
    assert (ESH : SH = NF / 2 ^ 3 + 2147450880) by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold HEAD, SYNC in Hmode.
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide DNF; hide DNZ; hide DNS; hide ANZ; hide ANS; hide ANF; hide ANN.
    unfold en_H, en_T. symex_pc_lit.
    

    symF_open s6a_segs (CFG [] [] [] [(addr! (AddrAS.f_inflate + 0x254))] []) 120%nat
      [true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (25, EVar 33%nat); (18, EVar 34%nat); (21, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^47); (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^47);
       (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^64)]
      NoRegions [FA; NF; ZP; ZA; ZF; S; mode; nout; nin]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0xa8))) M s6a_rom) R1 HR Hfr Hms.
    6: symF_ob_acc.
     
    5: symF_cut_sok.
    21-29: symF_go.
    9-20: symF_go.
    5-8: symF_go.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
     
    1: symF_cut_sc.
    25-58: symF_go.
    1-24: symF_go.
    

    43: (try sh_rd; try sh_sep; try divside; try side).
    42: (try sh_rd; try sh_sep; try divside; try side).
    41: (try sh_rd; try sh_sep; try divside; try side).
    40: (try sh_rd; try sh_sep; try divside; try side).
    39: (try sh_rd; try sh_sep; try divside; try side).
    38: (try sh_rd; try sh_sep; try divside; try side).
    37: (try sh_rd; try sh_sep; try divside; try side).
    36: (try sh_rd; try sh_sep; try divside; try side).
    35: (try sh_rd; try sh_sep; try divside; try side).
    34: (try sh_rd; try sh_sep; try divside; try side).
    33: (try sh_rd; try sh_sep; try divside; try side).
    32: (try sh_rd; try sh_sep; try divside; try side).
    31: (try sh_rd; try sh_sep; try divside; try side).
    30: (try sh_rd; try sh_sep; try divside; try side).
    29: (try sh_rd; try sh_sep; try divside; try side).
    28: (try sh_rd; try sh_sep; try divside; try side).
    27: (try sh_rd; try sh_sep; try divside; try side).
    26: (try sh_rd; try sh_sep; try divside; try side).
    25: (try sh_rd; try sh_sep; try divside; try side).
    24: (try sh_rd; try sh_sep; try divside; try side).
    23: (try sh_rd; try sh_sep; try divside; try side).
    22: (try sh_rd; try sh_sep; try divside; try side).
    21: (try sh_rd; try sh_sep; try divside; try side).
    20: (try sh_rd; try sh_sep; try divside; try side).
    19: (try sh_rd; try sh_sep; try divside; try side).
    18: (try sh_rd; try sh_sep; try divside; try side).
    17: (try sh_rd; try sh_sep; try divside; try side).
    16: (try sh_rd; try sh_sep; try divside; try side).
    15: (try sh_rd; try sh_sep; try divside; try side).
    14: (try sh_rd; try sh_sep; try divside; try side).
    13: (try sh_rd; try sh_sep; try divside; try side).
    12: (try sh_rd; try sh_sep; try divside; try side).
    11: (try sh_rd; try sh_sep; try divside; try side).
    10: (try sh_rd; try sh_sep; try divside; try side).
    9: (try sh_rd; try sh_sep; try divside; try side).
    8: (try sh_rd; try sh_sep; try divside; try side).
    7: (try sh_rd; try sh_sep; try divside; try side).
    6: (try sh_rd; try sh_sep; try divside; try side).
    5: (try sh_rd; try sh_sep; try divside; try side).
    4: (try sh_rd; try sh_sep; try divside; try side).
    3: (try sh_rd; try sh_sep; try divside; try side).
    2: (try sh_rd; try sh_sep; try divside; try side).
    1: (try sh_rd; try sh_sep; try divside; try side).
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-EN2" G end.
    exists R1. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EN2" T end; fail]|].
    clear DZF DSF DZS DNZ DNS ANZ ANS. unfold lhd in DNF, ANF, ANN.
    unfold shadow_of, SHB in ANF, ANN. rewrite Z.shiftr_div_pow2 in ANF, ANN by lia.
    pose proof (LayoutA.shadow_apart_or NF 64 FA 536 (NF + 56) AmN AmF ltac:(lia)) as ANF7.
    pose proof (LayoutA.shadow_apart_or NF 64 NF 64 (NF + 56) AmN AmN ltac:(lia)) as ANN7.
    unfold shadow_of, SHB in ANF7, ANN7. rewrite Z.shiftr_div_pow2 in ANF7, ANN7 by lia.
    assert (Q8 : (NF + 56) / 2 ^ 3 = NF / 2 ^ 3 + 7) by (Z.div_mod_to_equations; lia).
    rewrite Q8 in ANF7, ANN7. clear Q8.
    split; [symex_reg HR (24%bv : reg) as A; rewrite A, ESH; rgv|].
    split; [symex_reg HR (23%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (5%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (6%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (7%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (30%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; rgv|].
    split; [fr_done Hfr|].
    rewrite ESH. clear HR Hfr Hinv Hms.
    clear C64 C72 C56 CS0 CS8 C24 C0 ZZ ZS WF WN WNs Rf Rn Rns Rz Rs Rzsh Rsh AmF AmN AmZ AmS HZA HZF Hnout Hnin.
    split.
    { rewrite ?word_le_ZA.
      repeat (apply agree_out_wbytes;
              [| lia
               | rewrite ?length_Z_to_le_bytes; cbn; lia
               | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]).
      apply agree_out_refl. }
    split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
    split; [slot|].
    split; [unfold BAD; slot|].
    split; [slot|].
    split; [slot|].
    split; [slot|].
    

    apply hbuf_u8ro.
    10: slot. 9: slot. 8: slot. 7: slot. 6: slot. 5: slot. 4: slot. 3: slot.
    2: (Z.div_mod_to_equations; lia).
    1: (Z.div_mod_to_equations; lia).
  Qed.
End En2.
End FXG.
