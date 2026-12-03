(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenF3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's fast path, the leg after inflate_fast's call when the call left
   mode = TYPE (InflA_LenF2a has the other modes): LOAD as there, then state->back := -1 (frame 248 = S + 7148, behind
   its shadow check), back to the dispatch head. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(*     (         ,          's InflA_En2a method): symexF's access goals first by the rng fact of the address's own
   base, lia over that fact alone (the engine's path tries every rng fact with lia over the whole context). A shadow_of
   address is rewritten to P / 2 ^ 3 + c first (IbFp6a's form). When nothing fits, symexF_acc's own path runs as before. *)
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
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].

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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

Definition iafD3_C : cfg := CFG [] [] [] [pca_disp] [].

Section Post.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S PUT FK NX LEFT HAVE HOLD BITS MODE : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis HL : LFREGSA ZP S R.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hfk : 0 <= FK < 2 ^ 63.
  Hypothesis Hnx : 0 <= NX < 2 ^ 63.
  Hypothesis Hl : 0 <= LEFT < 2 ^ 31.
  Hypothesis Hhv : 0 <= HAVE < 2 ^ 31.
  Hypothesis Hh : 0 <= HOLD < 2 ^ 64.
  Hypothesis Hb : 0 <= BITS < 2 ^ 31.
  Hypothesis Hm : 0 <= MODE < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C312 : cell s6a_segs M (FA + 304) 8 (shadow_of (ZP + 32)).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8)).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C336 : cell s6a_segs M (FA + 328) 8 (shadow_of ZP).
  Hypothesis C320 : cell s6a_segs M (FA + 312) 8 (shadow_of (ZP + 8)).
  Hypothesis C328 : cell s6a_segs M (FA + 320) 8 (shadow_of (S + 96)).
  Hypothesis C384 : cell s6a_segs M (FA + 368) 8 (shadow_of (S + 104)).
  Hypothesis C392 : cell s6a_segs M (FA + 376) 8 (S + 104).
  (* gzio (HNE-2,        ): s10 holds bits' shadow pointer across the call (LFREGSA), so hold's address S + 80 is
     reloaded from frame 328 (+0x3064) *)
  Hypothesis C272 : cell s6a_segs M (FA + 264) 8 (S + 96).
  Hypothesis CZ24 : cell s6a_segs M (ZP + 24) 8 PUT.
  Hypothesis CZ0 : cell s6a_segs M ZP 8 NX.
  Hypothesis CZ32 : cell s6a_segs M (ZP + 32) 4 LEFT.
  Hypothesis CZ8 : cell s6a_segs M (ZP + 8) 4 HAVE.
  Hypothesis CS80 : cell s6a_segs M (S + 96) 8 HOLD.
  Hypothesis CS88 : cell s6a_segs M (S + 104) 4 BITS.
  Hypothesis CS8 : cell s6a_segs M (S + 8) 4 MODE.
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis WS : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis WF : forall x : word, (FA + 424 <= bv_unsigned x < FA + 432) \/ (FA + 496 <= bv_unsigned x < FA + 504) ->
                  M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (*     (         ): pre in three sentences (pre. pre_b. pre_c.; was one, over 2 s) *)
  Local Ltac pre :=
    let hide0 H := (let T := type of H in change (lhd T) in H) in hide0 DZF; hide0 DSF; hide0 DZS;
    destruct HL as (H22 & H21 & H27 & H26);
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 24) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh24;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 32) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh32;
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh0;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 8) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh8;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 96) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as Sh80;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 104) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as Sh88;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as ShS8.
  Local Ltac pre_b :=
    pose proof (shadow_of_range (ZP + 24) ltac:(first [clear - HZP HS; lia | lia])) as R24; pose proof (shadow_of_range (ZP + 32) ltac:(first [clear - HZP HS; lia | lia])) as R32;
    pose proof (shadow_of_range ZP ltac:(first [clear - HZP HS; lia | lia])) as R0; pose proof (shadow_of_range (ZP + 8) ltac:(first [clear - HZP HS; lia | lia])) as R8;
    pose proof (shadow_of_range (S + 96) ltac:(first [clear - HZP HS; lia | lia])) as R80; pose proof (shadow_of_range (S + 104) ltac:(first [clear - HZP HS; lia | lia])) as R88;
    pose proof (shadow_of_range (S + 8) ltac:(first [clear - HZP HS; lia | lia])) as RS8;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 7164) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as ShBk;
    pose proof (shadow_of_range (S + 7164) ltac:(first [clear - HZP HS; lia | lia])) as RBk; assert (BBk : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold SHB in R24, R32, R0, R8, R80, R88, RS8, RBk, H25;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 512 (S + 7164) AmS AmF ltac:(first [clear - HZP HS; lia | lia])) as ABkF;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 512 (ZP + 32) AmZ AmF ltac:(first [clear - HZP HS; lia | lia])) as A32F;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 512 ZP AmZ AmF ltac:(first [clear - HZP HS; lia | lia])) as A0F;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 512 (ZP + 8) AmZ AmF ltac:(first [clear - HZP HS; lia | lia])) as A8F;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 512 (S + 96) AmS AmF ltac:(first [clear - HZP HS; lia | lia])) as A80F;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 512 (S + 104) AmS AmF ltac:(first [clear - HZP HS; lia | lia])) as A88F;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 512 (S + 8) AmS AmF ltac:(first [clear - HZP HS; lia | lia])) as AS8F;
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide A32F; hide A0F; hide A8F; hide A80F; hide A88F; hide AS8F; hide ABkF.
  Local Ltac pre_c :=
    unfold iaf_mem2, iaf_A, pca_disp.

  (** TYPE after the call: back := -1, then the head *)
  Lemma iaf_post_t : MODE = TYPE ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iaf_A) M s6a_rom)
                  (mkst R' (zw pca_disp) (wbytes (iaf_mem2 M FA PUT NX) (zw (S + 7164)) (Z_to_le_bytes 4 (-1))) s6a_rom)
      /\ getr R' 29 = zw LEFT /\ getr R' 27 = zw HAVE /\ getr R' 20 = zw HOLD /\ getr R' 19 = zw BITS
      /\ getr R' 1 = zw (S + 8) /\ getr R' 30 = zw (shadow_of (S + 8)) /\ getr R' 28 = zw (S + 28)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56) /\ getr R' 10 = zw FK   (* r7: a0 reloaded from 432 *)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 19; 30; 27; 20; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
      (*            1.4: + a4 (+0x2f30 ld a4,328(s1), the shadow pointer of next_in) *)
  Proof using H9 HL H18 H25 HFA HZP HS Hp Hfk Hnx Hl Hhv Hh Hb Hm DZF DSF DZS AmF AmZ AmS ZZ ZS C312 C432 C424 C456
              C440 C472 C480 C336 C320 C328 C384 C392 C272 CZ24 CZ0 CZ32 CZ8 CS80 CS88 CS8 C248 WS WF Rf Rz Rs Rzsh Rsh.
    intros HmT. rewrite HmT in CS8. pre. pre_b. pre_c. symex_pc_lit.
    symF_open s6a_segs iafD3_C 80%nat [true; true; true; true; true; true; true; true; true]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 46%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (ELit 0); RVal (EVar 51%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 53%nat); RVal (ELit 0); RVal (EVar 54%nat); RVal (EVar 55%nat); RVal (ELit TYPE); RVal (EVar 56%nat); RVal (ELit 0)]
      (*            1.4: LFREGSA = s7 shadow_of (ZP + 24), s6 ZP + 24, s10 ZP + 8, s4 S + 96 (EVar 52); hold is
         read through s4 (+0x2f8c ld s4,0(s4)); frame 368 still gives shadow_of (S + 104) (EVar 36) *)
      [(9, EVar 32%nat); (23, EVar 33%nat); (22, EVar 34%nat); (26, EVar 35%nat); (20, EVar 52%nat);
       (18, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^48);
       (38%nat, 2^60); (39%nat, 2^63); (40%nat, 2^63); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^60);
       (44%nat, 2^60); (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^63); (49%nat, 2^31);
       (50%nat, 2^60); (51%nat, 2^31); (52%nat, 2^60); (53%nat, 2^64); (54%nat, 2^60); (55%nat, 2^31);
       (56%nat, 2^60)]
      NoRegions [FA; shadow_of (ZP + 24); ZP + 24; ZP + 8; shadow_of (S + 104); ZP; shadow_of (ZP + 32); PUT; FK; S + 8;
                 shadow_of (S + 8); S + 28; S + 108; S + 56; shadow_of ZP; shadow_of (ZP + 8); NX; LEFT;
                 shadow_of (S + 96); HAVE; S + 96; HOLD; S + 104; BITS; S + 7164]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2f08))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_cut_sok.
    (* sok: 19 conjuncts, sum 4.31 s u (round c5w); ranges of 3 from the last *)
    23: symF_go.
    22: symF_go.
    21: symF_go.
    20: symF_go.
    19: symF_go.
    18: symF_go.
    15-17: symF_go.
    12-14: symF_go.
    9-11: symF_go.
    6-8: symF_go.
    5: symF_go.
    4: symF_ob_fb.
    3: symF_cut_vb.
    (* vb: 50 conjuncts, sum 4.64 s u (round c5w); ranges of 7 from the last *)
    46-52: symF_go.
    39-45: symF_go.
    32-38: symF_go.
    25-31: symF_go.
    18-24: symF_go.
    11-17: symF_go.
    4-10: symF_go.
    3: symF_go.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 46 conjuncts, sum 6.90 s u (round c5w); ranges of 4 from the last *)
    43-46: symF_go.
    39-42: symF_go.
    35-38: symF_go.
    31-34: symF_go.
    27-30: symF_go.
    23-26: symF_go.
    19-22: symF_go.
    15-18: symF_go.
    11-14: symF_go.
    7-10: symF_go.
    3-6: symF_go.
    1-2: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was sh_rd / sh_sep / side: 8.0 s) *)
    11: (try sh_rd; try sh_sep; try side).
    10: (try sh_rd; try sh_sep; try side).
    9: (try sh_rd; try sh_sep; try side).
    8: (try sh_rd; try sh_sep; try side).
    7: (try sh_rd; try sh_sep; try side).
    6: (try sh_rd; try sh_sep; try side).
    5: (try sh_rd; try sh_sep; try side).
    4: (try sh_rd; try sh_sep; try side).
    3: (try sh_rd; try sh_sep; try side).
    2: (try sh_rd; try sh_sep; try side).
    1: (try sh_rd; try sh_sep; try side).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAFPOSTT" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IAFPOSTT" T end; fail]|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (30%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (31%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (7%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    fr_done Hfr.
  Qed.
End Post.
End FXG.
