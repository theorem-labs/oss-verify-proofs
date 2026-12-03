(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenF1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's fast path, the leg before inflate_fast's call (the twin of
   J6BA/IbA_LenFast2a.lf_pre_a for inflate;             ). From LEN's arm +0x2f10 with have >= 6 and left >= 258:
   RESTORE, each store behind its shadow check (the field addresses and their shadow bytes come from the frame):
   strm->next_out := put (frame 448), avail_out := left, next_in := next, avail_in := have, state->hold, state->bits;
   then a0 = strm, a1 = out (frame 376), ra = the return +0x2fc0. The leg after the call reads its addresses from the
   callee-saved s6 = shadow_of (ZP + 24), s5 = ZP + 24, s11 = ZP + 8 and s10 = S + 80 (LFREGSA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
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

(* inflate_fast's return in LEN *)
Definition iaf_A : Z := (addr! (AddrA.f_inflate + 0x2f08)).
Definition iafF_C : cfg := CFG [] [] [] [AddrA.f_inflate_fast] [].

(* the registers the leg after the call reads, set by the leg before it (callee-saved across inflate_fast).
   gzio (HNE-2,        ): s10 keeps bits' shadow pointer (+0x2fc4 `ld s10, 360(s1)`; after the call +0x3060 checks it,
   then +0x3064 / +0x3068 reload S + 80 from frame 328 for hold); the dsl kept s10 = S + 80 (`addi s10, a0, 0`). *)
(*                      , zlib 1.4 (minigzip-ASan, inflate + 0x2e54 .. 0x2f04): the leg before the call leaves
   s7 = shadow_of (ZP + 24) (ld s7, 360), s6 = ZP + 24 (ld s6, 272), s10 = ZP + 8 (ld s10, 280) and s4 = S + 96
   (ld a0, 264 ; mv s4, a0); the leg after the call reloads shadow_of (S + 104) from the frame (ld t5, 448). *)
Definition LFREGSA (ZP S : Z) (R : bvmap 5 word) : Prop :=
  getr R 23 = zw (shadow_of (ZP + 24)) /\ getr R 22 = zw (ZP + 24) /\ getr R 26 = zw (ZP + 8)
  /\ getr R 20 = zw (S + 96).

Section Pre.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S have hold bits left PUT nx out : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hhv : 6 <= have < 2 ^ 31.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 8.   (*            1.4: the fast path also needs bits < 8 (+0x2e64 li a1,7 ; bltu a1,s3) *)
  Hypothesis Hl : 258 <= left < 2 ^ 31.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Ho : 0 <= out < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24)).
  Hypothesis C280 : cell s6a_segs M (FA + 272) 8 (ZP + 24).
  Hypothesis C288 : cell s6a_segs M (FA + 280) 8 (ZP + 8).
  Hypothesis C448 : cell s6a_segs M (FA + 424) 8 PUT.
  Hypothesis C312 : cell s6a_segs M (FA + 304) 8 (shadow_of (ZP + 32)).
  Hypothesis C336 : cell s6a_segs M (FA + 328) 8 (shadow_of ZP).
  Hypothesis C320 : cell s6a_segs M (FA + 312) 8 (shadow_of (ZP + 8)).
  Hypothesis C328 : cell s6a_segs M (FA + 320) 8 (shadow_of (S + 96)).
  Hypothesis C272 : cell s6a_segs M (FA + 264) 8 (S + 96).
  Hypothesis C384 : cell s6a_segs M (FA + 368) 8 (shadow_of (S + 104)).
  Hypothesis C392 : cell s6a_segs M (FA + 376) 8 (S + 104).
  Hypothesis C376 : cell s6a_segs M (FA + 432) 8 out.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (*     (         ): pre in three sentences (pre. pre_b. pre_c.; was one, over 2 s) *)
  Local Ltac pre :=
    let hide0 H := (let T := type of H in change (lhd T) in H) in hide0 DZF; hide0 DSF; hide0 DZS;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 24) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh24;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 32) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh32;
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh0;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 8) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh8;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 96) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as Sh80;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 104) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as Sh88.
  Local Ltac pre_b :=
    pose proof (shadow_of_range (ZP + 24) ltac:(first [clear - HZP HS; lia | lia])) as R24; pose proof (shadow_of_range (ZP + 32) ltac:(first [clear - HZP HS; lia | lia])) as R32;
    pose proof (shadow_of_range ZP ltac:(first [clear - HZP HS; lia | lia])) as R0; pose proof (shadow_of_range (ZP + 8) ltac:(first [clear - HZP HS; lia | lia])) as R8;
    pose proof (shadow_of_range (S + 96) ltac:(first [clear - HZP HS; lia | lia])) as R80; pose proof (shadow_of_range (S + 104) ltac:(first [clear - HZP HS; lia | lia])) as R88;
    unfold SHB in R24, R32, R0, R8, R80, R88, H25;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(first [clear - HZP HS; lia | lia])) as A32Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(first [clear - HZP HS; lia | lia])) as A0Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(first [clear - HZP HS; lia | lia])) as A8Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(first [clear - HZP HS; lia | lia])) as A80Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(first [clear - HZP HS; lia | lia])) as A88Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(first [clear - HZP HS; lia | lia])) as A88S;
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide A32Z; hide A0Z; hide A8Z; hide A80Z; hide A88Z; hide A88S.
  Local Ltac pre_c :=
    unfold pca_arm; cbn [Z.eqb Pos.eqb HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED
                         COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN]; unfold lf_mem1, iaf_A.

  (** have >= 6, left >= 258: RESTORE, then the call *)
  Lemma iaf_pre :
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom)
                  (mkst R' (zw AddrA.f_inflate_fast) (lf_mem1 M ZP S nx have PUT left hold bits) s6a_rom)
      /\ getr R' 1 = zw iaf_A /\ getr R' 10 = zw ZP /\ getr R' 11 = zw out /\ LFREGSA ZP S R'
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 20; 22; 23; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H24 H30 H21 H26 H19 H18 H25 HFA HZP HS Hhv Hh Hb Hl Hp Hnx Ho DZF DSF DZS AmF AmZ AmS ZZ ZS
              C368 C280 C288 C448 C312 C336 C320 C328 C272 C384 C392 C376 WZ WS Rf Rz Rs Rzsh Rsh.
    pre. pre_b. pre_c. symex_pc_lit.
    (*            1.4: the third test (bits <= 7) is a new branch; s10 := ZP + 8 is read after the avail_in check *)
    symF_open s6a_segs iafF_C 60%nat [false; false; false; true; true; true; true; true; true]
      [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 43%nat);
       RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 41%nat);
       RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (ELit 0); RVal (EVar 49%nat);
       RVal (EVar 50%nat)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (29, EVar 34%nat); (26, EVar 35%nat); (20, EVar 36%nat);
       (19, EVar 37%nat); (18, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 64);
       (38%nat, 2^48); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^60); (42%nat, 2^63); (43%nat, 2^60);
       (44%nat, 2^60); (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60); (49%nat, 2^60);
       (50%nat, 2^31)]
      NoRegions [FA; have; left; nx; hold; bits; ZP; shadow_of (ZP + 24); ZP + 24; ZP + 8; PUT; shadow_of (ZP + 32);
                 shadow_of ZP; shadow_of (ZP + 8); shadow_of (S + 96); S + 96; shadow_of (S + 104); S + 104; out]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2e54))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_cut_sok.
    (* sok: 18 conjuncts, sum 3.26 s u (round c5v); ranges of 5 from the last *)
    22: symF_go.
    21: symF_go.
    20: symF_go.
    19: symF_go.
    18: symF_go.
    13-17: symF_go.
    8-12: symF_go.
    5-7: symF_go.
    4: symF_ob_fb.
    3: symF_cut_vb.
    (* vb: 38 conjuncts, sum 2.07 s u (round c5v); ranges of 18 from the last *)
    23-40: symF_go.
    5-22: symF_go.
    3-4: symF_go.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 44 conjuncts, sum 4.65 s u (round c5v); ranges of 9 from the last *)
    36-44: symF_go.
    27-35: symF_go.
    18-26: symF_go.
    9-17: symF_go.
    1-8: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was sh_rd / sh_sep / side: 6.7 s) *)
    18: (try sh_rd; try sh_sep; try side).
    17: (try sh_rd; try sh_sep; try side).
    16: (try sh_rd; try sh_sep; try side).
    15: (try sh_rd; try sh_sep; try side).
    14: (try sh_rd; try sh_sep; try side).
    13: (try sh_rd; try sh_sep; try side).
    12: (try sh_rd; try sh_sep; try side).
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
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAFPRE" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IAFPRE" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split.
    { unfold LFREGSA.
      split; [symex_reg HR (23%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
      symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity. }
    fr_done Hfr.
  Qed.
End Pre.
End FXG.
