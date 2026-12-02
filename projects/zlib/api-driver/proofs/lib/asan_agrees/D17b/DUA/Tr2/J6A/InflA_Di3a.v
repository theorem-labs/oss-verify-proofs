(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Di3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the DIST arm, machine level, part 3: the
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   common tail +0x3730 (a7 = &back, a3 = the bits to drop, a4 = bits, a2 = here.op, t1 = here.val, s5 = next,
   s11 = &extra, ra = S + 8): back's shadow checked, t2 := ra, hold >>= a3, s3 = bits - a3, back += a3 (back's cell
   holds bku = back mod 2 ^ 32, lw sign-extends it); then
   - idtail_dx: op & 64 = 0: offset := val (frame 208, shadow-checked), extra := op & 15 (s11, shadow-checked),
     mode := DISTEXT (BAD - 6), on to DISTEXT's body +0x37a4 with a2 = extra;
   - idtail_bad: op & 64: strm->msg := "invalid distance code" (frame 224, shadow-checked; inflate.c's .str.15),
     next to frame 496, mode := BAD (+0x3b78), to the dispatch head. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_De1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di2a.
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
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition IA_MSG_DC : Z := AddrA.d_inflate____str__15.   (* .str.15, "invalid distance code";               STATEMENT edit (to           ): the 11-15 literal -> its AddrA name, same string in the r2 ELF (               ) *)
Definition idiX_C : cfg := CFG [] [] [] [ide_B] [].
Definition idiP_C : cfg := CFG [] [] [] [pca_disp] [].

Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP np hb bits hold op val bku : Z).
  Variable RNG : footprint.
  Hypothesis H17 : getr R 17 = zw (S + 7164).
  Hypothesis H13 : getr R 13 = zw hb.
  Hypothesis H14 : getr R 14 = zw bits.
  Hypothesis H12 : getr R 12 = zw op.
  Hypothesis H6 : getr R 6 = zw val.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H21 : getr R 26 = zw np.
  Hypothesis H1 : getr R 1 = zw (S + 8).   (*            1.4: ra = S + 8 stores mode; no mv t2,ra at 1.4 *)
  Hypothesis H27 : getr R 23 = zw (S + 116).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hb : 0 <= hb <= bits /\ bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hop : 0 <= op < 256.
  Hypothesis Hval : 0 <= val < 65536.
  Hypothesis Hnp : 0 <= np < 2 ^ 64.
  Hypothesis Hbk : 0 <= bku < 2 ^ 32.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis CBK : cell s6a_segs M (S + 7164) 4 bku.
  Hypothesis C208 : cell s6a_segs M (FA + 200) 8 (S + 112).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis WF : forall x : word, FA <= bv_unsigned x < FA + 512 -> M x <> None.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    assert (BB : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None)
      by (intros x Hx; apply WS; lia);
    assert (W96 : forall x : word, S + 112 <= bv_unsigned x < S + 116 -> M x <> None) by (intros x Hx; apply WS; lia);
    assert (W100 : forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) by (intros x Hx; apply WS; lia);
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) by (intros x Hx; apply WS; lia);
    assert (W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None)
      by (intros x Hx; apply WF; lia);
    assert (W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) by (intros x Hx; apply WZ; lia);
    clear WS WF WZ;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DZF; hide DZS;
    unfold idi_T; symex_pc_lit.

  Definition idtail_dx_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 (szwrap 32 bku + hb))) (zw (S + 112))
                           (Z_to_le_bytes 4 val))
                   (zw (S + 116)) (Z_to_le_bytes 4 (op mod 2 ^ 4)))
           (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -6)).

  (** op & 64 = 0: offset, extra, mode := DISTEXT, on to DISTEXT's body *)
  Lemma idtail_dx : Z.land op 64 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_T) M s6a_rom) (mkst R' (zw ide_B) idtail_dx_mem s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ hb) /\ getr R' 19 = zw (bits - hb) /\ getr R' 1 = zw (S + 8)
      /\ getr R' 12 = zw (op mod 2 ^ 4)
      /\ (forall q, reg_in q [1; 11; 12; 13; 14; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H17 H13 H14 H12 H6 H26 H21 H1 H27 H22 H9 H25 HFA HS HZ Hb Hh Hop Hval Hnp Hbk DSF DZF DZS AmF AmS AmZ
              ZS ZZ CBK C208 C224 C488 WS WF WZ Rf Rs Rsh Rz Rzsh.
    intros H64. pre. unfold ide_B, idtail_dx_mem.
    assert (U15 : 0 <= Z.land op 15 < 16)
      by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; change (2 ^ 4) with 16; apply Z.mod_pos_bound; lia).
    symF_open s6a_segs idiX_C 40%nat [false; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47%nat)]
      [(17, EVar 32%nat); (13, EVar 33%nat); (14, EVar 34%nat); (12, EVar 35%nat); (6, EVar 36%nat);
       (20, EVar 37%nat); (26, EVar 38%nat); (1, EVar 39%nat); (23, EVar 40%nat);
       (30, EAdd (EVar 41%nat) (ELit 2147450880)); (9, EVar 42%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 64); (34%nat, 64); (35%nat, 256); (36%nat, 65536); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^57); (42%nat, 2^59); (45%nat, 2^32); (46%nat, 2^48);
       (47%nat, 2^15)]
      NoRegions [S + 7164; hb; bits; op; val; hold; np; S + 8; S + 116; (S + 8) / 2 ^ 3; FA; 0; 0; bku; S + 112; BAD]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3670))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_cut_sok.
    (* sok: 13 conjuncts, sum 3.06 s u (round c6j); ranges of 2 from the last *)
    16-17: symF_go.
    14-15: symF_go.
    12-13: symF_go.
    10-11: symF_go.
    8-9: symF_go.
    6-7: symF_go.
    5: symF_go.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 21 conjuncts, sum 1.44 s u (round c6j); ranges of 10 from the last *)
    12-21: symF_go.
    2-11: symF_go.
    1: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was try sh_rd / try sh_sep / try sh_sep1 / try side / try (unfold BAD; lia) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 6.1 s) *)
    17: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    16: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    15: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    14: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    13: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    12: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    11: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    10: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    9: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    8: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    7: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    6: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    5: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    4: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    3: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    2: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    1: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDTX" G end.
    exists R'. split; [hms Hms|].
    split; [let Q := fresh "Q" in symex_reg HR (20%bv : reg) as Q; rewrite Q, zalu_srl_small by lia; reflexivity|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (1%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    fr_done Hfr.
  Qed.

  Definition idtail_bad_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 (szwrap 32 bku + hb))) (zw (FA + 496))
                           (Z_to_le_bytes 8 np))
                   (zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_DC))
           (zw (S + 8)) (Z_to_le_bytes 4 BAD).

  (** op & 64: invalid distance code, mode := BAD, to the dispatch head *)
  Lemma idtail_bad : Z.land op 64 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_T) M s6a_rom) (mkst R' (zw pca_disp) idtail_bad_mem s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ hb) /\ getr R' 19 = zw (bits - hb) /\ getr R' 1 = zw (S + 8)
      /\ (forall q, reg_in q [1; 11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H17 H13 H14 H12 H6 H26 H21 H1 H27 H22 H9 H25 HFA HS HZ Hb Hh Hop Hval Hnp Hbk DSF DZF DZS AmF AmS AmZ
              ZS ZZ CBK C208 C224 C488 WS WF WZ Rf Rs Rsh Rz Rzsh.
    intros H64. pre. unfold pca_disp, idtail_bad_mem, IA_MSG_DC.
    pose proof (Z.land_nonneg op 64) as L64.
    symF_open s6a_segs idiP_C 40%nat [false; true; true; true]
      [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47%nat)]
      [(17, EVar 32%nat); (13, EVar 33%nat); (14, EVar 34%nat); (12, EVar 35%nat); (6, EVar 36%nat);
       (20, EVar 37%nat); (26, EVar 38%nat); (1, EVar 39%nat); (23, EVar 40%nat);
       (30, EAdd (EVar 41%nat) (ELit 2147450880)); (9, EVar 42%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 64); (34%nat, 64); (35%nat, 256); (36%nat, 65536); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^57); (42%nat, 2^59); (45%nat, 2^32); (46%nat, 2^48);
       (47%nat, 2^15)]
      NoRegions [S + 7164; hb; bits; op; val; hold; np; S + 8; S + 116; (S + 8) / 2 ^ 3; FA; 0; 0; bku; ZP + 48; BAD]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3670))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_cut_sok.
    (* sok: 11 conjuncts, sum 2.03 s u (round c6j); ranges of 3 from the last *)
    13-15: symF_go.
    10-12: symF_go.
    7-9: symF_go.
    5-6: symF_go.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    (*     (         ): the sweeps one sentence per goal, last first (was try sh_rd / try sh_sep / try sh_sep1 / try side / try (unfold BAD; lia) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 4.4 s) *)
    12: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    11: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    10: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    9: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    8: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    7: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    6: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    5: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    4: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    3: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    2: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    1: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDTB" G end.
    exists R'. split; [hms Hms|].
    split; [let Q := fresh "Q" in symex_reg HR (20%bv : reg) as Q; rewrite Q, zalu_srl_small by lia; reflexivity|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (1%bv : reg)|].
    fr_done Hfr.
  Qed.
End Tail.
End FXG.
