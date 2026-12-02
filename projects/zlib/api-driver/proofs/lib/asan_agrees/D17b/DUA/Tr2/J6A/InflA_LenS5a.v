(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenS5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path, the op dispatch ials_E (+0x33cc; a1 = here.op,
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   ra = S + 8, s5 = the input pointer, a4 = the shadow of &back) to the arm's four ends (            ):
   - iaex_lit: op = 0: next to frame 496, mode := LIT behind mode's shadow check (t2 = ra), to the dispatch head;
   - iaex_type: op & 32: back := -1 behind back's shadow check, next to frame 496, mode := TYPE (through +0x2dc0);
   - iaex_bad: op & 64: msg := "invalid literal/length code" behind msg's shadow check (frame 224 = &strm->msg),
     next to frame 496, mode := BAD;
   - iaex_lenext / iaex_lenext0: else extra := op & 15 behind extra's shadow check (frame 200 = &extra), mode := LENEXT,
     t0 := &back (frame 248); to LENEXT's NEEDBITS (+0x604) when extra <> 0, else to LENEXT's tail (+0x3428).
   Frame 488 holds BAD; LIT, LENEXT and TYPE are BAD - 4, BAD - 8 and BAD - 18. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS4a.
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

Definition IA_MSG_LL : Z := AddrA.d_inflate____str__14.   (* .str.14, "invalid literal/length code";               STATEMENT edit (to           ): the 11-15 literal -> its AddrA name, same string in the r2 ELF (               ) *)
Definition ials_X : Z := (addr! (AddrA.f_inflate + 0x608)).    (* LENEXT's NEEDBITS *)
Definition ials_X0 : Z := (addr! (AddrA.f_inflate + 0x3364)).  (* LENEXT's tail, extra = 0 *)
Definition iaD_C : cfg := CFG [] [] [] [pca_disp] [].
Definition iaX_C : cfg := CFG [] [] [] [ials_X] [].
Definition iaX0_C : cfg := CFG [] [] [] [ials_X0] [].

Section Exit.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP np op : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H11 : getr R 11 = zw op.
  (*            1.4 (+0x330c ..): ra = S + 8 stores mode; t2 := frame 480 = S + 56 on every exit (1.3.1: t2 := ra);
     s7 = &extra since the slow entry (1.3.1 reloaded it from frame 208 here) *)
  Hypothesis H1 : getr R 1 = zw (S + 8).
  Hypothesis H23 : getr R 23 = zw (S + 116).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis H21 : getr R 26 = zw np.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H14 : getr R 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hop : 0 <= op < 256.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis C200 : cell s6a_segs M (FA + 216) 8 (S + 116).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis W100 : forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None.
  Hypothesis W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B48 : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold SHB in H25;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DZF; hide DZS.
  Definition lit_mem : word -> option BvBase.byte :=
    wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 np)) (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -4)).
  Definition type_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 np)) (zw (S + 7164)) (Z_to_le_bytes 4 (-1)))
           (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -18)).
  Definition bad_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 np)) (zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_LL))
           (zw (S + 8)) (Z_to_le_bytes 4 BAD).
  Definition lenext_mem : word -> option BvBase.byte :=
    wbytes (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -8)).

  (** op = 0: mode := LIT *)
  Lemma iaex_lit : op = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_E) M s6a_rom) (mkst R' (zw pca_disp) lit_mem s6a_rom)
      /\ getr R' 7 = zw (S + 56) /\ (forall q, reg_in q [7; 11]%bv = false -> getr R' q = getr R q).
  Proof using H9 H11 H1 H23 C480 H21 H22 H14 H25 HFA HS HZ Hnp Hop DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
              W496 W8 W7148 W100 W48 Rf Rs Rsh Rz Rzsh.
    intros E0. pre. unfold ials_E, pca_disp, lit_mem. symex_pc_lit.
    symF_open s6a_segs iaD_C 20%nat [true; false]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (1, EVar 34%nat); (26, EVar 35%nat);
       (30, EAdd (EVar 36%nat) (ELit 2147450880)); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^15);
       (38%nat, 2^48)]
      NoRegions [FA; op; S + 8; np; (S + 8) / 2 ^ 3; BAD; S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x330c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS5A-1" n.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (rewrite <- Z.land_ones by lia; change (Z.ones 4) with 15; assumption).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXL" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (7%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** op <> 0, op & 32: back := -1, mode := TYPE *)
  Lemma iaex_type : op <> 0 -> Z.land op 32 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_E) M s6a_rom) (mkst R' (zw pca_disp) type_mem s6a_rom)
      /\ getr R' 7 = zw (S + 56) /\ (forall q, reg_in q [7; 11; 12]%bv = false -> getr R' q = getr R q).
  Proof using H9 H11 H1 H23 C480 H21 H22 H14 H25 HFA HS HZ Hnp Hop DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
              W496 W8 W7148 W100 W48 Rf Rs Rsh Rz Rzsh.
    intros N0 N32. pre. unfold ials_E, pca_disp, type_mem. symex_pc_lit.
    symF_open s6a_segs iaD_C 30%nat [false; true; false; true]
      [RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (1, EVar 34%nat); (26, EVar 35%nat);
       (30, EAdd (EVar 36%nat) (ELit 2147450880)); (14, EAdd (EVar 37%nat) (ELit 2147450880));
       (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^57);
       (38%nat, 2^48); (39%nat, 2^15); (40%nat, 2^48)]
      NoRegions [FA; op; S + 8; np; (S + 8) / 2 ^ 3; (S + 7164) / 2 ^ 3; S + 7164; BAD; S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x330c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS5A-2" n.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (rewrite <- Z.land_ones by lia; change (Z.ones 4) with 15; assumption).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXT" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (7%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** op <> 0, no 32, op & 64: msg := "invalid literal/length code", mode := BAD *)
  Lemma iaex_bad : op <> 0 -> Z.land op 32 = 0 -> Z.land op 64 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_E) M s6a_rom) (mkst R' (zw pca_disp) bad_mem s6a_rom)
      /\ getr R' 7 = zw (S + 56) /\ (forall q, reg_in q [7; 11; 12]%bv = false -> getr R' q = getr R q).
  Proof using H9 H11 H1 H23 C480 H21 H22 H14 H25 HFA HS HZ Hnp Hop DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
              W496 W8 W7148 W100 W48 Rf Rs Rsh Rz Rzsh.
    intros N0 Z32 N64. pre. unfold ials_E, pca_disp, bad_mem, IA_MSG_LL. symex_pc_lit.
    symF_open s6a_segs iaD_C 30%nat [false; false; true; true; false]
      [RVal (EVar 39%nat); RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (1, EVar 34%nat); (26, EVar 35%nat);
       (30, EAdd (EVar 36%nat) (ELit 2147450880)); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^48);
       (38%nat, 2^15); (39%nat, 2^48)]
      NoRegions [FA; op; S + 8; np; (S + 8) / 2 ^ 3; ZP + 48; BAD; S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x330c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS5A-3" n.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (rewrite <- Z.land_ones by lia; change (Z.ones 4) with 15; assumption).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXB" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (7%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** else: extra := op & 15, mode := LENEXT, t0 := &back; extra <> 0: to LENEXT's NEEDBITS *)
  Lemma iaex_lenext : op <> 0 -> Z.land op 32 = 0 -> Z.land op 64 = 0 -> Z.land op 15 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_E) M s6a_rom) (mkst R' (zw ials_X) lenext_mem s6a_rom)
      /\ getr R' 7 = zw (S + 56) /\ getr R' 13 = zw (Z.land op 15) /\ getr R' 5 = zw (S + 7164)
      /\ (forall q, reg_in q [5; 7; 11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof using H9 H11 H1 H23 C480 H21 H22 H14 H25 HFA HS HZ Hnp Hop DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
              W496 W8 W7148 W100 W48 Rf Rs Rsh Rz Rzsh.
    intros N0 Z32 Z64 N15. pre. unfold ials_E, ials_X, lenext_mem. symex_pc_lit.
    symF_open s6a_segs iaX_C 30%nat [false; false; false; true; true; false]
      [RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (1, EVar 34%nat); (26, EVar 35%nat);
       (30, EAdd (EVar 36%nat) (ELit 2147450880)); (23, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^48);
       (38%nat, 2^15); (39%nat, 2^48); (40%nat, 2^48)]
      NoRegions [FA; op; S + 8; np; (S + 8) / 2 ^ 3; S + 116; BAD; S + 7164; S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x330c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS5A-4" n.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (rewrite <- Z.land_ones by lia; change (Z.ones 4) with 15; assumption).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXX" G end.
    assert (L15 : op mod 2 ^ 4 = Z.land op 15) by (rewrite <- Z.land_ones by lia; reflexivity).
    rewrite L15 in Hms. exists R'. split; [hms Hms|].
    split; [regv HR (7%bv : reg)|]. split; [symex_reg HR (13%bv : reg) as Q; rewrite Q, ?L15; reflexivity|]. split; [regv HR (5%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** extra = 0: to LENEXT's tail *)
  Lemma iaex_lenext0 : op <> 0 -> Z.land op 32 = 0 -> Z.land op 64 = 0 -> Z.land op 15 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_E) M s6a_rom) (mkst R' (zw ials_X0) lenext_mem s6a_rom)
      /\ getr R' 7 = zw (S + 56) /\ getr R' 13 = zw 0 /\ getr R' 5 = zw (S + 7164)
      /\ (forall q, reg_in q [5; 7; 11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof using H9 H11 H1 H23 C480 H21 H22 H14 H25 HFA HS HZ Hnp Hop DSF DZF DZS AmF AmS AmZ ZS ZZ C488 C248 C200 C224
              W496 W8 W7148 W100 W48 Rf Rs Rsh Rz Rzsh.
    intros N0 Z32 Z64 Z15. pre. unfold ials_E, ials_X0, lenext_mem. symex_pc_lit.
    symF_open s6a_segs iaX0_C 30%nat [false; false; false; true; true; true]
      [RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (1, EVar 34%nat); (26, EVar 35%nat);
       (30, EAdd (EVar 36%nat) (ELit 2147450880)); (23, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^48);
       (38%nat, 2^15); (39%nat, 2^48); (40%nat, 2^48)]
      NoRegions [FA; op; S + 8; np; (S + 8) / 2 ^ 3; S + 116; BAD; S + 7164; S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x330c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS5A-5" n.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (rewrite <- Z.land_ones by lia; change (Z.ones 4) with 15; assumption).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAX0" G end.
    assert (L15 : op mod 2 ^ 4 = Z.land op 15) by (rewrite <- Z.land_ones by lia; reflexivity).
    rewrite L15 in Hms. exists R'. split; [hms Hms|].
    split; [regv HR (7%bv : reg)|]. split; [symex_reg HR (13%bv : reg) as Q; rewrite Q, ?L15, Z15; reflexivity|].
    split; [regv HR (5%bv : reg)|].
    fr_done Hfr.
  Qed.
End Exit.
End FXG.
