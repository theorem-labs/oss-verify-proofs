(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenS8a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path, the second level's end (the twin of
   J6BA/IbA_LenSym2c for inflate;             ): from ials_C2 (+0x332c; a1 = the second-level entry, a7 = last.bits,
   s3 = the input pointer, s5 = left, t3 = bits, a4 = the shadow of &back) here.val / here.op behind their shadow
   checks, t5 := left, t4 / t6 := S + 24 / S + 48 (frames 440 / 480), back's shadow checked, s5 := s3,
   hold >>= last.bits, a5 = bits - last.bits, back := last.bits (frame 248), t3 := S + 92 (frame 472); to the common
   tail ials_J (+0x3390), where InflA_LenS4a.iajoin drops here.bits (a3, kept from the loop). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS6a.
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
Local Ltac ls_side TAB :=
  rewrite ?Z.mod_small by lia;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Section End2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n j hold bits np left cb : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H11 : getr R 11 = zw (A + 4 * j).
  Hypothesis H17 : getr R 17 = zw cb.
  (*            1.4 (+0x3270 .. +0x32d0): np in s10, left saved in s6, the bits copy in t3; the end loads val into
     t2 and reloads t5 := 448 (shadow_of (S + 8)), t4 := s6 (left), t6 := 464 (S + 108), t3 := 456 (S + 28) *)
  Hypothesis H19 : getr R 26 = zw np.
  Hypothesis H21 : getr R 22 = zw left.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H28 : getr R 28 = zw bits.
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8)).
  Hypothesis H14 : getr R 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hj : 0 <= j < n.
  Hypothesis Hcb : 0 <= cb <= bits.
  Hypothesis Hcb15 : cb <= 15.
  Hypothesis Hb : bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Definition e2_mem : word -> option BvBase.byte := wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 cb).

  (** back := last.bits, hold >>= last.bits, a5 = bits - last.bits; t2 = val, a1 = op, s5 = next, t3 = S + 92 *)
  Lemma iaend2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_C2) M s6a_rom) (mkst R' (zw ials_J) e2_mem s6a_rom)
      /\ getr R' 7 = zw (code_val (tab j)) /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28)
      /\ getr R' 30 = zw (shadow_of (S + 8)) /\ getr R' 11 = zw (code_op (tab j)) /\ getr R' 26 = zw np
      /\ getr R' 20 = zw (hold / 2 ^ cb) /\ getr R' 15 = zw (bits - cb) /\ getr R' 31 = zw (S + 108)
      /\ (forall q, reg_in q [7; 11; 12; 15; 20; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H11 H17 H19 H21 H26 H28 C448 H14 H25 HFA HS HA HAn Hj Hcb Hcb15 Hb Hh Hnp Hl DSF AmF AmS AmA ZS ZA
              TAB C440 C480 C248 C472 W7148 Rf Rs Rsh RA RAsh.
    pose proof (code_val_range (tab j)). pose proof (code_op_range (tab j)).
    assert (B48 : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as RS8. unfold SHB in RS8.
    unfold SHB in H25.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ials_C2, ials_J, e2_mem. symex_pc_lit.
    symF_open s6a_segs ialsJ_C 30%nat [true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat); RVal (EVar 45%nat); RVal (ELit 0);
       RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (17, EVar 34%nat); (26, EVar 35%nat); (22, EVar 36%nat);
       (20, EVar 37%nat); (28, EVar 38%nat); (14, EAdd (EVar 39%nat) (ELit 2147450880)); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 16); (35%nat, 2^48); (36%nat, 2^31); (37%nat, 2^64); (38%nat, 64);
       (39%nat, 2^57); (40%nat, 65536); (41%nat, 2^48); (42%nat, 2^48); (43%nat, 256); (44%nat, 2^48);
       (45%nat, 2^48); (46%nat, 2^60)]
      NoRegions [FA; A + 4 * j; cb; np; left; hold; bits; (S + 7164) / 2 ^ 3; code_val (tab j); S + 28; S + 56;
                 code_op (tab j); S + 7164; S + 108; shadow_of (S + 8)]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3270))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    (* acc: 10 conjuncts, sum 1.77 s u (round c6i); ranges of 3 from the last *)
    13-15: symF_go.
    10-12: symF_go.
    7-9: symF_go.
    6: symF_go.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    (*     (         ): the sweeps one sentence per goal, last first (was try sh_rd / try sh_sep / try sh_sep1 / try side / try (ls_side TAB) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 1.8 s) *)
    9: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    8: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    7: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    6: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    5: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    4: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    3: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    2: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    1: (try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAE2" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (7%bv : reg)|]. split; [regv HR (29%bv : reg)|]. split; [regv HR (28%bv : reg)|].
    split; [regv HR (30%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (26%bv : reg)|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
    split; [symex_reg HR (15%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [regv HR (31%bv : reg)|].
    fr_done Hfr.
  Qed.
End End2.
End FXG.
