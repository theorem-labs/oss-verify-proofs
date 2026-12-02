(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenS6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path, a link at here (the twin of                  's
   ls_link for inflate;             ): from here's decode point ials_B (+0x31d4) here.val / here.op read behind their
   shadow checks; 1 <= op <= 15: t4 = the mask of here.bits + here.op, the second-level entry at
   ((hold & mask) >> here.bits) + here.val (IbA_LenSym2p.ls_idx2) off a6 and its bits byte (shadow-checked), s5 = left
   (t5 saved). here.bits + here2.bits <= bits goes through +0x3320 (s3 = t0, s8 = t1, t3 = bits) to the second level's
   end ials_C2 (+0x332c); else a2 = s3 = t0, t3 = t5 = bits, s8 = t1 and the second loop's head ials_H2 (+0x3278). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.   (*                  , driver world: the      tree's J6BP text again (J6S/IbA_LenSym2_free is absent there) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS1a.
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
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.
Local Ltac idx2 := sums_small; rewrite ?ls_idx2_probe by lia; unfold ls_idx2 in *; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | rewrite ls_mask_reg by lia; reflexivity | idx2; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition ials_C2 : Z := (addr! (AddrA.f_inflate + 0x3270)).   (* the second level's end *)
Definition ials_H2 : Z := (addr! (AddrA.f_inflate + 0x31c8)).   (* the second loop's head *)
Definition ialsL_C : cfg := CFG [] [] [] [ials_C2; ials_H2] [].

Section Link.
  Variables (M : word -> option byte) (R : bvmap 5 word) (A n i hold bits np have left : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H11 : getr R 11 = zw (A + 4 * i).
  Hypothesis H17 : getr R 17 = zw (code_bits (tab i)).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H16 : getr R 16 = zw A.
  Hypothesis H5 : getr R 5 = zw np.
  Hypothesis H6 : getr R 6 = zw have.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hop : 1 <= code_op (tab i) <= 15.
  Hypothesis Hbo : code_bits (tab i) + code_op (tab i) <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : code_bits (tab i) <= bits < 64.
  Hypothesis Hix : ls_idx2 (tab i) hold < n.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  (** the link's second-level entry: to ials_C2 when it needs no byte, else ials_H2 *)
  Lemma ialink : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) <= bits
     else bits < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_B) M s6a_rom)
                 (mkst R' (zw (if hit then ials_C2 else ials_H2)) M s6a_rom)
      /\ getr R' 11 = zw (A + 4 * ls_idx2 (tab i) hold) /\ getr R' 13 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
      /\ getr R' 29 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 7 = zw (code_val (tab i))
      /\ getr R' 22 = zw left /\ getr R' 26 = zw np /\ getr R' 27 = zw have /\ getr R' 28 = zw bits
      /\ (hit = false -> getr R' 12 = zw np /\ getr R' 30 = zw bits)
      (*            1.4 (+0x3164 ..): left is saved in s6 (mv s6,t4), the mask is t4, val t2, next goes to s10 and
         have to s11, the bits copy to t3 (and t5 on the way to the second loop) *)
      /\ (forall q, reg_in q [7; 11; 12; 13; 22; 26; 27; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H11 H17 H26 H15 H16 H5 H6 H30 H25 HA HAn Hi Hop Hbo Hh Hb Hix Hnp Hhv Hl AmA ZA TAB RA RAsh.
    intros hit Ht.
    pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
    pose proof (ls_idx2_nonneg (tab i) hold) as I0.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
    unfold SHB in H25. unfold ials_B, ials_C2, ials_H2. symex_pc_lit.
    destruct hit.
    - symF_open s6a_segs ialsL_C 40%nat [true; true; false; true; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
        [(11, EVar 32%nat); (17, EVar 33%nat); (20, EVar 34%nat); (15, EVar 35%nat); (16, EVar 36%nat);
         (5, EVar 37%nat); (6, EVar 38%nat); (29, EVar 39%nat); (21, ELit 2147450880)]
        [(32%nat, 2^48); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^47); (37%nat, 2^48); (38%nat, 2^31);
         (39%nat, 2^31); (41%nat, 65536); (42%nat, 16); (43%nat, 256)]
        NoRegions [A + 4 * i; code_bits (tab i); hold; bits; A; np; have; left; 0; code_val (tab i);
                   code_op (tab i); code_bits (tab (ls_idx2 (tab i) hold))]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3124))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      (* acc: 6 conjuncts, sum 2.43 s u (round c6g); ranges of 1 from the last *)
      11: symF_go.
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      (*     (         ): the sweeps one sentence per goal, last first (was try idx2 / try sh_rd / try side / try (ls_side TAB) / try (idx2; symexF_acc) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 2.1 s) *)
      14: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      13: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      12: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      11: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      10: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      9: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      8: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      7: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      6: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      5: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      4: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      3: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      2: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      1: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALH" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (13%bv : reg)|]. split; [regv HR (29%bv : reg)|].
      split; [regv HR (7%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (26%bv : reg)|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (28%bv : reg)|].
      split; [intros E; discriminate E|]. fr_done Hfr.
    - symF_open s6a_segs ialsL_C 40%nat [true; true; false; true; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
        [(11, EVar 32%nat); (17, EVar 33%nat); (20, EVar 34%nat); (15, EVar 35%nat); (16, EVar 36%nat);
         (5, EVar 37%nat); (6, EVar 38%nat); (29, EVar 39%nat); (21, ELit 2147450880)]
        [(32%nat, 2^48); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^47); (37%nat, 2^48); (38%nat, 2^31);
         (39%nat, 2^31); (41%nat, 65536); (42%nat, 16); (43%nat, 256)]
        NoRegions [A + 4 * i; code_bits (tab i); hold; bits; A; np; have; left; 0; code_val (tab i);
                   code_op (tab i); code_bits (tab (ls_idx2 (tab i) hold))]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x3124))) M s6a_rom) R' HR Hfr Hms.
      6: symF_ob_acc.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      (*     (         ): the sweeps one sentence per goal, last first (was try idx2 / try sh_rd / try side / try (ls_side TAB) / try (idx2; symexF_acc) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 2.2 s) *)
      14: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      13: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      12: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      11: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      10: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      9: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      8: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      7: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      6: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      5: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      4: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      3: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      2: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      1: (try idx2; try sh_rd; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALM" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (13%bv : reg)|]. split; [regv HR (29%bv : reg)|].
      split; [regv HR (7%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (26%bv : reg)|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (28%bv : reg)|].
      split; [intros _; split; [regv HR (12%bv : reg) | regv HR (30%bv : reg)]|]. fr_done Hfr.
  Qed.
End Link.
End FXG.
