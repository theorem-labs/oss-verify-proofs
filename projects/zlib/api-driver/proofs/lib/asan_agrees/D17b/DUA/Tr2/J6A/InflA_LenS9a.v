(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenS9a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path, the two pull loops' dry exits to inf_leave
   (            ). Both loops count in copies, so the fix-ups rebuild the C locals from the values at the loop's
   entry, all of the input being consumed:
   - iadry1: from +0x49c8 (the first loop; s8 = have, s3 = bits, s5 = the input pointer, all as at the arm's entry):
     s3 += 8 * have, s5 += have, s8 := 0, s11 := ret (frame 296), t2 := ra; &next_out's shadow checked (frame 368);
     to pca_leave (+0x4c04);
   - iadry2: from +0x4a84 (the second loop; t1 = have, a5 = bits, t0 = the input pointer at the link's entry, s5 =
     left): s3 = a5 + 8 * t1, s5 := t0 + t1, t5 := left, s11 := ret, t4 := S + 24 (frame 440), t2 := ra; the same
     check, to pca_leave. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS7a.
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
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition ials_D1 : Z := (addr! (AddrA.f_inflate + 0x48d4)).   (* the first loop's dry fix-up *)
Definition iaL_C : cfg := CFG [] [] [] [pca_leave] [].

Section Dry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP h0 b0 np0 left retu : Z).
  Variable RNG : footprint.
  (*            1.4: ra keeps S + 8 (1.3.1 rebuilt t2 := ra here). The first-level fix-up at +0x48d4 is DIST
     (it rebuilds s3 / s10 / s11 and loads s7 := ret); LEN has its own at +0x4948, which also reloads
     t3 := 456 (S + 28) since the LEN loop counted bits in t3 (iadry1L). The second-level fix-ups join at +0x49e0,
     which reloads s7 := ret, t5 := 448 (shadow_of (S + 8)), t4 := s6 (left) and t3 := 456. *)
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H1 : getr R 1 = zw (S + 8).
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8)).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hh0 : 0 <= h0 < 2 ^ 31.
  Hypothesis Hb0 : 0 <= b0 <= 64.
  Hypothesis Hnp : 0 <= np0 <= 2 ^ 47.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24)).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C368' : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- shadow_of_div; exact C368).

  (** the first loop's fix-up *)
  Lemma iadry1 :
    getr R 27 = zw h0 -> getr R 19 = zw b0 -> getr R 26 = zw np0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_D1) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (b0 + 8 * h0) /\ getr R' 26 = zw (np0 + h0) /\ getr R' 27 = zw 0
      /\ getr R' 23 = zw retu /\ getr R' 1 = zw (S + 8)
      /\ (forall q, reg_in q [1; 11; 19; 26; 27; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H1 HFA HS HZ Hh0 Hb0 Hnp Hl Hret AmF AmZ ZZ C296 C368 C440 Rf Rz Rzsh.
    intros H24 H19 H21. pre. unfold ials_D1, pca_leave. symex_pc_lit.
    symF_open s6a_segs iaL_C 20%nat [true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (27, EVar 34%nat); (19, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 65); (36%nat, 2^48); (37%nat, 2^64); (38%nat, 2^60)]
      NoRegions [FA; S + 8; h0; b0; np0; retu; (ZP + 24) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x48d4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS9A-1" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAD1" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    split; [regv HR (23%bv : reg)|]. split; [regv HR (1%bv : reg)|].
    fr_done Hfr.
  Qed.

  (**            1.4: the first LEN loop has its own fix-up (+0x4948), with t3 := frame 456 = S + 28 *)
  Definition ials_D1L : Z := (addr! (AddrA.f_inflate + 0x4948)).
  Lemma iadry1L :
    getr R 27 = zw h0 -> getr R 19 = zw b0 -> getr R 26 = zw np0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_D1L) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (b0 + 8 * h0) /\ getr R' 26 = zw (np0 + h0) /\ getr R' 27 = zw 0
      /\ getr R' 23 = zw retu /\ getr R' 1 = zw (S + 8) /\ getr R' 28 = zw (S + 28)
      /\ (forall q, reg_in q [1; 11; 19; 26; 27; 23; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H1 HFA HS HZ Hh0 Hb0 Hnp Hl Hret AmF AmZ ZZ C296 C368 C440 Rf Rz Rzsh.
    intros H24 H19 H21. pre. unfold ials_D1L, pca_leave. symex_pc_lit.
    symF_open s6a_segs iaL_C 20%nat [true]
      [RVal (EVar 37%nat); RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (27, EVar 34%nat); (19, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 65); (36%nat, 2^48); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48)]
      NoRegions [FA; S + 8; h0; b0; np0; retu; (ZP + 24) / 2 ^ 3 + 2147450880; S + 28]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4948))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS9A-2" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAD1L" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    split; [regv HR (23%bv : reg)|]. split; [regv HR (1%bv : reg)|]. split; [regv HR (28%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** the second loop's fix-up *)
  Lemma iadry2 :
    getr R 6 = zw h0 -> getr R 15 = zw b0 -> getr R 5 = zw np0 -> getr R 22 = zw left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_D2) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (b0 + 8 * h0) /\ getr R' 26 = zw (np0 + h0) /\ getr R' 29 = zw left
      /\ getr R' 23 = zw retu /\ getr R' 28 = zw (S + 28) /\ getr R' 1 = zw (S + 8)
      /\ getr R' 30 = zw (shadow_of (S + 8))
      /\ (forall q, reg_in q [1; 6; 11; 19; 23; 26; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H1 C448 HFA HS HZ Hh0 Hb0 Hnp Hl Hret AmF AmZ ZZ C296 C368 C440 Rf Rz Rzsh.
    intros H6 H15 H5 H21. pre. unfold ials_D2, pca_leave. symex_pc_lit.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as RS8. unfold SHB in RS8.
    symF_open s6a_segs iaL_C 20%nat [true]
      [RVal (EVar 38%nat); RVal (EVar 41%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (6, EVar 34%nat); (15, EVar 35%nat); (5, EVar 36%nat); (22, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 65); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^64);
       (39%nat, 2^48); (40%nat, 2^60); (41%nat, 2^60)]
      NoRegions [FA; S + 8; h0; b0; np0; left; retu; S + 28; (ZP + 24) / 2 ^ 3 + 2147450880; shadow_of (S + 8)]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x49cc))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS9A-3" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAD2" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (29%bv : reg)|].
    split; [regv HR (23%bv : reg)|]. split; [regv HR (28%bv : reg)|]. split; [regv HR (1%bv : reg)|].
    split; [regv HR (30%bv : reg)|].
    fr_done Hfr.
  Qed.
End Dry.
End FXG.
