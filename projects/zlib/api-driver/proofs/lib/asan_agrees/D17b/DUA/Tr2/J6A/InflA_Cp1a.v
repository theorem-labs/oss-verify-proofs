(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cp1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G3 (       ,           ;          ): the COPY arm (+0x1200; g-residue's             ), machine
   level, in InflA_De1a's form. COPY_'s code (+0x11e8) and STORED's fall in at +0x1200:
   - icp_U: COPY_ (+0x11e8): mode := COPY (the mode's shadow checked), on into COPY's code;
   - icp_zero: frame 496 := next, the length's shadow checked; length = 0: mode := TYPE, to the dispatch head;
   - icp_leave: copy = min(length, have, left) = 0 (have or left is 0): s11 := ret, s6 / s5 reloaded, to pca_leave;
   - icp_pre: copy <> 0: frame 240 := left, frame 504 := copy, a0 := put (frame 448), a1 := next (frame 496),
     a2 := copy, the call to __asan_memcpy (ra = +0x1264);
   - icp_post: back from __asan_memcpy: next / put advanced in frames 496 / 448, have / left / length reduced, the
     dispatch registers reloaded, to the dispatch head.
   zlib 1.4 (                 ), read from the 1.4 image: COPY_ +0x11cc, COPY +0x11e4; next in s10, have in s11, left in
   t4, t6 = &length = S + 108, t5 = the mode's shadow, ra = &mode; the length's shadow address a3 = frame 488 + s5.
   - length = 0 (+0x12a4): frame 496 := next, mode := TYPE (+0x2d08), the dispatch.
   - copy = 0: frame 504 := a3, to the shared leave stub +0x48c0 (s7 := ret) and pca_leave; next stays in s10.
   - copy <> 0: frame 504 := a3, frame 112 := left, frame 488 := copy, s6 := copy, s7 := put (frame 424);
     __asan_memcpy(put, next, copy) by `jal` at +0x1248 (ra = +0x124c).
   - back (+0x124c): the length's shadow again (frame 504), next += copy (s10, frame 496), put += copy (s7, frame
     424), have -= copy (s11), left := frame 112 - copy (t4), length -= copy; a0 / ra / t5 / t3 / t2 reloaded, the
     dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
(*                step 3 (proof search only): this text's lia is LiaFastL.lia_fast (         ed.4) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

Definition icp_A : Z := (addr! (AddrA.f_inflate + 0x11e4)).    (* COPY *)
Definition icp_U : Z := (addr! (AddrA.f_inflate + 0x11cc)).    (* COPY_ *)
Definition icp_R : Z := (addr! (AddrA.f_inflate + 0x124c)).    (* back from __asan_memcpy (1.4: jal at +0x1248) *)
Definition icpU_C : cfg := CFG [] [] [] [icp_A] [].
Definition icpD_C : cfg := CFG [] [] [] [pca_disp] [].
Definition icpL_C : cfg := CFG [] [] [] [pca_leave] [].
Definition icpM_C : cfg := CFG [] [] [] [Callee6a.A6A_ASAN_MEMCPY] [].

Lemma icp_A_eq : icp_A = pca_arm COPY.
Proof. vm_compute. reflexivity. Qed.
Lemma icp_U_eq : icp_U = pca_arm COPY_.
Proof. vm_compute. reflexivity. Qed.

(** COPY_: mode := COPY, on into COPY's code *)
Section CopyU.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma icp_copyu :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icp_U) M s6a_rom)
                 (mkst R' (zw icp_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -14))) s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof using H9 H7 H22 H25 HFA HS DSF AmF AmS ZS C488 W8 Rf Rs Rsh.
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold icp_U, icp_A. symex_pc_lit.
    symexF s6a_segs icpU_C 10%nat [true] [RVal (ELit 0); RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 1); (36%nat, 2^15)]
      NoRegions [FA; S + 8; (S + 8) / 2 ^ 3; 0; BAD] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x11cc))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ICPU" G end.
    exists R'. split; [hms Hms|].
    fr_done Hfr.
  Qed.
End CopyU.

(** COPY's entry (+0x1200): s5 = next, s8 = have, t5 = left, t3 = &length, t2 = &mode, s6 = its shadow *)
Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP nx have left len : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  (* 1.4: the length = 0 path checks the mode's shadow through t5 itself *)
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis Hleft : 0 <= left < 2 ^ 31.
  Hypothesis Hlen : 0 <= len <= 65535.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504);
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.

  (** length = 0: frame 496 := next, mode := TYPE, the dispatch head *)
  Lemma icp_zero : len = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icp_A) M s6a_rom)
                 (mkst R' (zw pca_disp)
                    (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 nx)) (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -18)))
                    s6a_rom)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 13; 22]%bv = false -> getr R' q = getr R q).
  Proof using H9 H21 H24 H30 H28 H7 H25 H22 HFA HS HZ Hnx Hhave Hleft Hlen DSF AmF AmS ZS C504 CL C456 C488 W496 W8 Rf
              Rs Rsh.
    intros L0. subst len. pre. unfold icp_A, pca_disp. symex_pc_lit.
    symexF s6a_segs icpD_C 20%nat [true; true; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (26, EVar 33%nat); (31, EVar 34%nat); (1, EVar 35%nat); (21, ELit 2147450880);
       (30, EAdd (EVar 37%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^57);
       (38%nat, 2^15)]
      NoRegions [FA; nx; S + 108; S + 8; (S + 108) / 2 ^ 3; (S + 8) / 2 ^ 3; BAD] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x11e4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ICPZ" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (30%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.

(** copy = 0 (length <> 0, have or left 0): frame 496 := next, to pca_leave with s11 = ret, s5 = next (frame 496),
    s6 = the mode's shadow (frame 456).
    zlib 1.4: frame 504 := the length's shadow address, then the shared stub +0x48c0 (s7 := ret, &next_out's shadow)
    to pca_leave; next stays in s10, t5 in place *)
Section Leave.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP nx have left len retu : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis Hleft : 0 <= left < 2 ^ 31.
  Hypothesis Hlen : 0 < len <= 65535.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis W504s : forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac lv_run brs :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs icpL_C 30%nat brs
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (EAdd (EVar 42%nat) (ELit 2147450880)); RVal (ELit 0)]
      [(9, EVar 32%nat); (26, EVar 33%nat); (27, EVar 34%nat); (29, EVar 35%nat); (31, EVar 36%nat);
       (1, EVar 37%nat); (21, ELit 2147450880); (30, EAdd (EVar 41%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^57); (39%nat, 65536); (40%nat, 2^64); (41%nat, 2^57); (42%nat, 2^57)]
      NoRegions [FA; nx; have; left; S + 108; S + 8; (S + 108) / 2 ^ 3; len; retu; (S + 8) / 2 ^ 3; (ZP + 24) / 2 ^ 3]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x11e4))) M s6a_rom) R' HR Hfr Hms;
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end);
    lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ICPL" G end;
    exists R'; split; [hms Hms|];
    split; [regv HR (26%bv : reg)|]; split; [regv HR (30%bv : reg)|]; split; [regv HR (23%bv : reg)|];
    fr_done Hfr.
  (*                speed edit (proof only): lv_run as three twins for one sentence per symexF assertion at its
     call sites: lv_run_open (symF_open), lv_run_sw (its sweeps), lv_run_fin (its tail, the walk names passed) *)
  Local Ltac lv_run_open brs :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs icpL_C 30%nat brs
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (EAdd (EVar 42%nat) (ELit 2147450880)); RVal (ELit 0)]
      [(9, EVar 32%nat); (26, EVar 33%nat); (27, EVar 34%nat); (29, EVar 35%nat); (31, EVar 36%nat);
       (1, EVar 37%nat); (21, ELit 2147450880); (30, EAdd (EVar 41%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^57); (39%nat, 65536); (40%nat, 2^64); (41%nat, 2^57); (42%nat, 2^57)]
      NoRegions [FA; nx; have; left; S + 108; S + 8; (S + 108) / 2 ^ 3; len; retu; (S + 8) / 2 ^ 3; (ZP + 24) / 2 ^ 3]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x11e4))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac lv_run_sw :=
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  Local Ltac lv_run_fin R' HR Hfr Hms :=
    lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ICPL" G end;
    exists R'; split; [hms Hms|];
    split; [regv HR (26%bv : reg)|]; split; [regv HR (30%bv : reg)|]; split; [regv HR (23%bv : reg)|];
    fr_done Hfr.

  Lemma icp_leave : have = 0 \/ left = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icp_A) M s6a_rom)
                 (mkst R' (zw pca_leave)
                       (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880))) s6a_rom)
      /\ getr R' 26 = zw nx /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 23 = zw retu
      /\ (forall q, reg_in q [11; 13; 22; 23; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H21 H24 H30 H28 H7 H25 H22 HFA HS HZ Hnx Hhave Hleft Hlen Hret DSF AmF AmS AmZ ZS ZZ C504 CL C456 C296
              C368 W504s Rf Rs Rsh Rz Rzsh.
    intros HL.
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold icp_A, pca_leave. symex_pc_lit.
    destruct (Z.eq_dec have 0) as [H0|H0].
    - destruct (Z.eq_dec left 0) as [L0|L0].
      + lv_run_open [true; false; false; true; false; true].
        6: symF_ob_acc. 5: symF_ob_sok. 4: symF_ob_fb. 3: symF_ob_vb. 2: symF_ob_pins. 1: symF_ob_sc.
        all: lv_run_sw.
        lv_run_fin R' HR Hfr Hms.
      + lv_run_open [true; false; false; false; false; true].
        6: symF_ob_acc. 5: symF_ob_sok. 4: symF_ob_fb. 3: symF_ob_vb. 2: symF_ob_pins. 1: symF_ob_sc.
        all: lv_run_sw.
        lv_run_fin R' HR Hfr Hms.
    - assert (L0 : left = 0) by lia.
      destruct (Z_lt_le_dec len have) as [LT|GE].
      + lv_run_open [true; false; true; false; false; true].
        6: symF_ob_acc. 5: symF_ob_sok. 4: symF_ob_fb. 3: symF_ob_vb. 2: symF_ob_pins. 1: symF_ob_sc.
        all: lv_run_sw.
        lv_run_fin R' HR Hfr Hms.
      + lv_run_open [true; false; false; true; false; true].
        6: symF_ob_acc. 5: symF_ob_sok. 4: symF_ob_fb. 3: symF_ob_vb. 2: symF_ob_pins. 1: symF_ob_sc.
        all: lv_run_sw.
        lv_run_fin R' HR Hfr Hms.
  Qed.
End Leave.

(** copy <> 0: frame 496 := next, frame 240 := left, frame 504 := copy; the call __asan_memcpy(put, next, copy) *)
Section Pre.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S nx have left len put : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhave : 0 < have < 2 ^ 31.
  Hypothesis Hleft : 0 < left < 2 ^ 31.
  Hypothesis Hlen : 0 < len <= 65535.
  Hypothesis Hput : 0 <= put < 2 ^ 63.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis C448 : cell s6a_segs M (FA + 424) 8 put.
  Hypothesis W504s : forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None.
  Hypothesis W240 : forall x : word, FA + 112 <= bv_unsigned x < FA + 120 -> M x <> None.
  Hypothesis W504 : forall x : word, FA + 488 <= bv_unsigned x < FA + 496 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (* 1.4: frame 504 := the length's shadow address (no store of next: it stays in s10) *)
  Definition icp_pre_mem (k : Z) : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880)))
                   (zw (FA + 112)) (Z_to_le_bytes 8 left))
           (zw (FA + 488)) (Z_to_le_bytes 8 k).

  Local Ltac pre_run brs :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs icpM_C 30%nat brs
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (26, EVar 33%nat); (27, EVar 34%nat); (29, EVar 35%nat); (31, EVar 36%nat);
       (1, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^57); (39%nat, 65536); (40%nat, 2^63)]
      NoRegions [FA; nx; have; left; S + 108; S + 8; (S + 108) / 2 ^ 3; len; put] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x11e4))) M s6a_rom) R' HR Hfr Hms;
    try sh_rd; try sh_sep; try sh_sep1; try side;
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end);
    lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ICPP" G end;
    exists R'; split; [hms Hms|];
    split; [regv HR (1%bv : reg)|]; split; [regv HR (10%bv : reg)|]; split; [regv HR (11%bv : reg)|];
    split; [regv HR (12%bv : reg)|]; split; [regv HR (22%bv : reg)|]; split; [regv HR (23%bv : reg)|];
    split; [regv HR (13%bv : reg)|];
    fr_done Hfr.

  (* 1.4: ra (x1) = icp_R (the jal's link), s6 (x22) = copy, s7 (x23) = put, a3 (x13) = the length's shadow
     address; next stays in s10 *)
  Lemma icp_pre :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icp_A) M s6a_rom)
                 (mkst R' (zw Callee6a.A6A_ASAN_MEMCPY) (icp_pre_mem (Z.min (Z.min len have) left)) s6a_rom)
      /\ getr R' 1 = zw icp_R /\ getr R' 10 = zw put /\ getr R' 11 = zw nx
      /\ getr R' 12 = zw (Z.min (Z.min len have) left) /\ getr R' 22 = zw (Z.min (Z.min len have) left)
      /\ getr R' 23 = zw put /\ getr R' 13 = zw ((S + 108) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H21 H24 H30 H28 H7 H25 HFA HS Hnx Hhave Hleft Hlen Hput DSF AmF AmS ZS C504 CL C448 W504s W240 W504
              Rf Rs Rsh.
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold icp_A, icp_R, icp_pre_mem. symex_pc_lit.
    destruct (Z_lt_le_dec len have) as [LH|HL].
    - destruct (Z_lt_le_dec len left) as [LL|LL].
      + replace (Z.min (Z.min len have) left) with len by lia. pre_run [true; false; true; true; true].
      + replace (Z.min (Z.min len have) left) with left by lia. pre_run [true; false; true; false; true].
    - destruct (Z_lt_le_dec have left) as [HL'|HL'].
      + replace (Z.min (Z.min len have) left) with have by lia. pre_run [true; false; false; false; true].
      + replace (Z.min (Z.min len have) left) with left by lia. pre_run [true; false; false; true; true].
  Qed.
End Pre.

(** back from __asan_memcpy (+0x1264): s11 = the length's shadow, s5 = copy, s6 = next, s8 = have.
    zlib 1.4 (+0x124c): the callee-saved s10 = next, s6 = copy, s7 = put, s11 = have; frame 504 = the length's shadow
    address, frame 488 = copy, frame 112 = left *)
Section Post.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FK nx have left len put k : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H22 : getr R 22 = zw k.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H27 : getr R 23 = zw put.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HFK : 0 <= FK < 2 ^ 64.
  Hypothesis Hk : 0 < k /\ k <= have /\ k <= left /\ k <= len.
  Hypothesis Hnx : 0 <= nx /\ nx + k < 2 ^ 63.
  Hypothesis Hhave : have < 2 ^ 31.
  Hypothesis Hleft : left < 2 ^ 31.
  Hypothesis Hlen : len <= 65535.
  Hypothesis Hput : 0 <= put /\ put + k < 2 ^ 63.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 108) / 2 ^ 3 + 2147450880).
  Hypothesis C488 : cell s6a_segs M (FA + 488) 8 k.
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis C240 : cell s6a_segs M (FA + 112) 8 left.
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis W496 : forall x : word, FA + 496 <= bv_unsigned x < FA + 504 -> M x <> None.
  Hypothesis W448 : forall x : word, FA + 424 <= bv_unsigned x < FA + 432 -> M x <> None.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition icp_post_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (nx + k))) (zw (FA + 424)) (Z_to_le_bytes 8 (put + k)))
           (zw (S + 108)) (Z_to_le_bytes 4 (len - k)).

  Lemma icp_post :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icp_R) M s6a_rom) (mkst R' (zw pca_disp) icp_post_mem s6a_rom)
      /\ getr R' 27 = zw (have - k) /\ getr R' 29 = zw (left - k) /\ getr R' 31 = zw (S + 108)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 28 = zw (S + 28) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 26 = zw (nx + k) /\ getr R' 23 = zw (put + k)
      /\ (forall q, reg_in q [1; 7; 10; 11; 23; 26; 27; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H21 H22 H24 H27 H25 HFA HS HFK Hk Hnx Hhave Hleft Hlen Hput DSF AmF AmS ZS C504 C488 C472 CL C240 C432
              C424 C456 C440 C480 W496 W448 W92 Rf Rs Rsh.
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold icp_R, pca_disp, icp_post_mem. symex_pc_lit.
    symexF s6a_segs icpD_C 30%nat [true]
      [RVal (EAdd (EVar 36%nat) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EAdd (EVar 45%nat) (ELit 2147450880)); RVal (EVar 46%nat); RVal (EVar 47%nat)]
      [(9, EVar 32%nat); (22, EVar 33%nat); (26, EVar 34%nat); (27, EVar 35%nat); (23, EVar 41%nat);
       (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 65536); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 2^57); (37%nat, 1);
       (38%nat, 65536); (39%nat, 2^48); (40%nat, 65536); (41%nat, 2^63); (42%nat, 2^31); (43%nat, 2^64);
       (44%nat, 2^48); (45%nat, 2^57); (46%nat, 2^48); (47%nat, 2^48)]
      NoRegions [FA; k; nx; have; (S + 108) / 2 ^ 3; 0; k; S + 108; len; put; left; FK; S + 8; (S + 8) / 2 ^ 3; S + 28;
                 S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x124c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ICPQ" G end.
    rewrite (szwrap32_small (len - k)) in Hms by lia.
    exists R'. split; [hms Hms|].
    split; [regv HR (27%bv : reg)|]. split; [regv HR (29%bv : reg)|]. split; [regv HR (31%bv : reg)|].
    split; [regv HR (10%bv : reg)|]. split; [regv HR (1%bv : reg)|]. split; [regv HR (30%bv : reg)|].
    split; [regv HR (28%bv : reg)|]. split; [regv HR (7%bv : reg)|].
    split; [regv HR (26%bv : reg)|]. split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End Post.
End FXG.
