(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1ChA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): CHECK, part 2: past the loop (+0x1df0) to the check's call and
   back (                ). frame 496 := a7 (next); d := out - left (out = frame 376, left = t5, `subw` then the low
   32 bits); strm->total_out (frame 264 = ZP + 40) += d; state->total (frame 304 = S + 40) += d; then by a3 = wrap:
   - ick_t4: wrap & 4 = 0: to +0x23c0;
   - ick_to: out = left: to +0x23c0;
   - ick_ua / ick_uc: flags' and check's shadows (s6 := check's shadow address), s11 := left, a0 := check,
     a1 := put - d, a2 := d, `jal adler32` (flags = 0, ra = +0x2370) or `jal crc32` (ra = +0x1ea4);
   - ick_aft / ick_aftc: the call's return (a0 = the new check): check := a0, strm->adler := a0, a0 / t2 / t3 / t6 /
     s6 / t4 reloaded, t5 := s11, to +0x23c0.
   zlib 1.4 (pc-inflate           ; listing mmap-port/t1/mg-asan14-inflate.dis, offsets from f_inflate        ): the
   walks start at +0x13b0 (ick_X) and end at +0x231c (ick_C). next stays in s10, so there is NO frame 496 store
   (ck_memT keeps its parameters FA / nx but writes only the two totals). The calls: left (t4) is spilled to frame 112
   (`sd t4,112(s1)`, the new last store before the call), s6 := check's shadow address, a0 := check, a1 := put - d,
   a2 := d, and `jal` sets ra (x1): adler32 returns to +0x22cc (ick_RA), crc32 to +0x1460 (ick_RC), which jumps to
   +0x22cc. After the return: a1 := a0, check's shadow through s6, a0 / ra / t5 / t4 (frame 112) / t6 / t2 reloaded,
   check := A, strm->adler's shadow, t3 reloaded, strm->adler := A. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1ChA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)
(*      (         , from            's c5a13 acchook): TEXT-LOCAL fast path for symexF's access goals through the
   documented hook E1/SymEx2F.symexF_acc_hook0 (redefined #[local]: importers keep the engine's own fail). For an access
   at address a it tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs
   each arithmetic side goal first over an EMPTY context, then over the whole context. When it fails, symexF_acc's own
   search runs as before, so every access the engine closed is still closed. The engine is unchanged. *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.
Local Ltac szw := unfold szwrap; Z.to_euclidean_division_equations; lia.
(*     (         ): fin skips the walk's main goal `exists R', ..`, where every piece only fails (its lias over the whole
   context took 3-4 s u in ick_ua / ick_uc, whose statements hold `/ 2 ^ 3`); on every other goal it is word for word *)
Local Ltac fin := lazymatch goal with
                  | |- exists (_ : bvmap 5 word), _ => idtac
                  | |- _ =>
                    try sh_rd; try sh_sep; try sh1; try side; try symexF_acc;
                    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end);
                    try szw
                  end.

Definition ick_C : Z := (addr! (AddrA.f_inflate + 0x231c)).
Definition ick_RA : Z := (addr! (AddrA.f_inflate + 0x22cc)).
Definition ick_RC : Z := (addr! (AddrA.f_inflate + 0x1460)).
Definition ickC_C : cfg := CFG [] [] [] [ick_C] [].
Definition ickA_C : cfg := CFG [] [] [] [AddrA.f_adler32] [].
Definition ickU_C : cfg := CFG [] [] [] [AddrA.f_crc32] [].

(** the totals' new values, as the machine computes them (zlib 1.4: no frame 496 store; FA and nx are unused) *)
Definition ck_memT (M : word -> option byte) (FA ZP S nx TO T d : Z) : word -> option byte :=
  wbytes (wbytes M (zw (ZP + 40)) (Z_to_le_bytes 8 (TO + d mod 2 ^ 32)))
         (zw (S + 48)) (Z_to_le_bytes 8 (T + d mod 2 ^ 32)).

Section T.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP nx TO T O left wrap : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H13 : getr R 13 = zw wrap.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis HTO : 0 <= TO < 2 ^ 64.
  Hypothesis HT : 0 <= T < 2 ^ 64.
  Hypothesis Hl : 0 <= left <= O.
  Hypothesis HO : O < 2 ^ 31.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C264 : cell s6a_segs M (FA + 256) 8 (ZP + 40).
  Hypothesis C40z : cell s6a_segs M (ZP + 40) 8 TO.
  Hypothesis C376 : cell s6a_segs M (FA + 432) 8 O.
  Hypothesis C304 : cell s6a_segs M (FA + 296) 8 (S + 48).
  Hypothesis C40s : cell s6a_segs M (S + 48) 8 T.
  (* zlib 1.4: the calls spill left to frame 112 (1.3.1: frame 496 := next) *)
  Hypothesis WF : forall y : word, FA + 112 <= bv_unsigned y < FA + 120 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP <= bv_unsigned y < ZP + 112 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    pose proof (ia_shadow_of_range (S + 48) ltac:(lia)) as R40;
    pose proof (ia_shadow_of_range (ZP + 40) ltac:(lia)) as RZ40;
    rewrite shadow_of_div in R24, R32, R40, RZ40; unfold SHB in R24, R32, R40, RZ40;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    unfold ck_memT.

  (** wrap & 4 = 0: the totals, then +0x23c0 *)
  Lemma ick_t4 : Z.land wrap 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_X) M s6a_rom)
                 (mkst R' (zw ick_C) (ck_memT M FA ZP S nx TO T (O - left)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4. pre. unfold ick_X, ick_C.
    symexF s6a_segs ickC_C 40%nat [true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 39%nat); (29, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^48);
       (38%nat, 2^64); (39%nat, 8); (40%nat, 2^31)]
      NoRegions [FA; nx; ZP + 40; TO; O; S + 48; T; wrap; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x13b0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKT4" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKT4" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** wrap & 4 <> 0, out = left: the totals, then +0x23c0 *)
  Lemma ick_to : Z.land wrap 4 <> 0 -> O = left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_X) M s6a_rom)
                 (mkst R' (zw ick_C) (ck_memT M FA ZP S nx TO T (O - left)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4 OL. pre. unfold ick_X, ick_C.
    symexF s6a_segs ickC_C 40%nat [true; true; false; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 39%nat); (29, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^48);
       (38%nat, 2^64); (39%nat, 8); (40%nat, 2^31)]
      NoRegions [FA; nx; ZP + 40; TO; O; S + 48; T; wrap; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x13b0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKTO" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKTO" T end; fail]|].
    fr_done Hfr.
  Qed.

  Section U.
    Variables (K fu PUT : Z).
    Hypothesis H29 : getr R 28 = zw (S + 28).
    Hypothesis HK : 0 <= K < 2 ^ 64.
    Hypothesis Hfu : 0 <= fu < 2 ^ 32.
    Hypothesis HP : O - left <= PUT < 2 ^ 63.
    Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
    Hypothesis C32 : cell s6a_segs M (S + 40) 8 K.
    Hypothesis C24 : cell s6a_segs M (S + 28) 4 fu.
    Hypothesis C448 : cell s6a_segs M (FA + 424) 8 PUT.

    (** flags = 0: adler32(check, put - d, d) (zlib 1.4: frame 112 := left, ra := +0x22cc, s6 := check's shadow) *)
    Lemma ick_ua : Z.land wrap 4 <> 0 -> O <> left -> fu = 0 ->
      exists R', mstepsF s6a_segs RNG (mkst R (zw ick_X) M s6a_rom)
                   (mkst R' (zw AddrA.f_adler32)
                      (wbytes (ck_memT M FA ZP S nx TO T (O - left)) (zw (FA + 112)) (Z_to_le_bytes 8 left)) s6a_rom)
        /\ getr R' 1 = zw ick_RA /\ getr R' 10 = zw K /\ getr R' 11 = zw (PUT - (O - left))
        /\ getr R' 12 = zw (O - left) /\ getr R' 29 = zw left /\ getr R' 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
        /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15; 22]%bv = false -> getr R' q = getr R q).
    Proof using All.
      intros W4 OL Fz. pre. unfold ick_X, ick_RA.
      (* reads: the totals' (as ick_t4), flags' shadow, frame 392, check's shadow, flags, check, put (frame 432's
         second load, for out = left, is internal: the executor reuses the first) *)
      symexF s6a_segs ickA_C 50%nat [true; true; false; false; true; true; true]
        [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0);
         RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 39%nat); (29, EVar 40%nat);
         (28, EVar 44%nat)]
        [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^48);
         (38%nat, 2^64); (39%nat, 8); (40%nat, 2^31); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^63); (44%nat, 2^48)]
        NoRegions [FA; nx; ZP + 40; TO; O; S + 48; T; wrap; left; S + 40; K; PUT; S + 28] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x13b0))) M s6a_rom) R' HR Hfr Hms.
      all: fin.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKUA" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKUA" T end; fail]|].
      split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (11%bv : reg) ltac:(first [reflexivity | (f_equal; solve [clear - Hl HO HP HTO HT HK Hnx Hfu; szw])
                                               | f_equal; lia | f_equal; szw
                                               | match goal with |- ?G => idtac "G11" G end; fail])|].
      split; [rg HR (12%bv : reg) ltac:(first [reflexivity | (f_equal; solve [clear - Hl HO HP HTO HT HK Hnx Hfu; szw])
                                               | f_equal; lia | f_equal; szw
                                               | match goal with |- ?G => idtac "G12" G end; fail])|].
      split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia
                                               | match goal with |- ?G => idtac "G22" G end; fail])|].
      fr_done Hfr.
    Qed.

    (** flags <> 0: crc32(check, put - d, d) (zlib 1.4: frame 112 := left, ra := +0x1460, s6 := check's shadow) *)
    Lemma ick_uc : Z.land wrap 4 <> 0 -> O <> left -> szwrap 32 fu mod 2 ^ 64 <> 0 ->
      exists R', mstepsF s6a_segs RNG (mkst R (zw ick_X) M s6a_rom)
                   (mkst R' (zw AddrA.f_crc32)
                      (wbytes (ck_memT M FA ZP S nx TO T (O - left)) (zw (FA + 112)) (Z_to_le_bytes 8 left)) s6a_rom)
        /\ getr R' 1 = zw ick_RC /\ getr R' 10 = zw K /\ getr R' 11 = zw (PUT - (O - left))
        /\ getr R' 12 = zw (O - left) /\ getr R' 29 = zw left /\ getr R' 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
        /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15; 22]%bv = false -> getr R' q = getr R q).
    Proof using All.
      intros W4 OL Fz. pre. unfold ick_X, ick_RC.
      symexF s6a_segs ickU_C 50%nat [true; true; false; false; true; true; false]
        [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 45%nat);
         RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 39%nat); (29, EVar 40%nat);
         (28, EVar 44%nat)]
        [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^48);
         (38%nat, 2^64); (39%nat, 8); (40%nat, 2^31); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^63); (44%nat, 2^48);
         (45%nat, 2^32)]
        NoRegions [FA; nx; ZP + 40; TO; O; S + 48; T; wrap; left; S + 40; K; PUT; S + 28; fu] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x13b0))) M s6a_rom) R' HR Hfr Hms.
      all: fin.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKUC" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKUC" T end; fail]|].
      split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (11%bv : reg) ltac:(first [reflexivity | (f_equal; solve [clear - Hl HO HP HTO HT HK Hnx Hfu; szw])
                                               | f_equal; lia | f_equal; szw
                                               | match goal with |- ?G => idtac "G11" G end; fail])|].
      split; [rg HR (12%bv : reg) ltac:(first [reflexivity | (f_equal; solve [clear - Hl HO HP HTO HT HK Hnx Hfu; szw])
                                               | f_equal; lia | f_equal; szw
                                               | match goal with |- ?G => idtac "G12" G end; fail])|].
      split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia
                                               | match goal with |- ?G => idtac "G22" G end; fail])|].
      fr_done Hfr.
    Qed.
  End U.
End T.

(** the call's return (a0 = A): check := A, strm->adler := A, the reloads, t5 := s11, to +0x23c0 *)
Section Aft.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FK A left : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw A.
  (* zlib 1.4: s6 keeps check's shadow address across the call; left comes back from frame 112 *)
  Hypothesis H22 : getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880).
  Hypothesis C112 : cell s6a_segs M (FA + 112) 8 left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis HA : 0 <= A < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C360 : cell s6a_segs M (FA + 344) 8 (ZP + 96).
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP <= bv_unsigned y < ZP + 112 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre2 :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    pose proof (ia_shadow_of_range (ZP + 96) ltac:(lia)) as R96;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    rewrite shadow_of_div in R32, R96, R8; unfold SHB in R32, R96, R8.

  Local Ltac post HR Hfr :=
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.

  Lemma ick_aft :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_RA) M s6a_rom)
                 (mkst R' (zw ick_C) (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96))
                                             (Z_to_le_bytes 8 A)) s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 28 = zw (S + 28) /\ getr R' 29 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using All.
    pre2. unfold ick_RA, ick_C.
    (* reads (zlib 1.4): check's shadow byte (s6), frames 416 (FK), 408, 448, 112 (left), 464, 480, 392, 344,
       strm->adler's shadow byte, frame 456 *)
    symexF s6a_segs ickC_C 40%nat [true; true]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 42%nat); RVal (EVar 35%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
       RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat); (22, EAdd (EVar 34%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^60); (43%nat, 2^48)]
      NoRegions [FA; A; (S + 40) / 2 ^ 3; left; FK; S + 8; S + 108; S + 56; S + 40; ZP + 96;
                 (S + 8) / 2 ^ 3 + 2147450880; S + 28] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x22cc))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKAF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKAF" T end; fail]|].
    post HR Hfr.
  Qed.

  Lemma ick_aftc :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_RC) M s6a_rom)
                 (mkst R' (zw ick_C) (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96))
                                             (Z_to_le_bytes 8 A)) s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 28 = zw (S + 28) /\ getr R' 29 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using All.
    pre2. unfold ick_RC, ick_C.
    (* crc32's return point +0x1460 jumps to +0x22cc; the reads are ick_aft's *)
    symexF s6a_segs ickC_C 40%nat [true; true]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 42%nat); RVal (EVar 35%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
       RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat); (22, EAdd (EVar 34%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^60); (43%nat, 2^48)]
      NoRegions [FA; A; (S + 40) / 2 ^ 3; left; FK; S + 8; S + 108; S + 56; S + 40; ZP + 96;
                 (S + 8) / 2 ^ 3 + 2147450880; S + 28] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1460))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKAFC" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKAFC" T end; fail]|].
    post HR Hfr.
  Qed.
End Aft.
End FXG.
