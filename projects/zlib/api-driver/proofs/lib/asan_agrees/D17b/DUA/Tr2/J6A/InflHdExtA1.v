(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    zlib 1.4 RE-WALK of        's InflHdExtA1 (H3,           ) on the driver's dsl-ASan image: EXTRA's
   walks on the head branch (head = H <> 0) when bytes are taken (copy <> 0), from the arm iex_A (+0x1f6c,
   InflGzExtA1) with the 1.4 registers of InflGzExtA1.iex_cpy: s6 (x22) := flags' shadow address, a7 (x17) := length's
   shadow address (frame 488), s7 (x23) := copy, s11 (x27) = have, t6 (x31) = S + 108 (length), t2 (x7) = S + 56
   (head), &head's shadow from frame 504; then `ld a4, 0(t2)` (head = H), &head->extra's shadow and head->extra:
   - iexh_noc: head->extra NULL: to the join iex_P (+0x257c), no copy;
   - iexh_nom: head->extra = p, the shadows of &head->extra_len / &head->extra_max, d = extra_len - length (`subw`, a1),
     d >= extra_max: to iex_P, no copy;
   - iexh_mc: d < extra_max: t4 (left) to frame 112 and a7 to frame 0, n = extra_max - d when extra_max < d + copy,
     else copy, and `jal __asan_memcpy` with a0 = p + d, a1 = next (s10), a2 = n;
   - iexh_mret: __asan_memcpy's return (+0x255c): a0, ra, t5, t4, t3, t6, t2, a7 from frames 416, 408, 448, 112, 456,
     464, 480, 0, to iex_P.
   The 1.3.1 text walked from +0x1ff0 with t4 = S + 24, t3 = S + 92, t6 = S + 48 and saved t5 / ra / t0 to frames
   240 / 16 / 8; none of that is in the 1.4 code. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA1.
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
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac szw := lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end.

(* the code points: __asan_memcpy's return *)
Definition iexh_RM : Z := (addr! (AddrA.f_inflate + 0x255c)).
Definition iexM_C : cfg := CFG [] [] [] [AddrA.f___asan_memcpy] [].

Section Arm.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP fb : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hfb : 0 <= fb < 256.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C25 : cell s6a_segs M (S + 29) 1 fb.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  (* the head's facts: hrepA6's struct, in RNG with its shadow *)
  Variable H : Z.
  Hypothesis HH0 : 0 < H.
  Hypothesis HHa : H mod 8 = 0.
  Hypothesis HH47 : H + 80 <= 2 ^ 47.
  Hypothesis ZH : shz0 s6a_segs M H 80.
  Hypothesis RH : rng RNG H 80.
  Hypothesis RHs : rng RNG (H / 2 ^ 3 + 2147450880) 10.

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    pose proof (ia_shadow_of_range (S + 108) ltac:(lia)) as R92;
    pose proof (ia_shadow_of_range (H + 24) ltac:(lia)) as RH24;
    pose proof (ia_shadow_of_range (H + 32) ltac:(lia)) as RH32;
    pose proof (ia_shadow_of_range (H + 36) ltac:(lia)) as RH36;
    rewrite shadow_of_div in R8, R24, R48, R92, RH24, RH32, RH36;
    unfold SHB in R8, R24, R48, R92, RH24, RH32, RH36;
    assert (C25' : cell s6a_segs M (S + 28 + 1) 1 fb) by (replace (S + 28 + 1) with (S + 29) by lia; exact C25).

  (** head->extra NULL: to iex_P (+0x257c), no copy *)
  Lemma iexh_noc : forall have len copy, getr R 31 = zw (S + 108) -> getr R 27 = zw have ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> getr R 7 = zw (S + 56) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> cell s6a_segs M (S + 108) 4 len -> cell s6a_segs M (S + 56) 8 H ->
    cell s6a_segs M (H + 24) 8 0 ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) -> copy = (if have <? len then have else len) -> copy <> 0 ->
    Z.land fb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw iex_P) M s6a_rom)
      /\ getr R' 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) /\ getr R' 23 = zw copy
      /\ getr R' 22 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 12; 13; 14; 17; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have len copy H28 H24 C504 H31 Hh Hl C92 C48 C24 C488 Ec Hc FL1. pre. unfold iex_A, iex_P.
    destruct (Z.ltb_spec len have) as [Lt | Ge].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      symexF s6a_segs iexP_C 50%nat [true; false; true; true; false; true; false; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
         (7, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try szw.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOC0" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (23%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia])|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). subst copy.
      symexF s6a_segs iexP_C 50%nat [true; false; true; false; false; true; false; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
         (7, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try szw.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOC1" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (23%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.

  (** head->extra = p, d = extra_len - length >= extra_max: to iex_P, no copy *)
  Lemma iexh_nom : forall have len copy p xlen xmax, getr R 31 = zw (S + 108) -> getr R 27 = zw have ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> getr R 7 = zw (S + 56) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> cell s6a_segs M (S + 108) 4 len -> cell s6a_segs M (S + 56) 8 H ->
    cell s6a_segs M (H + 24) 8 p -> 0 < p < 2 ^ 63 -> cell s6a_segs M (H + 32) 4 xlen -> 0 <= xlen < 2 ^ 32 ->
    cell s6a_segs M (H + 36) 4 xmax -> 0 <= xmax < 2 ^ 31 -> xmax <= (xlen - len) mod 2 ^ 32 ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) -> copy = (if have <? len then have else len) -> copy <> 0 ->
    Z.land fb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw iex_P) M s6a_rom)
      /\ getr R' 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) /\ getr R' 23 = zw copy
      /\ getr R' 22 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 17; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have len copy p xlen xmax H28 H24 C504 H31 Hh Hl C92 C48 C24 Hp C32 Hxl C36 Hxm Hge C488 Ec Hc FL1.
    pre. unfold iex_A, iex_P.
    destruct (Z.ltb_spec len have) as [Lt | Ge].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      symexF s6a_segs iexP_C 60%nat [true; false; true; true; false; true; false; true; false; true; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0);
         RVal (EVar 43%nat); RVal (EVar 44%nat)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
         (7, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47); (42%nat, 2^63); (43%nat, 2^32); (44%nat, 2^31)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H; p; xlen; xmax]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try szw.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOM0" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (23%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia])|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). subst copy.
      symexF s6a_segs iexP_C 60%nat [true; false; true; false; false; true; false; true; false; true; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0);
         RVal (EVar 43%nat); RVal (EVar 44%nat)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
         (7, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47); (42%nat, 2^63); (43%nat, 2^32); (44%nat, 2^31)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H; p; xlen; xmax]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try szw.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOM1" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (23%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.

  (*     (         ): the 11-15 mc_tail (one sentence for the whole tail, 2.4 s u) cut into one sentence per conjunct;
     the tactics are word for word *)
  Local Ltac mct0 R1 Hms := exists R1; split; [hms Hms|].
  Local Ltac mct1 HR := split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
  Local Ltac mct10 HR :=
    split; [rg HR (10%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia
                                            | match goal with |- ?G => idtac "MCT10" G; fail end])|].
  Local Ltac mct11 HR := split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  Local Ltac mct12 HR :=
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia
                                            | match goal with |- ?G => idtac "MCT12" G; fail end])|].
  Local Ltac mct17 HR := split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
  Local Ltac mct23 HR :=
    split; [rg HR (23%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia
                                            | match goal with |- ?G => idtac "MCT23" G; fail end])|].
  Local Ltac mct22 HR := split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].

  (** d < extra_max: t4 (left) to frame 112, a7 to frame 0, n, `jal __asan_memcpy` with a0 = p + d, a1 = next,
      a2 = n *)
  Lemma iexh_mc : forall have len copy p xlen xmax left x d n, getr R 31 = zw (S + 108) -> getr R 27 = zw have ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> getr R 7 = zw (S + 56) ->
    getr R 29 = zw left -> getr R 26 = zw x ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> cell s6a_segs M (S + 108) 4 len -> cell s6a_segs M (S + 56) 8 H ->
    cell s6a_segs M (H + 24) 8 p -> 0 < p < 2 ^ 63 -> cell s6a_segs M (H + 32) 4 xlen -> 0 <= xlen < 2 ^ 32 ->
    cell s6a_segs M (H + 36) 4 xmax -> 0 <= xmax < 2 ^ 31 -> d = (xlen - len) mod 2 ^ 32 -> d < xmax ->
    0 <= left < 2 ^ 64 -> 0 <= x < 2 ^ 64 -> cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) ->
    (forall y : word, FA <= bv_unsigned y < FA + 8 -> M y <> None) ->
    (forall y : word, FA + 112 <= bv_unsigned y < FA + 120 -> M y <> None) ->
    copy = (if have <? len then have else len) -> copy <> 0 -> n = (if xmax <? d + copy then xmax - d else copy) ->
    Z.land fb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom)
                 (mkst R' (zw AddrA.f___asan_memcpy)
                       (wbytes (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 left))
                               (zw FA) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880))) s6a_rom)
      /\ getr R' 1 = zw iexh_RM /\ getr R' 10 = zw (p + d) /\ getr R' 11 = zw x /\ getr R' 12 = zw n
      /\ getr R' 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) /\ getr R' 23 = zw copy
      /\ getr R' 22 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15; 17; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have len copy p xlen xmax left x d n H28 H24 C504 H31 H30 H26 Hh Hl C92 C48 C24 Hp C32 Hxl C36 Hxm Ed
      Hdm Hlf Hx C488 W0 W112 Ec Hc En FL1.
    pre. unfold iex_A, iexh_RM.
    destruct (Z.ltb_spec len have) as [Lt | Ge].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      destruct (Z.ltb_spec xmax (d + len)) as [Nt | Nf]; subst n d.
      + symexF s6a_segs iexM_C 70%nat
          [true; false; true; true; false; true; false; true; false; true; true; false; true]
          [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat);
           RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
           (7, EVar 40%nat); (29, EVar 45%nat); (26, EVar 46%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47); (42%nat, 2^63); (43%nat, 2^32);
           (44%nat, 2^31); (45%nat, 2^64); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; left; x] NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
        all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
        all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
        all: try szw.
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC00" G end.
        mct0 R' Hms. mct1 HR. mct10 HR. mct11 HR. mct12 HR. mct17 HR. mct23 HR. mct22 HR. fr_done Hfr.
      + symexF s6a_segs iexM_C 70%nat
          [true; false; true; true; false; true; false; true; false; true; true; false; false]
          [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat);
           RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
           (7, EVar 40%nat); (29, EVar 45%nat); (26, EVar 46%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47); (42%nat, 2^63); (43%nat, 2^32);
           (44%nat, 2^31); (45%nat, 2^64); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; left; x] NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
        all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
        all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
        all: try szw.
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC01" G end.
        mct0 R' Hms. mct1 HR. mct10 HR. mct11 HR. mct12 HR. mct17 HR. mct23 HR. mct22 HR. fr_done Hfr.
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). clear Ec. subst copy.
      destruct (Z.ltb_spec xmax (d + have)) as [Nt | Nf]; subst n d.
      + symexF s6a_segs iexM_C 70%nat
          [true; false; true; false; false; true; false; true; false; true; true; false; true]
          [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat);
           RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
           (7, EVar 40%nat); (29, EVar 45%nat); (26, EVar 46%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47); (42%nat, 2^63); (43%nat, 2^32);
           (44%nat, 2^31); (45%nat, 2^64); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; left; x] NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
        all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
        all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
        all: try szw.
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC10" G end.
        mct0 R' Hms. mct1 HR. mct10 HR. mct11 HR. mct12 HR. mct17 HR. mct23 HR. mct22 HR. fr_done Hfr.
      + symexF s6a_segs iexM_C 70%nat
          [true; false; true; false; false; true; false; true; false; true; true; false; false]
          [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat);
           RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
           (7, EVar 40%nat); (29, EVar 45%nat); (26, EVar 46%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^57); (40%nat, 2^48); (41%nat, 2^47); (42%nat, 2^63); (43%nat, 2^32);
           (44%nat, 2^31); (45%nat, 2^64); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; left; x] NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
        all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
        all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
        all: try szw.
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC11" G end.
        mct0 R' Hms. mct1 HR. mct10 HR. mct11 HR. mct12 HR. mct17 HR. mct23 HR. mct22 HR. fr_done Hfr.
  Qed.

  (** __asan_memcpy's return (+0x255c): a0, ra, t5, t4, t3, t6, t2, a7 from frames 416, 408, 448, 112, 456, 464,
      480, 0; to iex_P *)
  Lemma iexh_mret : forall left f416, 0 <= left < 2 ^ 64 -> 0 <= f416 < 2 ^ 64 ->
    cell s6a_segs M (FA + 416) 8 f416 -> cell s6a_segs M (FA + 408) 8 (S + 8) ->
    cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 112) 8 left ->
    cell s6a_segs M (FA + 456) 8 (S + 28) -> cell s6a_segs M (FA + 464) 8 (S + 108) ->
    cell s6a_segs M (FA + 480) 8 (S + 56) -> cell s6a_segs M FA 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iexh_RM) M s6a_rom) (mkst R' (zw iex_P) M s6a_rom)
      /\ getr R' 10 = zw f416 /\ getr R' 1 = zw (S + 8) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 17 = zw ((S + 108) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 7; 10; 17; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof.
    intros left f416 Hl Hf C416 C408 C448 C112 C456 C464 C480 C0. pre. unfold iexh_RM, iex_P.
    symexF s6a_segs iexP_C 20%nat (@nil bool)
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(9, EVar 32%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^60)]
      NoRegions [FA; f416; S + 8; (S + 8) / 2 ^ 3 + 2147450880; left; S + 28; S + 108; S + 56;
                 (S + 108) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x255c))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- exists (_ : bvmap 5 word), _ => fail | |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MRET" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|]. split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|]. split; [rg HR (31%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|]. split; [rg HR (17%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Arm.
End FXG.
