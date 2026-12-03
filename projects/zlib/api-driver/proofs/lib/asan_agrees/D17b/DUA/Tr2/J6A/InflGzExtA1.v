(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExtA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the EXTRA arm,           ): EXTRA's walks with no header record (+0x1ff0), on the
   set-17 dsl ASan image, footprint form, the twins of       's J6U/InflGzExt1 / Ext2. At the arm: flags' shadow byte
   (s6 := S + 24's shadow address, t4 = S + 24), then flags' second byte (`lbu 1(t4)`), FEXTRA = 4:
   - iex_skip: FEXTRA clear: s6 := frame 456, the tail +0x2704: state->length := 0 (its shadow address from frame
     504, t3 = S + 92), mode := NAME (frame 488 - 23, through t2), on into NAME's code at +0x2734;
   - iex_zero0 / iex_zerol: FEXTRA set and copy = min(length, have) = 0 (t0 := length's shadow address, a2 := length,
     s11 := copy, s6 := frame 456): length = 0 goes the tail's way to NAME, length <> 0 (have = 0) to +0x4a3c
     (s11 := ret, &next_out's shadow) and inf_leave;
   - iex_cpy: FEXTRA set, copy <> 0, &head's shadow, head NULL: to the join +0x2620 (InflGzExtA2 goes on), with
     t0 = length's shadow address and s11 = copy (`lw` sign-extends length; copy = have when have <= length).
   zlib 1.4 (mmap-port           ): s6 := flags' shadow address at the arm and keeps it; length's shadow address
   comes from frame 488 into a7 (x17); copy is in s7 (x23); t5 / ra keep S + 8's shadow / S + 8; the tail +0x2654
   reads frame 488 again (no frame 448 reload); &head's shadow reads frame 504 (no x22). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)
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

(* the code points: the arm, NAME's arm (fall-through), the head-NULL join after the header buffer's copy *)
Definition iex_A : Z := (addr! (AddrA.f_inflate + 0x1f6c)).
Definition iex_N : Z := (addr! (AddrA.f_inflate + 0x2684)).
Definition iex_P : Z := (addr! (AddrA.f_inflate + 0x257c)).
Definition iexN_C : cfg := CFG [] [] [] [iex_N] [].
Definition iexP_C : cfg := CFG [] [] [] [iex_P] [].
Definition iexV_C : cfg := CFG [] [] [] [pca_leave] [].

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

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (S + 108) ltac:(lia)) as R92;
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as RZ24;
    rewrite shadow_of_div in R8, R24, R92, RZ24; unfold SHB in R8, R24, R92, RZ24.
  Local Ltac prefl :=
    pre; assert (C25' : cell s6a_segs M (S + 28 + 1) 1 fb) by (replace (S + 28 + 1) with (S + 29) by lia; exact C25).
  (* s6's shadow address comes from frame 456 as one value: fold its + 1 for sh_sep *)
  Local Ltac s6_sep :=
    replace ((S + 8) / 2 ^ 3 + 2147450880 + 1) with ((S + 8) / 2 ^ 3 + 2147450881) by lia; sh_sep.

  (** FEXTRA clear (zlib 1.4): s6 := flags' shadow address, the tail +0x2654: length := 0 (its shadow address from
      frame 488, t6 = S + 108), mode := NAME (472 - 23, through t5's shadow check and ra), on into NAME's code *)
  Lemma iex_skip : getr R 31 = zw (S + 108) -> getr R 1 = zw (S + 8) ->
    getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 472) 8 16209 ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M y <> None) -> Z.land fb 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom)
                 (mkst R' (zw iex_N) (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0))
                                             (zw (S + 8)) (Z_to_le_bytes 4 16186)) s6a_rom)
      /\ getr R' 22 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H28 H7 H30 C488 C504 WS8 WS92 FL0. prefl. unfold iex_A, iex_N.
    symexF s6a_segs iexN_C 30%nat [true; true; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (1, EVar 37%nat);
       (30, EAdd (EVar 38%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^57)]
      NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; S + 8; (S + 8) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: try s6_sep.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.

  (** FEXTRA set, length = 0 (zlib 1.4): copy = 0, length = 0: the tail, mode := NAME, to NAME's code *)
  Lemma iex_zero0 : forall have, getr R 31 = zw (S + 108) -> getr R 1 = zw (S + 8) -> getr R 27 = zw have ->
    getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) ->
    0 <= have < 2 ^ 31 -> cell s6a_segs M (S + 108) 4 0 -> cell s6a_segs M (FA + 472) 8 16209 ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M y <> None) -> Z.land fb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom)
                 (mkst R' (zw iex_N) (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0))
                                             (zw (S + 8)) (Z_to_le_bytes 4 16186)) s6a_rom)
      /\ getr R' 22 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 12; 17; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have H28 H7 H24 H30 Hh C92 C488 C504 WS8 WS92 FL1. prefl. unfold iex_A, iex_N.
    destruct (Z.eq_dec have 0) as [Hh0 | Hh1].
    - symexF s6a_segs iexN_C 40%nat [true; false; true; false; true; true; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
         RVal (ELit 16209)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (1, EVar 37%nat);
         (30, EAdd (EVar 38%nat) (ELit 2147450880)); (27, EVar 39%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^57);
         (39%nat, 2^31)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; S + 8; (S + 8) / 2 ^ 3; have] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try s6_sep.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z00" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      fr_done Hfr.
    - symexF s6a_segs iexN_C 40%nat [true; false; true; true; true; true; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
         RVal (ELit 16209)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (1, EVar 37%nat);
         (30, EAdd (EVar 38%nat) (ELit 2147450880)); (27, EVar 39%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^57);
         (39%nat, 2^31)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; S + 8; (S + 8) / 2 ^ 3; have] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try s6_sep.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z01" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      fr_done Hfr.
  Qed.

  (** FEXTRA set, have = 0, length <> 0 (zlib 1.4): copy = 0, to +0x48c0 (s7 := ret, &next_out's shadow) and
      inf_leave *)
  Lemma iex_zerol : forall len rt, getr R 31 = zw (S + 108) -> getr R 27 = zw 0 -> 0 < len < 2 ^ 32 ->
    cell s6a_segs M (S + 108) 4 len -> 0 <= rt < 2 ^ 64 -> cell s6a_segs M (FA + 288) 8 rt ->
    cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) -> Z.land fb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 12; 17; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros len rt H28 H24 Hl C92 Hrt C296 C368 C504 FL1. prefl. unfold iex_A, pca_leave.
    symexF s6a_segs iexV_C 40%nat [true; false; true; false; true; false; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^32); (38%nat, 2^64);
       (39%nat, 2^60)]
      NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; len; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    (* `lw` sign-extends length: a2 is szwrap 32 len, not 0, never below have = 0 *)
    all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZL" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** FEXTRA set, copy <> 0, head NULL (zlib 1.4): &head's shadow from frame 504, to the join +0x257c with
      a7 = length's shadow address, s7 = copy, s6 = flags' shadow address *)
  Lemma iex_cpy : forall have len copy, getr R 31 = zw (S + 108) -> getr R 27 = zw have ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> getr R 7 = zw (S + 56) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> cell s6a_segs M (S + 108) 4 len -> cell s6a_segs M (S + 56) 8 0 ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) -> copy = (if have <? len then have else len) -> copy <> 0 ->
    Z.land fb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw iex_P) M s6a_rom)
      /\ getr R' 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) /\ getr R' 23 = zw copy
      /\ getr R' 22 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 12; 14; 17; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have len copy H28 H24 C504 H31 Hh Hl C92 C48 C488 Ec Hc FL1. prefl. unfold iex_A, iex_P.
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48; rewrite shadow_of_div in R48; unfold SHB in R48.
    destruct (Z.ltb_spec len have) as [Lt | Ge].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      symexF s6a_segs iexP_C 40%nat [true; false; true; true; false; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (ELit 0)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
         (7, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^57); (40%nat, 2^48)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CPY0" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (23%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia])|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). subst copy.
      symexF s6a_segs iexP_C 40%nat [true; false; true; false; false; true; true]
        [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (ELit 0)]
        [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (31, EVar 36%nat); (27, EVar 37%nat);
         (7, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^57); (40%nat, 2^48)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; (S + 56) / 2 ^ 3; S + 56] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1f6c))) M s6a_rom) R' HR Hfr Hms.
      all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CPY1" G end.
      exists R'. split; [hms Hms|].
      split; [rg HR (17%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (23%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
      split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.
End Arm.
End FXG.
