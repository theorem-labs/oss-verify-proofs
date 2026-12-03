(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzComA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the COMMENT arm,           ): COMMENT's walks around its loop (+0x29ac), on the
   set-17 dsl ASan image, footprint form. At the arm: flags' shadow byte (t4 = S + 24, a3 keeps its shadow address),
   then flags' second byte (`lbu 1(t4)`), FCOMMENT = 16:
   - icm_skip0 / icm_skiph: FCOMMENT clear; &head's shadow (ra); head NULL, or head->comment := NULL (+0x29fc); then
     mode := HCRC (frame 488 - 21, through t2) and on into HCRC's code at +0x2c0c;
   - icm_dry: FCOMMENT set, have = 0: +0x4a3c (s11 := ret, &next_out's shadow), inf_leave;
   - icm_entry: FCOMMENT set, have <> 0: left to frame 240 (t5 := t2), s11 := 0, a4 := have, a2 := 1, a1 := next, next
     to frame 496: the loop's head (InflGzComA1);
   - from the loop's exit +0x2b3c: flags' shadow again, FHCRC (2): icm_xnoh (clear) and icm_xnow (set, wrap & 4 = 0)
     go to the join +0x2be4 with t2 := S + 8 and t5 := left; icm_xcrc (set, wrap & 4 set) saves ra at frame 16,
     check's shadow address at frame 504, and calls crc32(check, frame 496, s11); icm_xret is crc32's return: check :=
     the result, then a0, t2, t5, t4, t3, t6, ra reloaded;
   - icm_fin0: the byte was 0: have -= copy (subw), s6 := frame 456, mode := HCRC, on into +0x2c0c;
   - icm_finl: the byte was not 0: have -= copy, s11 := ret, s6 := frame 456, &next_out's shadow, inf_leave.
   zlib 1.4 (mmap-port           , f_inflate + 0x28f4 ..): no register holds (S + 56) >> 3 (frame 504 does); t4 keeps
   left, ra keeps S + 8 and t5 its shadow through the whole arm; the byte is in s6 (x22), the count in s7 (x23), ret
   is reloaded into s7 from frame 288. So icm_skip0 / icm_skiph read frame 504; icm_entry stores only next (frame
   496); icm_xnoh / icm_xnow reload nothing; icm_xcrc saves t4 to frame 112 and the return address is in ra;
   icm_xret reloads a0, ra, t5, t4, t3, t6, t2; icm_fin0 / icm_finl test s6. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1.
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

(* the code points: the arm, HCRC's arm (fall-through), the join after the header crc, crc32's return *)
Definition icm_A : Z := (addr! (AddrA.f_inflate + 0x28f4)).
Definition icm_H : Z := (addr! (AddrA.f_inflate + 0x2b4c)).
Definition icm_J : Z := (addr! (AddrA.f_inflate + 0x2b28)).
Definition icm_RC : Z := (addr! (AddrA.f_inflate + 0x2af4)).
Definition icmH_C : cfg := CFG [] [] [] [icm_H] [].
Definition icmJ_C : cfg := CFG [] [] [] [icm_J] [].
Definition icmL_C : cfg := CFG [] [] [] [icm_L] [].
Definition icmV_C : cfg := CFG [] [] [] [pca_leave] [].
Definition icmK_C : cfg := CFG [] [] [] [AddrA.f_crc32] [].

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
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as RZ24;
    rewrite shadow_of_div in R8, R24, R48, RZ24; unfold SHB in R8, R24, R48, RZ24.
  Local Ltac prefl :=
    pre; assert (C25' : cell s6a_segs M (S + 28 + 1) 1 fb) by (replace (S + 28 + 1) with (S + 29) by lia; exact C25).

  (** FCOMMENT clear, head NULL: mode := HCRC, to HCRC's code *)
  Lemma icm_skip0 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> getr R 7 = zw (S + 56) ->
    getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) -> getr R 1 = zw (S + 8) ->
    cell s6a_segs M (S + 56) 8 0 -> cell s6a_segs M (FA + 472) 8 16209 ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None) -> Z.land fb 16 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_A) M s6a_rom)
                 (mkst R' (zw icm_H) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16188)) s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros C504 H31 H22 H7 C48 C488 WS8 FL0. prefl. unfold icm_A, icm_H.
    symexF s6a_segs icmH_C 30%nat [true; false; true; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
       RVal (ELit 16209)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (7, EVar 36%nat);
       (30, EAdd (EVar 37%nat) (ELit 2147450880)); (1, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^57); (38%nat, 2^48)]
      NoRegions [FA; S + 28; fb; (S + 56) / 2 ^ 3; S + 56; (S + 8) / 2 ^ 3; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x28f4))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SK0" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FCOMMENT clear, head H: head->comment := NULL, mode := HCRC, to HCRC's code *)
  Lemma icm_skiph : forall H, cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> getr R 7 = zw (S + 56) ->
    getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) -> getr R 1 = zw (S + 8) ->
    0 < H -> H mod 8 = 0 -> LayoutA.amem_rng H 80 -> shz0 s6a_segs M H 80 ->
    H + 80 <= FA \/ FA + 640 <= H -> H + 80 <= S \/ S + 7176 <= H ->
    cell s6a_segs M (S + 56) 8 H -> cell s6a_segs M (FA + 472) 8 16209 ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None) ->
    (forall y : word, H + 56 <= bv_unsigned y < H + 64 -> M y <> None) ->
    rng RNG H 80 -> rng RNG (H / 2 ^ 3 + 2147450880) 10 -> Z.land fb 16 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_A) M s6a_rom)
                 (mkst R' (zw icm_H) (wbytes (wbytes M (zw (H + 56)) (Z_to_le_bytes 8 0))
                                             (zw (S + 8)) (Z_to_le_bytes 4 16188)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H C504 H31 H22 H7 HH0 HHa AmH ZH DHF DHS C48 C488 WS8 WH RH RHs FL0. prefl. unfold icm_A, icm_H.
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - AmH; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmH; lia).
    pose proof (ia_shadow_of_range (H + 56) ltac:(lia)) as RH56; rewrite shadow_of_div in RH56; unfold SHB in RH56.
    symexF s6a_segs icmH_C 30%nat [true; false; true; false; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (7, EVar 36%nat);
       (30, EAdd (EVar 37%nat) (ELit 2147450880)); (1, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^57); (38%nat, 2^48);
       (39%nat, 2^47)]
      NoRegions [FA; S + 28; fb; (S + 56) / 2 ^ 3; S + 56; (S + 8) / 2 ^ 3; S + 8; H] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x28f4))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKH" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FCOMMENT set, have = 0: to inf_leave with s11 = ret *)
  Lemma icm_dry : forall rt, getr R 27 = zw 0 -> 0 <= rt < 2 ^ 64 -> cell s6a_segs M (FA + 288) 8 rt ->
    cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) -> Z.land fb 16 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 23 = zw rt /\ (forall q, reg_in q [11; 13; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros rt H24 Hrt C296 C368 FL1. prefl. unfold icm_A, pca_leave.
    symexF s6a_segs icmV_C 30%nat [true; true; false; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (27, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^60)]
      NoRegions [FA; S + 28; fb; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x28f4))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** FCOMMENT set, have <> 0: to the loop's head with k = 0. zlib 1.4: left stays in t4 (no frame store at the
      entry), s7 := 0, a4 := have, a2 := 1, a1 := next, next to frame 496 *)
  Lemma icm_entry : forall x have, getr R 26 = zw x -> getr R 27 = zw have -> 0 <= x < 2 ^ 64 -> 0 < have < 2 ^ 31 ->
    (forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None) -> Z.land fb 16 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_A) M s6a_rom)
                 (mkst R' (zw icm_L) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x)) s6a_rom)
      /\ getr R' 11 = zw x /\ getr R' 12 = zw 1 /\ getr R' 13 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ getr R' 14 = zw have /\ getr R' 23 = zw 0
      /\ (forall q, reg_in q [11; 12; 13; 14; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros x have H21 H24 Hx Hh W496 FL1. prefl. unfold icm_A, icm_L.
    symexF s6a_segs icmL_C 30%nat [true; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (26, EVar 35%nat); (27, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^31)]
      NoRegions [FA; S + 28; fb; x; have] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x28f4))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ENT" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (13%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    split; [rg HR (14%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.mod_small by lia; lia])|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** from the loop's exit, FHCRC clear: to the join (zlib 1.4: nothing reloaded, t4 = left throughout) *)
  Lemma icm_xnoh : getr R 13 = zw ((S + 28) / 2 ^ 3 + 2147450880) -> Z.land fb 2 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_X) M s6a_rom) (mkst R' (zw icm_J) M s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H13 FL0. prefl. unfold icm_X, icm_J.
    symexF s6a_segs icmJ_C 30%nat [true; true]
      [RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (13, EAdd (EVar 35%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57)]
      NoRegions [FA; S + 28; fb; (S + 28) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2a88))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XNOH" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FHCRC set, wrap & 4 clear: to the join (a3 := &wrap) *)
  Lemma icm_xnow : forall wb, getr R 13 = zw ((S + 28) / 2 ^ 3 + 2147450880) -> 0 <= wb < 256 ->
    cell s6a_segs M (FA + 384) 8 (S + 16) -> cell s6a_segs M (S + 16) 1 wb ->
    Z.land fb 2 <> 0 -> Z.land wb 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_X) M s6a_rom) (mkst R' (zw icm_J) M s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros wb H13 Hwb C400 CW FL1 W0. prefl. unfold icm_X, icm_J.
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16; rewrite shadow_of_div in R16; unfold SHB in R16.
    symexF s6a_segs icmJ_C 30%nat [true; false; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (13, EAdd (EVar 35%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 256)]
      NoRegions [FA; S + 28; fb; (S + 28) / 2 ^ 3; S + 16; wb] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2a88))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XNOW" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FHCRC set, wrap & 4 set (zlib 1.4): left (t4) to frame 112, check's shadow address to frame 488,
      `jal crc32` (ra := the return) with a0 = check, a1 = frame 496, a2 = s7 (the copy count) *)
  Lemma icm_xcrc : forall left wb ck x cp, getr R 13 = zw ((S + 28) / 2 ^ 3 + 2147450880) -> getr R 29 = zw left ->
    getr R 23 = zw cp ->
    0 <= left < 2 ^ 64 -> 0 <= wb < 256 -> 0 <= ck < 2 ^ 64 -> 0 <= x < 2 ^ 64 -> 0 <= cp < 2 ^ 31 ->
    cell s6a_segs M (FA + 384) 8 (S + 16) -> cell s6a_segs M (S + 16) 1 wb ->
    cell s6a_segs M (FA + 392) 8 (S + 40) -> cell s6a_segs M (S + 40) 8 ck -> cell s6a_segs M (FA + 496) 8 x ->
    (forall y : word, FA + 112 <= bv_unsigned y < FA + 120 -> M y <> None) ->
    (forall y : word, FA + 488 <= bv_unsigned y < FA + 496 -> M y <> None) ->
    Z.land fb 2 <> 0 -> Z.land wb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_X) M s6a_rom)
                 (mkst R' (zw AddrA.f_crc32)
                       (wbytes (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 left))
                               (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 40) / 2 ^ 3 + 2147450880))) s6a_rom)
      /\ getr R' 1 = zw icm_RC /\ getr R' 10 = zw ck /\ getr R' 11 = zw x /\ getr R' 12 = zw cp
      /\ (forall q, reg_in q [1; 10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros left wb ck x cp H13 H30 H27 Hl Hwb Hck Hx Hcp C400 CW C416 CK C496 W240 W488 FL1 W1.
    prefl. unfold icm_X, icm_RC.
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16; rewrite shadow_of_div in R16; unfold SHB in R16.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32; rewrite shadow_of_div in R32; unfold SHB in R32.
    symexF s6a_segs icmK_C 40%nat [true; false; true; false; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (13, EAdd (EVar 36%nat) (ELit 2147450880));
       (29, EVar 35%nat); (23, EVar 43%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^64); (36%nat, 2^57); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 256); (40%nat, 2^48); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^31)]
      NoRegions [FA; S + 28; fb; left; (S + 28) / 2 ^ 3; S + 8; S + 16; wb; S + 40; ck; x; cp]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2a88))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XCRC" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** crc32's return with a0 = ck: check := ck, then a0, ra, t5, t4, t3, t6, t2 from the frame; to the join *)
  Lemma icm_xret : forall ck left f432, getr R 10 = zw ck -> 0 <= ck < 2 ^ 64 -> 0 <= left < 2 ^ 64 ->
    0 <= f432 < 2 ^ 64 ->
    cell s6a_segs M (FA + 488) 8 ((S + 40) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 392) 8 (S + 40) ->
    cell s6a_segs M (FA + 416) 8 f432 -> cell s6a_segs M (FA + 408) 8 (S + 8) -> cell s6a_segs M (FA + 112) 8 left ->
    cell s6a_segs M (FA + 456) 8 (S + 28) -> cell s6a_segs M (FA + 464) 8 (S + 108) ->
    cell s6a_segs M (FA + 480) 8 (S + 56) -> cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880) ->
    (forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_RC) M s6a_rom)
                 (mkst R' (zw icm_J) (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 ck)) s6a_rom)
      /\ getr R' 10 = zw f432 /\ getr R' 1 = zw (S + 8) /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [30; 1; 10; 11; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof.
    intros ck left f432 H10 Hck Hl Hf C504 C416 C432 C424 C240 C440 C472 C480 C448 WS32. pre. unfold icm_RC, icm_J.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32; rewrite shadow_of_div in R32; unfold SHB in R32.
    symexF s6a_segs icmJ_C 40%nat [true]
      [RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 42%nat); RVal (EVar 39%nat); RVal (EVar 33%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^64); (38%nat, 2^48);
       (39%nat, 2^64); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^60)]
      NoRegions [FA; S + 28; ck; (S + 40) / 2 ^ 3 + 2147450880; S + 40; f432; S + 8; left; S + 108; S + 56;
                 (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2af4))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XRET" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** the join, the byte (s6) 0: have -= copy (s7), mode := HCRC through t5's shadow check and ra, to HCRC's code *)
  Lemma icm_fin0 : forall have cp, getr R 22 = zw 0 -> getr R 27 = zw have -> getr R 23 = zw cp ->
    getr R 1 = zw (S + 8) -> getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) -> 0 <= cp <= have -> have < 2 ^ 31 ->
    cell s6a_segs M (FA + 472) 8 16209 ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_J) M s6a_rom)
                 (mkst R' (zw icm_H) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16188)) s6a_rom)
      /\ getr R' 27 = zw (have - cp)
      /\ (forall q, reg_in q [11; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have cp H22 H24 H27 H7 H30 Hcp Hh C488 WS8. pre. unfold icm_J, icm_H.
    symexF s6a_segs icmH_C 30%nat [true; true]
      [RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (22, ELit 0); (27, EVar 33%nat); (23, EVar 34%nat);
       (30, EVar 35%nat); (1, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^60); (36%nat, 2^48)]
      NoRegions [FA; have; cp; (S + 8) / 2 ^ 3 + 2147450880; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2b28))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FIN0" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (27%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    fr_done Hfr.
  Qed.

  (** the join, the byte (s6) not 0: have -= copy, s7 := ret, inf_leave *)
  Lemma icm_finl : forall have cp b rt, getr R 22 = zw b -> getr R 27 = zw have -> getr R 23 = zw cp ->
    0 < b < 256 -> 0 <= cp <= have -> have < 2 ^ 31 -> 0 <= rt < 2 ^ 64 ->
    cell s6a_segs M (FA + 288) 8 rt -> cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icm_J) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 27 = zw (have - cp) /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 27; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have cp b rt H22 H24 H27 Hb Hcp Hh Hrt C296 C368. pre. unfold icm_J, pca_leave.
    symexF s6a_segs icmV_C 30%nat [false; true]
      [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (22, EVar 35%nat); (27, EVar 33%nat); (23, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 256); (36%nat, 2^64); (37%nat, 2^60)]
      NoRegions [FA; have; cp; b; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2b28))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FINL" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (27%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Arm.
End FXG.
