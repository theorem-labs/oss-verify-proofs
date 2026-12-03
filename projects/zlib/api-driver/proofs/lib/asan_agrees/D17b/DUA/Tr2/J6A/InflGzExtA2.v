(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExtA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the EXTRA arm,           ): EXTRA's walks with no header record after the bytes
   are taken, from the join +0x2620 (InflGzExtA1.iex_cpy), the twins of       's J6U/InflGzExt2 / Ext3:
   - flags' shadow again (s6), FHCRC (2), s6 := frame 456: iex_xnoh (clear) and iex_xnow (set, wrap & 4 = 0) go to
     +0x26d4; iex_xcrc (set, wrap & 4 set) saves t0 / ra / t5 at frames 8 / 16 / 240, next at frame 496, and calls
     crc32(check, next, s11); iex_xret is crc32's return: check := the result, then the reloads, to +0x26d4;
   - from +0x26d4: length's shadow (t0), next += copy, have -= copy, length -= copy (stored): iex_upd0 (the new length
     is 0: the tail, length := 0, mode := NAME, into NAME's code) and iex_updl (not 0: +0x4a3c, inf_leave).
   zlib 1.4 (mmap-port           ): s6 (x22) holds flags' shadow address from the arm; a7 (x17) length's shadow
   address; the crc kit keeps a7 at frame 0 and t4 at frame 112, next at frame 496, s10 := &check across the call
   (ra the return), s6 := &check's shadow address; crc32's return reloads a0, ra, t5, t4, t3, t6, t2, s10, a7. *)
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

(* the code points: after the header crc, crc32's return *)
Definition iex_U : Z := (addr! (AddrA.f_inflate + 0x2624)).
Definition iex_RC : Z := (addr! (AddrA.f_inflate + 0x25f0)).
Definition iexU_C : cfg := CFG [] [] [] [iex_U] [].
Definition iexK_C : cfg := CFG [] [] [] [AddrA.f_crc32] [].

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
    pose proof (ia_shadow_of_range (S + 108) ltac:(lia)) as R92;
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as RZ24;
    rewrite shadow_of_div in R8, R24, R48, R92, RZ24; unfold SHB in R8, R24, R48, R92, RZ24.
  Local Ltac prefl :=
    pre; assert (C25' : cell s6a_segs M (S + 28 + 1) 1 fb) by (replace (S + 28 + 1) with (S + 29) by lia; exact C25).
  (* a shadow address loaded from the frame as one value (s6 from 456, &next_out's from 368): fold its + 1 for sh_sep *)
  Local Ltac s6_sep :=
    match goal with
    | |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
        replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
    end.

  (** FHCRC clear (zlib 1.4): flags' shadow through s6, to +0x2624 *)
  Lemma iex_xnoh : getr R 22 = zw ((S + 28) / 2 ^ 3 + 2147450880) -> Z.land fb 2 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_P) M s6a_rom) (mkst R' (zw iex_U) M s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H22 FL0. prefl. unfold iex_P, iex_U.
    symexF s6a_segs iexU_C 30%nat [true; true]
      [RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (22, EAdd (EVar 35%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57)]
      NoRegions [FA; S + 28; fb; (S + 28) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x257c))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XNOH" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FHCRC set, wrap & 4 clear (zlib 1.4): to +0x2624 *)
  Lemma iex_xnow : forall wb, getr R 22 = zw ((S + 28) / 2 ^ 3 + 2147450880) -> 0 <= wb < 256 ->
    cell s6a_segs M (FA + 384) 8 (S + 16) -> cell s6a_segs M (S + 16) 1 wb ->
    Z.land fb 2 <> 0 -> Z.land wb 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_P) M s6a_rom) (mkst R' (zw iex_U) M s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros wb H22 Hwb C400 CW FL1 W0. prefl. unfold iex_P, iex_U.
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16; rewrite shadow_of_div in R16; unfold SHB in R16.
    symexF s6a_segs iexU_C 30%nat [true; false; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (22, EAdd (EVar 35%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 256)]
      NoRegions [FA; S + 28; fb; (S + 28) / 2 ^ 3; S + 16; wb] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x257c))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XNOW" G end.
    exists R'. split; [hms Hms|]. fr_done Hfr.
  Qed.

  (** FHCRC set, wrap & 4 set (zlib 1.4): a7 (length's shadow address) to frame 0, t4 to frame 112, s6 := &check's
      shadow address, next to frame 496, a1 := next, a2 := s7, s10 := &check, `jal crc32` (ra := the return) *)
  Lemma iex_xcrc : forall left wb ck x cp, getr R 22 = zw ((S + 28) / 2 ^ 3 + 2147450880) ->
    getr R 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    getr R 29 = zw left -> getr R 26 = zw x -> getr R 23 = zw cp ->
    0 <= left < 2 ^ 64 -> 0 <= wb < 256 -> 0 <= ck < 2 ^ 64 -> 0 <= x < 2 ^ 64 -> 0 <= cp < 2 ^ 31 ->
    cell s6a_segs M (FA + 384) 8 (S + 16) -> cell s6a_segs M (S + 16) 1 wb ->
    cell s6a_segs M (FA + 392) 8 (S + 40) -> cell s6a_segs M (S + 40) 8 ck ->
    (forall y : word, FA <= bv_unsigned y < FA + 8 -> M y <> None) ->
    (forall y : word, FA + 112 <= bv_unsigned y < FA + 120 -> M y <> None) ->
    (forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None) ->
    Z.land fb 2 <> 0 -> Z.land wb 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_P) M s6a_rom)
                 (mkst R' (zw AddrA.f_crc32)
                       (wbytes (wbytes (wbytes M (zw FA) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880)))
                                       (zw (FA + 112)) (Z_to_le_bytes 8 left))
                               (zw (FA + 496)) (Z_to_le_bytes 8 x)) s6a_rom)
      /\ getr R' 1 = zw iex_RC /\ getr R' 10 = zw ck /\ getr R' 11 = zw x /\ getr R' 12 = zw cp
      /\ getr R' 26 = zw (S + 40) /\ getr R' 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 22; 26]%bv = false -> getr R' q = getr R q).
  Proof.
    intros left wb ck x cp H22 H17 H30 H21 H27 Hl Hwb Hck Hx Hcp C400 CW C416 CK W0 W240 W496 FL1 W1.
    prefl. unfold iex_P, iex_RC.
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16; rewrite shadow_of_div in R16; unfold SHB in R16.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32; rewrite shadow_of_div in R32; unfold SHB in R32.
    symexF s6a_segs iexK_C 40%nat [true; false; true; false; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (ELit 0); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (28, EVar 33%nat); (21, ELit 2147450880); (22, EAdd (EVar 35%nat) (ELit 2147450880));
       (17, EAdd (EVar 40%nat) (ELit 2147450880)); (29, EVar 41%nat); (26, EVar 42%nat); (23, EVar 43%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 256); (38%nat, 2^48);
       (39%nat, 2^64); (40%nat, 2^57); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^31)]
      NoRegions [FA; S + 28; fb; (S + 28) / 2 ^ 3; S + 16; wb; S + 40; ck; (S + 108) / 2 ^ 3; left; x; cp]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x257c))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XCRC" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (22%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    fr_done Hfr.
  Qed.

  (** crc32's return with a0 = ck (zlib 1.4): &check's shadow through s6, check := ck (s10 = &check), then a0, ra,
      t5, t4, t3, t6, t2, s10 (next), a7 (length's shadow address) from the frame; to +0x2624 *)
  Lemma iex_xret : forall ck left x f432, getr R 10 = zw ck -> getr R 26 = zw (S + 40) ->
    getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> 0 <= ck < 2 ^ 64 -> 0 <= left < 2 ^ 64 -> 0 <= x < 2 ^ 64 ->
    0 <= f432 < 2 ^ 64 ->
    cell s6a_segs M (FA + 416) 8 f432 -> cell s6a_segs M (FA + 408) 8 (S + 8) ->
    cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 112) 8 left ->
    cell s6a_segs M (FA + 456) 8 (S + 28) -> cell s6a_segs M (FA + 464) 8 (S + 108) ->
    cell s6a_segs M (FA + 480) 8 (S + 56) -> cell s6a_segs M (FA + 496) 8 x ->
    cell s6a_segs M FA 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    (forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_RC) M s6a_rom)
                 (mkst R' (zw iex_U) (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 ck)) s6a_rom)
      /\ getr R' 10 = zw f432 /\ getr R' 1 = zw (S + 8) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 26 = zw x /\ getr R' 17 = zw ((S + 108) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 7; 10; 11; 17; 26; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof.
    intros ck left x f432 H10 H21 H22 Hck Hl Hx Hf C432 C424 C456 C240 C440 C472 C480 C496 C8 WS32.
    pre. unfold iex_RC, iex_U.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32; rewrite shadow_of_div in R32; unfold SHB in R32.
    symexF s6a_segs iexU_C 40%nat [true]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat); (26, EVar 34%nat);
       (22, EAdd (EVar 35%nat) (ELit 2147450880))]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^57); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 2^60);
       (39%nat, 2^64); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^48); (43%nat, 2^64); (44%nat, 2^60)]
      NoRegions [FA; ck; S + 40; (S + 40) / 2 ^ 3; f432; S + 8; (S + 8) / 2 ^ 3 + 2147450880; left; S + 28; S + 108;
                 S + 56; x; (S + 108) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x25f0))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XRET" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|]. split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|]. split; [rg HR (31%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|]. split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (17%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** from +0x2624, the new length 0 (zlib 1.4): next += copy, have -= copy, length := 0 (twice, its shadow through
      a7 and then frame 488), mode := NAME, to NAME *)
  Lemma iex_upd0 : forall len cp x have, getr R 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) -> getr R 31 = zw (S + 108) ->
    getr R 23 = zw cp -> getr R 26 = zw x -> getr R 27 = zw have -> getr R 1 = zw (S + 8) ->
    getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) ->
    0 < cp <= have -> have < 2 ^ 31 -> len = cp -> 0 <= x < 2 ^ 63 -> cell s6a_segs M (S + 108) 4 len ->
    cell s6a_segs M (FA + 472) 8 16209 -> cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) ->
    (forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_U) M s6a_rom)
                 (mkst R' (zw iex_N)
                       (wbytes (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (szwrap 32 (len - cp)))) (zw (S + 108))
                                       (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) s6a_rom)
      /\ getr R' 26 = zw (x + cp) /\ getr R' 27 = zw (have - cp)
      /\ (forall q, reg_in q [11; 12; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros len cp x have H5 H28 H27 H21 H24 H7 H22 Hcp Hh El Hx C92 C488 C504 WS8 WS92. pre. unfold iex_U, iex_N.
    symexF s6a_segs iexN_C 40%nat [true; true; true; true]
      [RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (17, EAdd (EVar 33%nat) (ELit 2147450880)); (31, EVar 34%nat);
       (23, EVar 35%nat); (26, EVar 36%nat); (27, EVar 37%nat); (1, EVar 38%nat); (30, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^57); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^48);
       (39%nat, 2^60); (40%nat, 2^32)]
      NoRegions [FA; (S + 108) / 2 ^ 3; S + 108; cp; x; have; S + 8; (S + 8) / 2 ^ 3 + 2147450880; len] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2624))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
    all: try s6_sep.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-UPD0" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    split; [rg HR (27%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia])|].
    fr_done Hfr.
  Qed.

  (** from +0x26d4, the new length not 0: next += copy, have -= copy, length -= copy, inf_leave with s11 = ret *)
  Lemma iex_updl : forall len cp x have rt, getr R 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    getr R 31 = zw (S + 108) -> getr R 23 = zw cp -> getr R 26 = zw x -> getr R 27 = zw have ->
    0 < cp <= have -> have < 2 ^ 31 -> cp < len < 2 ^ 32 -> 0 <= x < 2 ^ 63 -> 0 <= rt < 2 ^ 64 ->
    cell s6a_segs M (S + 108) 4 len -> cell s6a_segs M (FA + 288) 8 rt ->
    cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) ->
    (forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M y <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_U) M s6a_rom)
                 (mkst R' (zw pca_leave) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (szwrap 32 (len - cp)))) s6a_rom)
      /\ getr R' 26 = zw (x + cp) /\ getr R' 27 = zw (have - cp) /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 12; 26; 27; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros len cp x have rt H5 H28 H27 H21 H24 Hcp Hh Hl Hx Hrt C92 C296 C368 WS92. pre. unfold iex_U, pca_leave.
    symexF s6a_segs iexV_C 40%nat [true; false; true]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (17, EAdd (EVar 33%nat) (ELit 2147450880)); (31, EVar 34%nat);
       (23, EVar 35%nat); (26, EVar 36%nat); (27, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^57); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^31); (38%nat, 2^32);
       (39%nat, 2^64); (40%nat, 2^60)]
      NoRegions [FA; (S + 108) / 2 ^ 3; S + 108; cp; x; have; len; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2624))) M s6a_rom) R' HR Hfr Hms.
    all: try assumption. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: try (lazymatch goal with |- context [szwrap 32 _] => unfold szwrap; Z.div_mod_to_equations; lia end).
    all: try s6_sep.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-UPDL" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    split; [rg HR (27%bv : reg) ltac:(first [reflexivity | f_equal; unfold szwrap; Z.div_mod_to_equations; lia])|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Arm.
End FXG.
