(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzNamA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the NAME arm,           ): NAME's byte loop on the set-17 dsl ASan image,
   footprint form: InflGzComA1 at -0x278 (head->name at H + 40, name_max at H + 48), the twin of       's
   J6U/InflGzName1. At the loop's head +0x27b4: s5 = a1 = next + k, a2 = k + 1, a4 = have, s11 = k; t5 = S + 8
   (left is at frame 240), t2 and s6 free. One trip:
   - inm_pre: the byte's shadow (0, or the partial-granule `blt`), then &head's shadow (ra = (S + 48) >> 3); a5 := k + 1;
   - inm_b0 / inm_bn / inm_bm / inm_bs, from +0x27d8 to +0x2860: head NULL; head->name NULL; length >= name_max;
     the two stores (state->length := length + 1, then the byte at name + length, its shadow 0 or a partial
     granule). Each reads the byte into s6;
   - inm_tail: s5 + 1, s11 + 1; out to +0x28c4 on a 0 byte or k + 1 = have, else back to the head. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdCom1.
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

(* the code points: the loop's head, the body after the two shadow checks, the tail, the exit *)
Definition inm_L : Z := (addr! (AddrA.f_inflate + 0x2700)).
Definition inm_B : Z := (addr! (AddrA.f_inflate + 0x2728)).
Definition inm_T : Z := (addr! (AddrA.f_inflate + 0x27b4)).
Definition inm_X : Z := (addr! (AddrA.f_inflate + 0x2818)).
Definition inmB_C : cfg := CFG [] [] [] [inm_B] [].
Definition inmT_C : cfg := CFG [] [] [] [inm_T] [].
Definition inmLX_C : cfg := CFG [] [] [] [inm_L; inm_X] [].

(** the byte's shadow and &head's shadow *)
(* zlib 1.4 (mmap-port           ,       's InflGzHdA2 ZH pattern): no 1.4 register holds (S + 56) >> 3; the loop
   reloads it from frame 504 (`ld a2,504(s1)` at +0x2714) for &head's shadow check. So the section takes FA (s1 = FA),
   frame 504's cell and the frame footprint, where 1.3.1 had x22. *)
Section Pre.
  Variables (M : word -> option byte) (R : bvmap 5 word) (y k1 S P L FA : Z).
  Hypothesis H11 : getr R 11 = zw y.
  Hypothesis H12 : getr R 12 = zw k1.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hk1 : 0 <= k1 < 2 ^ 32.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hy : P <= y < P + L.
  Hypothesis Zp : shz s6a_segs M P L.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Lemma inm_pre :
    exists R', mstepsF s6a_segs RNG (mkst R (zw inm_L) M s6a_rom) (mkst R' (zw inm_B) M s6a_rom)
      /\ getr R' 15 = zw k1 /\ (forall q, reg_in q [12; 15; 16]%bv = false -> getr R' q = getr R q).
  Proof.
    unfold SHB in H25.
    pose proof (ia_shadow_of_range y ltac:(lia)) as Ry; rewrite shadow_of_div in Ry; unfold SHB in Ry.
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48; rewrite shadow_of_div in R48; unfold SHB in R48.
    unfold inm_L, inm_B.
    destruct (sh_byte s6a_segs M P L y Zp HP HL ltac:(lia) Hy) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs inmB_C 20%nat [false; true] [RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0)]
        [(11, EVar 32%nat); (12, EVar 33%nat); (9, EVar 35%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^32); (34%nat, 2^57); (35%nat, 2^59)]
        NoRegions [y; k1; (S + 56) / 2 ^ 3; FA] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2700))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRE0" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (15%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
    - pose proof (addr_slow1 y k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs inmB_C 20%nat [true; true; true] [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (ELit 0)]
        [(11, EVar 32%nat); (12, EVar 33%nat); (9, EVar 36%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^32); (34%nat, 2^57); (35%nat, 8); (36%nat, 2^59)]
        NoRegions [y; k1; (S + 56) / 2 ^ 3; k; FA] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2700))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRE1" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (15%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.
End Pre.

(** the body: head, the byte, and the record's reads and stores *)
Section Body.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S y b P L : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H21 : getr R 26 = zw y.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hy : P <= y < P + L.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Cy : cell s6a_segs M y 1 b.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpP : rng RNG P L.

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48; rewrite shadow_of_div in R48; unfold SHB in R48;
    pose proof (ia_shadow_of_range (S + 108) ltac:(lia)) as R92; rewrite shadow_of_div in R92; unfold SHB in R92.

  (** head NULL *)
  Lemma inm_b0 : cell s6a_segs M (S + 56) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw inm_B) M s6a_rom) (mkst R' (zw inm_T) M s6a_rom)
      /\ getr R' 22 = zw b /\ (forall q, reg_in q [5; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros C48. pre. unfold inm_B, inm_T.
    symexF s6a_segs inmT_C 20%nat [true] [RVal (ELit 0); RVal (EVar 34%nat)]
      [(7, EVar 32%nat); (26, EVar 33%nat)]
      [(32%nat, 2^48); (33%nat, 2^47); (34%nat, 256)]
      NoRegions [S + 56; y; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2728))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-B0" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  Variable H : Z.
  Hypothesis HH0 : 0 < H.
  Hypothesis HHa : H mod 8 = 0.
  Hypothesis HH47 : H + 80 <= 2 ^ 47.
  Hypothesis ZH : shz0 s6a_segs M H 80.
  Hypothesis C48 : cell s6a_segs M (S + 56) 8 H.
  Hypothesis RH : rng RNG H 80.
  Hypothesis RHs : rng RNG (H / 2 ^ 3 + 2147450880) 10.

  Local Ltac preh :=
    pre;
    pose proof (ia_shadow_of_range (H + 40) ltac:(lia)) as Rn40; rewrite shadow_of_div in Rn40; unfold SHB in Rn40;
    pose proof (ia_shadow_of_range (H + 48) ltac:(lia)) as Rn48; rewrite shadow_of_div in Rn48; unfold SHB in Rn48.

  (** head->name NULL *)
  Lemma inm_bn : cell s6a_segs M (H + 40) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw inm_B) M s6a_rom) (mkst R' (zw inm_T) M s6a_rom)
      /\ getr R' 22 = zw b /\ (forall q, reg_in q [5; 12; 16; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Cn40. preh. unfold inm_B, inm_T.
    symexF s6a_segs inmT_C 20%nat [false; true; true]
      [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0)]
      [(7, EVar 32%nat); (26, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 2^47); (34%nat, 256); (35%nat, 2^47)]
      NoRegions [S + 56; y; b; H] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2728))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BN" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  Variables (p len mx : Z).
  Hypothesis Hp : 0 < p < 2 ^ 63.
  Hypothesis Hlen : 0 <= len < 2 ^ 32.
  Hypothesis Hmx : 0 <= mx < 2 ^ 31.
  Hypothesis Cn40 : cell s6a_segs M (H + 40) 8 p.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3).
  (* zlib 1.4 (mmap-port): the body reloads t2 from frame 480 (`ld t2,480(s1)` at +0x2784), which holds S + 56 *)
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C92 : cell s6a_segs M (S + 108) 4 len.
  Hypothesis Cn48 : cell s6a_segs M (H + 48) 4 mx.

  (** length >= name_max: no store *)
  Lemma inm_bm : mx <= len ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw inm_B) M s6a_rom) (mkst R' (zw inm_T) M s6a_rom)
      /\ getr R' 22 = zw b /\ (forall q, reg_in q [5; 6; 12; 16; 17; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hge. preh. unfold inm_B, inm_T.
    pose proof (InflHdCom1.szw_le_mono mx len ltac:(lia) ltac:(lia)) as Hsz.
    rewrite (szwrap32_small mx), (Z.mod_small mx) in Hsz by lia.
    symexF s6a_segs inmT_C 30%nat [false; true; false; false; false; true]
      [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 32%nat)]
      [(7, EVar 32%nat); (26, EVar 33%nat); (21, ELit 2147450880); (9, EVar 40%nat); (31, EVar 41%nat)]
      [(32%nat, 2^48); (33%nat, 2^47); (34%nat, 256); (35%nat, 2^47); (36%nat, 2^63); (37%nat, 2^57);
       (38%nat, 2^32); (39%nat, 2^31); (40%nat, 2^59); (41%nat, 2^48)]
      NoRegions [S + 56; y; b; H; p; (S + 108) / 2 ^ 3; len; mx; FA; S + 108] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2728))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Hsz.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BM" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  Variable LB : Z.
  Hypothesis HpB : p + LB <= 2 ^ 47.
  Hypothesis Hlb : len < LB.
  Hypothesis ZB : shz s6a_segs M p LB.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmB : LayoutA.amem_rng p LB.
  Hypothesis WB : forall x : word, p <= bv_unsigned x < p + LB -> M x <> None.
  Hypothesis WS92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis RB : rng RNG p LB.
  Hypothesis RBs : rng RNG (p / 2 ^ 3 + 2147450880) ((p + LB - 1) / 2 ^ 3 - p / 2 ^ 3 + 1).

  (** length < name_max: state->length := length + 1, name[length] := the byte *)
  Lemma inm_bs : len < mx ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw inm_B) M s6a_rom)
                 (mkst R' (zw inm_T)
                       (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + 1))) (zw (p + len)) (Z_to_le_bytes 1 b))
                       s6a_rom)
      /\ getr R' 22 = zw b /\ (forall q, reg_in q [5; 6; 12; 16; 17; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hlt. preh. unfold inm_B, inm_T.
    pose proof (ia_shadow_of_range (p + len) ltac:(lia)) as Rpl; rewrite shadow_of_div in Rpl; unfold SHB in Rpl.
    destruct (sh_byte s6a_segs M p LB (p + len) ZB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs inmT_C 40%nat [false; true; false; false; false; false; false; false]
        [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 32%nat); RVal (ELit 0)]
        [(7, EVar 32%nat); (26, EVar 33%nat); (21, ELit 2147450880); (9, EVar 40%nat); (31, EVar 41%nat)]
        [(32%nat, 2^48); (33%nat, 2^47); (34%nat, 256); (35%nat, 2^47); (36%nat, 2^47); (37%nat, 2^57);
         (38%nat, 2^31); (39%nat, 2^31); (40%nat, 2^59); (41%nat, 2^48)]
        NoRegions [S + 56; y; b; H; p; (S + 108) / 2 ^ 3; len; mx; FA; S + 108] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2728))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BS0" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
    - pose proof (addr_slow1 (p + len) k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs inmT_C 40%nat [false; true; false; false; false; false; false; true; true]
        [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
         RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 32%nat); RVal (EVar 42%nat)]
        [(7, EVar 32%nat); (26, EVar 33%nat); (21, ELit 2147450880); (9, EVar 40%nat); (31, EVar 41%nat)]
        [(32%nat, 2^48); (33%nat, 2^47); (34%nat, 256); (35%nat, 2^47); (36%nat, 2^47); (37%nat, 2^57);
         (38%nat, 2^31); (39%nat, 2^31); (40%nat, 2^59); (41%nat, 2^48); (42%nat, 8)]
        NoRegions [S + 56; y; b; H; p; (S + 108) / 2 ^ 3; len; mx; FA; S + 108; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2728))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BS1" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.
End Body.

(** the tail: s5 + 1, s11 + 1; out on a 0 byte or k + 1 = have *)
Lemma inm_tail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (y k have b : Z),
  getr R 26 = zw y -> getr R 11 = zw y -> getr R 23 = zw k -> getr R 22 = zw b -> getr R 15 = zw (k + 1) ->
  getr R 14 = zw have -> 0 <= y < 2 ^ 47 -> 0 <= k < have -> have < 2 ^ 31 -> 0 <= b < 256 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw inm_T) M s6a_rom)
               (mkst R' (zw (if negb (b =? 0) && (k + 1 <? have) then inm_L else inm_X)) M s6a_rom)
    /\ getr R' 26 = zw (y + 1) /\ getr R' 23 = zw (k + 1)
    /\ (negb (b =? 0) && (k + 1 <? have) = true -> getr R' 11 = zw (y + 1) /\ getr R' 12 = zw (k + 2))
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R y k have b H21 H11 H27 H22 H15 H14 Hy Hk Hh Hb. unfold inm_T, inm_L, inm_X.
  destruct (Z.eqb_spec b 0) as [B0 | B1]; cbn [negb andb].
  - subst b. symexF s6a_segs inmLX_C 20%nat [true] (@nil (option expr))
      [(26, EVar 32%nat); (11, EVar 32%nat); (23, EVar 33%nat); (22, ELit 0); (15, EVar 34%nat); (14, EVar 35%nat)]
      [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31)]
      NoRegions [y; k; k + 1; have] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x27b4))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0" G end.
    exists R'. split; [hms Hms|]. split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|].
    split; [rg HR (23%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    split; [intros X; discriminate X|]. fr_done Hfr.
  - destruct (Z.ltb_spec (k + 1) have) as [K1 | K1]; cbn [andb].
    + symexF s6a_segs inmLX_C 20%nat [false; true] (@nil (option expr))
        [(26, EVar 32%nat); (11, EVar 32%nat); (23, EVar 33%nat); (22, EVar 36%nat); (15, EVar 34%nat);
         (14, EVar 35%nat)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [y; k; k + 1; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x27b4))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T1" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|].
      split; [rg HR (23%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
      split; [intros _; split; [rg HR (11%bv : reg) ltac:(f_equal; lia) | rg HR (12%bv : reg) ltac:(f_equal; lia)]|].
      fr_done Hfr.
    + symexF s6a_segs inmLX_C 20%nat [false; false] (@nil (option expr))
        [(26, EVar 32%nat); (11, EVar 32%nat); (23, EVar 33%nat); (22, EVar 36%nat); (15, EVar 34%nat);
         (14, EVar 35%nat)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [y; k; k + 1; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x27b4))) M s6a_rom) R' HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T2" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|].
      split; [rg HR (23%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
      split; [intros X; discriminate X|]. fr_done Hfr.
Qed.
End FXG.
