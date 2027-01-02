(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ;            HEAD .. EXLEN in both forms): HEAD's machine walks, part 1,
   on the dsl ASan image, footprint form (mstepsF over RNG), offsets from AddrA.f_inflate (g-residue's infl-A.off).
   At the arm (+0x4c0) the wrap cell's address comes from frame slot 400 (S + 16), its shadow byte is checked, then
   wrap = 0 goes to +0x1b90: the mode cell's shadow (s6) checked, mode := slot 488 - 17 = TYPEDO through t2 = S + 8, and
   back to the dispatch (+0x46c). The twin of U's InflA_Head3.head_raw. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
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

(* the code points: HEAD's arm, the dispatch *)
Definition ihd_A : Z := (addr! (AddrA.f_inflate + 0x4c4)).
Definition ihd_D : Z := (addr! (AddrA.f_inflate + 0x46c)).
Definition ihdD_C : cfg := CFG [] [] [] [ihd_D] [].

Section Raw.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis Cw : cell s6a_segs M (S + 16) 4 0.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    rewrite shadow_of_div in R16, R8; unfold SHB in R16, R8.

  (** wrap = 0: mode := TYPEDO, back to the dispatch *)
  Lemma ihd_raw :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom)
      (mkst R' (zw ihd_D) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16192)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    pre. unfold ihd_A, ihd_D.
    symexF s6a_segs ihdD_C 30%nat [true; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (1, EVar 34%nat); (30, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^60)]
      NoRegions [FA; S + 16; S + 8; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RAW" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RAW" T end; fail]|].
    fr_done Hfr.
  Qed.
End Raw.

(* NEEDBITS(16)'s loop head, HEAD's tail after it, the leave path *)
Definition ihd_H : Z := (addr! (AddrA.f_inflate + 0x4fc)).
Definition ihd_T : Z := (addr! (AddrA.f_inflate + 0x12c8)).
Definition ihd_V : Z := (addr! (AddrA.f_inflate + 0x48a8)).
Definition ihdH_C : cfg := CFG [] [] [] [ihd_H] [].
Definition ihdT_C : cfg := CFG [] [] [] [ihd_T] [].
Definition ihdHT_C : cfg := CFG [] [] [] [ihd_H; ihd_T] [].
Definition ihdV_C : cfg := CFG [] [] [] [ihd_V] [].

Section Pre.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S wrap x bits : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis Cw : cell s6a_segs M (S + 16) 4 wrap.
  Hypothesis Hw : 0 < wrap < 8.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    rewrite shadow_of_div in R16; unfold SHB in R16.

  (** bits >= 16 at the arm: straight to the tail, a2 = wrap *)
  Lemma ihd_skip : 16 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R' (zw ihd_T) M s6a_rom)
      /\ getr R' 12 = zw wrap /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb. pre. unfold ihd_A, ihd_T.
    symexF s6a_segs ihdT_C 30%nat [true; true; true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (19, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 8); (35%nat, 64)]
      NoRegions [FA; S + 16; wrap; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SKIP" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
    fr_done Hfr.
  Qed.

  (** bits <= 15: to the loop head with a1 = a4 = next, a5 = bits, a2 = wrap *)
  Lemma ihd_head : 0 <= bits <= 15 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R' (zw ihd_H) M s6a_rom)
      /\ getr R' 11 = zw x /\ getr R' 14 = zw x /\ getr R' 15 = zw bits /\ getr R' 12 = zw wrap
      /\ (forall q, reg_in q [11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb. pre. unfold ihd_A, ihd_H.
    symexF s6a_segs ihdH_C 30%nat [true; true; false] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (19, EVar 35%nat); (26, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 8); (35%nat, 16); (36%nat, 2^64)]
      NoRegions [FA; S + 16; wrap; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4c4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HEAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HEAD" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
    fr_done Hfr.
  Qed.
End Pre.

(** have = 0 at the head: to the leave path's entry (+0x49b0) *)
Lemma ihd_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_H) M s6a_rom) (mkst R' (zw ihd_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold ihd_H, ihd_V.
  symexF s6a_segs ihdV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x4fc))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** HEAD's NEEDBITS leave (+0x49b0): s5 := a4, s11 := ret (frame 296), &next_out's shadow byte (frame 368), to
    inf_leave (+0x4c04); the twin of        's InflA_Cl8a.ia_leave_tab *)
Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP rt : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hrt : 0 <= rt < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 rt.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Lemma ihd_leave : forall x, getr R 14 = zw x -> 0 <= x < 2 ^ 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_V) M s6a_rom)
                 (mkst R' (zw (addr! (AddrA.f_inflate + 0x4b5c))) M s6a_rom)
      /\ getr R' 26 = zw x /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros x H14 Hx. unfold SHB in H25. pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24. rewrite shadow_of_div in R24. unfold SHB in R24.
    unfold ihd_V.
    symexF s6a_segs (CFG [] [] [] [(addr! (AddrA.f_inflate + 0x4b5c))] []) 20%nat [true]
      [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^60)]
      NoRegions [FA; x; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x48a8))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Tail.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H14 : getr R 14 = zw x.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 15.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Variable RNG : footprint.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as P15.

  Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
  Local Ltac post HR Hfr :=
    split; [rg HR (20%bv : reg) ltac:(first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G26" G end; fail])|];
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (15%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 7: back to the head *)
  Lemma ihd_step_h : bits <= 7 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_H) M s6a_rom) (mkst R' (zw ihd_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb7. pre. unfold ihd_H.
    pose proof (Z.pow_le_mono_r 2 bits 7 ltac:(lia) ltac:(lia)) as P7.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ihdH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x4fc))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ihdH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x4fc))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 8: on to the tail *)
  Lemma ihd_step_e : 8 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_H) M s6a_rom) (mkst R' (zw ihd_T) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb8. pre. unfold ihd_H, ihd_T.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ihdT_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x4fc))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ihdT_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x4fc))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.
End FXG.
