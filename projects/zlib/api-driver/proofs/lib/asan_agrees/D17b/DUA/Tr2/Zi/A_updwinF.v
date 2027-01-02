(*                      (                   ;                  ;     , ICOPY's import chain): r2 edition
   D17b/DUA/Tr2/Zi/A_updwinF of the 11-15         D17b/DUA/Zi/A_updwinF.v (        , replay-free), by the counted rule
   file                                                   r2's updatewindow is the 11-15 code up to relocation
   (                , the bytecompare table), so NO STATEMENT CHANGED and the walks are the 11-15 ones. Changes: import
   paths to the r2 Tr2 vocabulary (          's repath map) and the body's qualified D6A names; SPI's stack floor names
   AddrA.img_hi (11-15 wrote its own image top as a literal);       the prologue's `do 13 zstep.` as one sentence per
   step (8.0 / 10.6 s u as one sentence). The 11-15 headers follow. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        A_updwinF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (ASan (B),                      item 2): the walk of DUA/Zi/A_updwinStmt's statements, updatewindow on
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   the set-16 dsl ASan image in the footprint form;        's DU/Zi/H_updwinU script replayed through FpKitA, plus the
   shadow checks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the shadow bytes of an 8-aligned block [P, P + len): nshz = len / 8 *)
Lemma nshz_al : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

(** zlib 1.4 (                 ): the state's window block S + 68 .. S + 96 (S 8-aligned) has 4 shadow bytes *)
Lemma nshz_S68 : forall S, S mod 8 = 0 -> 0 <= S -> nshz (S + 68) 28 = 4%nat.
Proof.
  intros S H0 H1. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((S + 68 + 28 - 1) / 8 - (S + 68) / 8 + 1) with 4 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

(** the shadow of P + 8 k is the k-th byte after P's *)
Lemma shr3_off : forall P k, P mod 8 = 0 -> 0 <= P -> 0 <= k -> Z.shiftr (P + 8 * k) 3 = Z.shiftr P 3 + k.
Proof. intros P k HP HP0 Hk. exact (shr3_add P k HP HP0 Hk). Qed.

(** DU/Zi/H_updwinU's arithmetic: [sllw a1, 1, wbits]; the 32-bit loads; wnext's wrap test; one cell list recut *)
Lemma shl1_swrap : forall w, 0 <= w < 31 -> bv_swrap 32 (Z.shiftl 1 (w mod 32)) = 2 ^ w.
Proof.
  intros w Hw. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  assert (P : 1 <= 2 ^ w <= 2 ^ 30) by (split; [pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  change (2 ^ 30) with 1073741824 in P. rewrite Z.mod_small by lia. lia.
Qed.
Lemma zx32_lit : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma andmask_eq : forall x y, 0 <= x < 2^64 -> 0 <= y ->
  Z.land ((Z.b2z (Z.lxor x y <? 1) + -1) mod 18446744073709551616) x = if x =? y then 0 else x.
Proof.
  intros x y Hx Hy. destruct (Z.eqb_spec x y) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - replace (Z.lxor x y <? 1) with false.
    + change ((Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64).
      rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
    + symmetry. apply Z.ltb_ge.
      assert (N0 : 0 <= Z.lxor x y) by (apply Z.lxor_nonneg; lia).
      assert (NZ : Z.lxor x y <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE). lia.
Qed.
Lemma rw_cells_reshape : forall m A cs1 cs2, rw_cells psegs m A cs1 -> cells_bytes cs2 = cells_bytes cs1 ->
  cells_size cs2 = cells_size cs1 -> cells_wf cs2 -> rw_cells psegs m A cs2.
Proof.
  intros m A cs1 cs2 [[W1 B1] WR] EB ES W2. split; [split; [exact W2| rewrite EB; exact B1]| rewrite ES; exact WR].
Qed.

(** rw_cells read only the bytes they cover (D6A/DeflKitA6a.rw_cells_eq_on, over psegs) *)
Lemma rw_cells_eq_onA : forall (m m' : word -> option byte) A cs,
  rw_cells psegs m A cs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m' x = m x) ->
  rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] E.
  rewrite cells_bytes_length in Hl, Hb by exact Hwf.
  split; [split; [exact Hwf|] | ].
  - split; [lia|]. split; [rewrite cells_bytes_length by exact Hwf; lia|].
    intros i Hi. rewrite cells_bytes_length in Hi by exact Hwf. rewrite <- (Hb i Hi).
    unfold mrd. rewrite E; [reflexivity|]. rewrite wa_unsigned by lia. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite E.
    + exact (Hw i Hi).
    + rewrite wa_unsigned by lia. lia.
Qed.

(** the runtime cells (D6A/RtCellsA) all lie in the image: a change outside it keeps them (DeflKitA6a.rt_cellsA_agree,
    without the deflate kit) *)
Lemma rt_cellsA_eq_on : forall (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
  (forall x : word, AddrA.img_lo <= bv_unsigned x < AddrA.img_hi -> m' x = m x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros m m' (SB & UA & UG & RT & LY) NI.
  set (Fo := [(0, AddrA.img_lo); (AddrA.img_hi, 2 ^ 64)]).
  assert (Hag : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out Fo m m').
  { intros x Hx. apply NI. pose proof (bv_unsigned_in_range 64 x) as HB. unfold bv_modulus in HB.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges Fo] in Hx. lia. }
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  split; [|split; [|split; [|split]]].
  - destruct SB as [G V]. split; eapply rw_cells_eq_onA; [exact G | | exact V | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_SHGOT, A_SHVAR in *; lia.
  - unfold uar_on in *. eapply rw_cells_eq_onA; [exact UA|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_UAR in *; lia.
  - eapply rw_cells_eq_onA; [exact UG|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT in *; lia.
  - destruct RT as (R1 & R2 & R3 & R4). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem.
    repeat split; (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell_agree_out; [exact Hag | | | | eassumption]);
      try (intros x Hx Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges Fo] in Hin; lia); cbn; lia.
  - destruct LY as [L1 L2]. split; eapply rw_cells_eq_onA; [exact L1 | | exact L2 | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; lia.
Qed.

(** the frame munch as MemRel's agree_out *)
Lemma munch1_agree : forall a b (m m' : word -> option byte),
  munch [(a, b)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out [(a, b - a)] m m'.
Proof.
  intros a b m m' H x Hx. apply H. cbn [outside]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in Hx.
  split; [lia| exact I].
Qed.

Lemma rt_cellsA_munch : forall a b (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> munch [(a, b)] m m' -> AddrA.img_hi <= a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros a b m m' RT MU HA. apply (rt_cellsA_eq_on m m' RT). intros x Hx. apply MU. cbn [outside]. split; [lia| exact I].
Qed.

Section Walk.
Context {rc : runConstT}.

(** shadow(P + off) = the atom base X + k when off = 56 + 8 k, in the stepper's rendering; E : id (X = shadow(P + 56)) *)
Local Ltac sh_at E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        replace (P + off) with (P + 56 + 8 * k) by lia; rewrite shr3_off by (Z.div_mod_to_equations; lia); lia).
(** the read fact of shadow byte k of a zero block H *)
Local Ltac sh_rd H k := A_u16.shz_rd H k.
(** zlib 1.4: shadow(P + off) = the atom base X + k, E : id (X = shadow(P + 68)), P 8-aligned (a hypothesis P mod 8 = 0) *)
Local Ltac sh_atS E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        match goal with H8 : P mod 8 = 0 |- _ => clear - H8 end; Z.div_mod_to_equations; lia).

Lemma auwA_enterW_ok : auwA_enterW.
Proof.
  unfold auwA_enterW.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS WC SZP SZS WR EB CB K.
  (* SETUP (enterW / enter0): placement, footprint, runtime cells, the shadow blocks at atom bases SVP / SVS *)
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_UW, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrA.img_hi + 4096 <= sp - 4208) by lia.   (* r2 (         ): 11-15 wrote its own image top as a literal here *)
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* PROLOGUE: the frame, the 13 saves, SHB, shadow(pv + 56), S, shadow(S + 72), ld a1 = window *)
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 112%nat ST.
  (* r2 (         ,     ): 11-15 `do 13 zstep.` as one sentence per step *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. sh_at ESVP SVP pv 56 0. rewrite Z.add_0_r. sh_rd SZP 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. sh_atS ESVS SVS S 88 3. sh_rd SZS 3.
  zstep. zstep. if_false.
  zstep.
  (* bnez a1 -> +0xf0 *)
  zstep. brF_t K2. clear K2.
  (* FOLD: the shadow blocks back in shz0 form; s8 back to shadow_of (S + 72) *)
  assert (SZP1 : shz0 psegs m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  pose proof (rt_cellsA_munch _ _ m m0 RT MU ltac:(lia)) as RT1.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact (conj WC WCw) | exact SZP1 | exact SZS1].
Qed.

Lemma auwA_enter0_ok : auwA_enter0.
Proof.
  unfold auwA_enter0.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext opq zah
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS ZA ZO WC SZP SZS WB OP ZAR ZAE EB CB K.
  (* SETUP (enterW / enter0) *)
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_UW, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrA.img_hi + 4096 <= sp - 4208) by lia.   (* r2 (         ): 11-15 wrote its own image top as a literal here *)
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* PROLOGUE *)
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 112%nat ST.
  (* r2 (         ,     ): 11-15 `do 13 zstep.` as one sentence per step *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. sh_at ESVP SVP pv 56 0. rewrite Z.add_0_r. sh_rd SZP 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. sh_atS ESVS SVS S 88 3. sh_rd SZS 3.
  zstep. zstep. if_false.
  zstep.
  (* bnez a1 (window = 0): fall through *)
  zstep. if_false.
  (* add a1,a0,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez *)
  zstep. zstep. zstep. sh_at ESVP SVP pv 64 1. sh_rd SZP 1. zstep. zstep. if_false.
  (* add a1,a0,80 ; srl ; add ; lbu shadow(pv + 80) ; bnez *)
  zstep. zstep. zstep. sh_at ESVP SVP pv 80 3. sh_rd SZP 3. zstep. zstep. if_false.
  (* ld a3 = zalloc ; add a2,s6,56 ; srl ; add ; lb shadow(S + 56) ; ld a0 = opaque ; bnez a4 *)
  zstep. zstep. zstep. zstep.
  sh_atS ESVS SVS S 68 0. rewrite Z.add_0_r. sh_rd SZS 0. match goal with H : ov_read_bytes _ _ (wa (SVS + 0)) _ = _ |- _ => rewrite Z.add_0_r in H end.
  zstep. zstep. zstep. if_false.
  (* lwu a1 = wbits ; li a2,1 ; sllw a1 = 1 << wbits ; li a2,1 ; jalr a3 *)
  zstep. zstep. zstep. rewrite (zx32_lit wbits) by lia. rewrite (unsigned_lit wbits) by lia. rewrite (shl1_swrap wbits) by lia. zstep. zstep.
  rewrite ret_pc_even by lia.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  (* FOLD *)
  assert (SZP1 : shz0 psegs m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  pose proof (rt_cellsA_munch _ _ m m0 RT MU ltac:(lia)) as RT1.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact ZA | exact ZO | exact (conj WC WCw)
            | exact SZP1 | exact SZS1].
Qed.

Lemma auwA_za0_ok : auwA_za0.
Proof.
  unfold auwA_za0.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR WC SZS K.
  (* SETUP (za0 / zaW): the state's shadow block at the atom base SVS *)
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_RA_ZA, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrA.img_hi + 4096 <= sp - 4208) by lia.   (* r2 (         ): 11-15 wrote its own image top as a literal here *)
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold shadow_of, SHB. sh_atS ESVS SVS S 88 3.
  pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lbu shadow(S + 72) ; bnez ; mv a1,a0 ; sd a0 -> window ; li a0,1 ; beqz a1 -> the epilogue *)
  sh_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. if_true.
  (* the 13 restores ; add sp ; ret *)
  do 14 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact (conj WC WCw) | exact SZS1].
Qed.

Lemma auwA_zaW_ok : auwA_zaW.
Proof.
  unfold auwA_zaW.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31
    GEO FP WR WC SZS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_RA_ZA, A_UW_WIN, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SS0 : 0 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold shadow_of, SHB. sh_atS ESVS SVS S 88 3.
  pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lbu shadow(S + 72) ; bnez ; mv a1,a0 ; sd a0 -> window ; li a0,1 ; beqz a1 (W <> 0) *)
  sh_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. brF_f K1. clear K1.
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  eapply K; [exact MU | exact WM | exact (conj WC WCw) | exact SZS1].
Qed.

End Walk.
